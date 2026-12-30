// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.NormSymProcs
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.Simp.Result import Lean.Meta.Sym.Simp.App import Lean.Meta.Sym.Simp.Forall import Lean.Meta.Match.MatcherInfo import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.AbstractS import Lean.Meta.Sym.Util import Lean.Meta.Sym.Eta import Lean.Meta.Sym.InferType import Lean.Meta.Sym.SynthInstance import Lean.Meta.AppBuilder import Lean.Meta.Tactic.Grind.ForallAnd import Lean.Meta.CtorRecognizer import Init.Grind.Norm import Init.Grind.Util import Init.Grind.Lemmas import Init.ByCases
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
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lift_loose_bvars(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkNotS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevBetaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResult(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqFalse_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_etaReduce(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_eraseMData___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_eraseMData___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_eraseMData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_eraseMData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_etaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_etaReduce___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_etaReduce___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Subtype"};
static const lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_etaReduce___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__2_value),LEAN_SCALAR_PTR_LITERAL(30, 108, 3, 75, 185, 102, 103, 84)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_etaReduce___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_etaReduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "PreMatchCond"};
static const lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 220, 208, 216, 173, 156, 210, 29)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_preMatchCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "simpMatchDiscrsOnly"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 129, 49, 184, 77, 13, 95, 2)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "and"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 26, 8, 228, 104, 32, 82, 85)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "or"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__3_value),LEAN_SCALAR_PTR_LITERAL(90, 191, 239, 225, 113, 224, 109, 182)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "not"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__5_value),LEAN_SCALAR_PTR_LITERAL(208, 215, 171, 150, 192, 180, 249, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__7_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__8_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__10_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__11_value),LEAN_SCALAR_PTR_LITERAL(16, 96, 65, 173, 152, 155, 4, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "eq_false_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__3_value),LEAN_SCALAR_PTR_LITERAL(79, 24, 241, 157, 245, 218, 196, 160)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpEq___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__5;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eq_true_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__6_value),LEAN_SCALAR_PTR_LITERAL(100, 12, 190, 92, 208, 172, 117, 90)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpEq___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__8;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "eq_self"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__9_value),LEAN_SCALAR_PTR_LITERAL(224, 148, 98, 216, 254, 239, 13, 169)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__11_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__13_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "flip_bool_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__15_value),LEAN_SCALAR_PTR_LITERAL(19, 65, 30, 112, 127, 84, 12, 55)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpEq___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__17;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpEq___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "bool_eq_to_prop"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__18_value),LEAN_SCALAR_PTR_LITERAL(79, 89, 141, 151, 119, 96, 24, 167)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpEq___closed__19_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpEq___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpEq___closed__20;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "dite_eq_ite"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpDIte___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__4_value),LEAN_SCALAR_PTR_LITERAL(58, 201, 242, 159, 222, 42, 9, 203)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpDIte___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "not_forall"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 192, 91, 90, 91, 211, 131, 26)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__2_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "not_implies"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__4_value),LEAN_SCALAR_PTR_LITERAL(142, 189, 44, 77, 86, 197, 178, 67)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__6;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__7_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__9_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__11_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__13_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "not_ite"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__15_value),LEAN_SCALAR_PTR_LITERAL(132, 165, 120, 219, 71, 87, 242, 138)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__17;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "not_eq_true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__18_value),LEAN_SCALAR_PTR_LITERAL(225, 244, 63, 40, 164, 6, 8, 162)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__19_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__20;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "not_eq_false"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__21_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__21_value),LEAN_SCALAR_PTR_LITERAL(83, 226, 87, 91, 103, 177, 77, 30)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__22_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__23;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "not_eq_prop"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__24 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__24_value),LEAN_SCALAR_PTR_LITERAL(93, 9, 240, 16, 38, 110, 5, 203)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__25 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__25_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__26;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "not_and"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__27 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__27_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__27_value),LEAN_SCALAR_PTR_LITERAL(239, 225, 24, 71, 205, 142, 249, 26)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__28 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__28_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__29;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "not_or"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__30 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__30_value),LEAN_SCALAR_PTR_LITERAL(235, 74, 178, 162, 31, 3, 143, 38)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__31 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__31_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__32;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__33 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__33_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__33_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__34 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__34_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "not_exists"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__35 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__35_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__35_value),LEAN_SCALAR_PTR_LITERAL(122, 84, 103, 56, 9, 28, 88, 199)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__36 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__36_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "not_not"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__37 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__37_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__37_value),LEAN_SCALAR_PTR_LITERAL(37, 13, 167, 116, 75, 172, 227, 19)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__38 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__38_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__39;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "not_true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__40 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__40_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__40_value),LEAN_SCALAR_PTR_LITERAL(189, 233, 184, 33, 201, 88, 141, 182)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__41 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__41_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__42;
static const lean_string_object l_Lean_Meta_Grind_NormSym_pushNot___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_false"};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__43 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__43_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__43_value),LEAN_SCALAR_PTR_LITERAL(32, 161, 26, 17, 134, 82, 22, 22)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__44 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__44_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_pushNot___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_pushNot___closed__45;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_pushNot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_pushNot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "or_swap13"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 5, 180, 71, 127, 106, 169, 101)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "or_swap12"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(122, 217, 194, 116, 8, 17, 212, 54)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "or_true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(42, 114, 114, 128, 39, 158, 116, 220)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "or_false"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(153, 216, 196, 245, 126, 96, 113, 194)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "or_assoc"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(177, 212, 104, 129, 180, 187, 236, 119)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "true_or"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(151, 252, 187, 232, 224, 57, 40, 42)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "false_or"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__18_value),LEAN_SCALAR_PTR_LITERAL(30, 122, 222, 214, 97, 236, 146, 97)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__19_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpOr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpOr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpOr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_reduceCtorEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "forall_forall_or"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 112, 166, 94, 237, 48, 167, 129)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "forall_or_forall"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(121, 14, 212, 131, 198, 226, 199, 154)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "imp_self_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 96, 8, 70, 216, 37, 74, 175)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__2;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "implies_true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__3_value),LEAN_SCALAR_PTR_LITERAL(104, 135, 195, 91, 224, 240, 122, 198)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "imp_false_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__5_value),LEAN_SCALAR_PTR_LITERAL(217, 93, 174, 85, 201, 7, 0, 65)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__7;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "true_imp_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__8_value),LEAN_SCALAR_PTR_LITERAL(20, 154, 121, 57, 70, 129, 111, 154)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__10;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "false_imp_eq"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__11_value),LEAN_SCALAR_PTR_LITERAL(127, 143, 249, 102, 140, 8, 231, 12)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__13;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_pushNot___closed__9_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__14_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__15_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "forall_true"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__16_value),LEAN_SCALAR_PTR_LITERAL(87, 243, 84, 112, 33, 203, 156, 65)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__17_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__18;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__19;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__20;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpForall___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_false"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__21_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpForall___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__21_value),LEAN_SCALAR_PTR_LITERAL(12, 96, 31, 202, 138, 131, 44, 134)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpForall___closed__22_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpForall___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpForall___closed__23;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "exists_const"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 209, 190, 134, 241, 243, 173, 71)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "exists_prop"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(210, 14, 159, 153, 168, 50, 182, 0)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "exists_and_left"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(211, 136, 99, 9, 218, 202, 25, 69)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "exists_and_right"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 93, 78, 251, 76, 254, 187, 237)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "exists_or"};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(161, 112, 226, 203, 229, 162, 152, 185)}};
static const lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpExists___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpExists(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_eraseMData___redArg(lean_object* v_e_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
if (lean_ptr_tag(v_e_3_) == 10)
{
lean_object* v_expr_11_; lean_object* v___y_12_; uint8_t v___y_13_; 
v_expr_11_ = lean_ctor_get(v_e_3_, 1);
lean_inc_ref_n(v_expr_11_, 2);
lean_dec_ref_known(v_e_3_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_expr_11_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
uint8_t v___x_14_; lean_object* v___x_15_; uint8_t v_tag_16_; 
v___x_14_ = 0;
v___x_15_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_15_, 0, v_expr_11_);
lean_ctor_set(v___x_15_, 1, v___y_12_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2, v___x_14_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2 + 1, v___x_14_);
v_tag_16_ = 0;
struct lean_results_1 _res = {v___x_15_, v_tag_16_};
return _res;
}
else
{
uint8_t v_tag_17_; 
lean_dec_ref(v_expr_11_);
v_tag_17_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_17_};
return _res;
}
}
else
{
lean_object* v___x_18_; uint8_t v_tag_19_; 
lean_dec_ref(v_e_3_);
v___x_18_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_eraseMData___redArg___boxed(lean_object* v_e_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_eraseMData___redArg(v_e_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_eraseMData(lean_object* v_e_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
return l_Lean_Meta_Grind_NormSym_eraseMData___redArg(v_e_29_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_eraseMData___boxed(lean_object* v_e_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_eraseMData(v_e_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg(lean_object* v_a_54_){
_start:
{
lean_object* v_a_x27_55_; uint8_t v___x_56_; 
v_a_x27_55_ = l_Lean_Meta_Sym_etaReduce(v_a_54_);
v___x_56_ = l_Lean_Expr_isConst(v_a_x27_55_);
if (v___x_56_ == 0)
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_Expr_isFVar(v_a_x27_55_);
if (v___x_57_ == 0)
{
lean_dec_ref(v_a_x27_55_);
lean_inc_ref(v_a_54_);
return v_a_54_;
}
else
{
return v_a_x27_55_;
}
}
else
{
return v_a_x27_55_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg___boxed(lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg(v_a_58_);
lean_dec_ref(v_a_58_);
return v_res_59_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg(lean_object* v_a_60_){
_start:
{
if (lean_ptr_tag(v_a_60_) == 5)
{
lean_object* v_fn_61_; lean_object* v_arg_62_; lean_object* v___x_63_; size_t v___x_64_; size_t v___x_65_; uint8_t v___x_66_; 
v_fn_61_ = lean_ctor_get(v_a_60_, 0);
v_arg_62_ = lean_ctor_get(v_a_60_, 1);
v___x_63_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg(v_arg_62_);
v___x_64_ = lean_ptr_addr(v_arg_62_);
v___x_65_ = lean_ptr_addr(v___x_63_);
lean_dec_ref(v___x_63_);
v___x_66_ = lean_usize_dec_eq(v___x_64_, v___x_65_);
if (v___x_66_ == 0)
{
uint8_t v___x_67_; 
v___x_67_ = 1;
return v___x_67_;
}
else
{
v_a_60_ = v_fn_61_;
goto _start;
}
}
else
{
uint8_t v___x_69_; 
v___x_69_ = 0;
return v___x_69_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg___boxed(lean_object* v_a_70_){
_start:
{
uint8_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg(v_a_70_);
lean_dec_ref(v_a_70_);
v_r_72_ = lean_box(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(lean_object* v_f_73_, lean_object* v_a_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v___y_83_; lean_object* v___x_87_; uint8_t v_debug_88_; 
v___x_87_ = lean_st_ref_get(v___y_76_);
v_debug_88_ = lean_ctor_get_uint8(v___x_87_, sizeof(void*)*13);
lean_dec(v___x_87_);
if (v_debug_88_ == 0)
{
v___y_83_ = v___y_76_;
goto v___jp_82_;
}
else
{
lean_object* v___y_89_; uint8_t v___y_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_73_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
if (v___y_90_ == 0)
{
lean_object* v___y_91_; uint8_t v___y_92_; 
lean_dec(v___y_89_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v___y_91_ = _res.v0;
v___y_92_ = _res.v1;
}
if (v___y_92_ == 0)
{
lean_dec(v___y_91_);
v___y_83_ = v___y_76_;
goto v___jp_82_;
}
else
{
uint8_t v_tag_93_; 
lean_dec_ref(v_a_74_);
lean_dec_ref(v_f_73_);
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_91_, v_tag_93_};
return _res;
}
}
else
{
uint8_t v_tag_94_; 
lean_dec_ref(v_a_74_);
lean_dec_ref(v_f_73_);
v_tag_94_ = 1;
struct lean_results_1 _res = {v___y_89_, v_tag_94_};
return _res;
}
}
v___jp_82_:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_Expr_app___override(v_f_73_, v_a_74_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_84_, v___y_83_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg___boxed(lean_object* v_f_95_, lean_object* v_a_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v_f_95_, v_a_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0(lean_object* v_f_105_, lean_object* v_a_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v_f_105_, v_a_106_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___boxed(lean_object* v_f_119_, lean_object* v_a_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0(v_f_119_, v_a_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec(v___y_121_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go(lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
if (lean_ptr_tag(v_a_132_) == 5)
{
lean_object* v_fn_143_; lean_object* v_arg_144_; lean_object* v___y_145_; uint8_t v___y_146_; 
v_fn_143_ = lean_ctor_get(v_a_132_, 0);
lean_inc_ref(v_fn_143_);
v_arg_144_ = lean_ctor_get(v_a_132_, 1);
lean_inc_ref(v_arg_144_);
lean_dec_ref_known(v_a_132_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go(v_fn_143_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
if (v___y_146_ == 0)
{
lean_object* v___x_147_; 
v___x_147_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_reduceArg(v_arg_144_);
lean_dec_ref(v_arg_144_);
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_145_, v___x_147_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
}
else
{
lean_dec_ref(v_arg_144_);
struct lean_results_1 _res = {v___y_145_, v___y_146_};
return _res;
}
}
else
{
uint8_t v_tag_150_; 
v_tag_150_ = 0;
struct lean_results_1 _res = {v_a_132_, v_tag_150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go___boxed(lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go(v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
return v_res_162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_etaReduce(lean_object* v_e_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v___y_181_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_184_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; uint8_t v___x_205_; 
v___x_205_ = l_Lean_Expr_isApp(v_e_169_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; uint8_t v_tag_207_; 
lean_dec_ref(v_e_169_);
v___x_206_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_206_, 0, v___x_205_);
lean_ctor_set_uint8(v___x_206_, 1, v___x_205_);
v_tag_207_ = 0;
struct lean_results_1 _res = {v___x_206_, v_tag_207_};
return _res;
}
else
{
lean_object* v___x_208_; 
v___x_208_ = l_Lean_Expr_getAppFn(v_e_169_);
if (lean_ptr_tag(v___x_208_) == 4)
{
lean_object* v_declName_209_; lean_object* v___x_210_; uint8_t v___x_211_; 
v_declName_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_declName_209_);
lean_dec_ref_known(v___x_208_, 2);
v___x_210_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_etaReduce___closed__1));
v___x_211_ = lean_name_eq(v_declName_209_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_etaReduce___closed__3));
v___x_213_ = lean_name_eq(v_declName_209_, v___x_212_);
lean_dec(v_declName_209_);
if (v___x_213_ == 0)
{
v___y_181_ = v_a_170_;
v___y_182_ = v_a_171_;
v___y_183_ = v_a_172_;
v___y_184_ = v_a_173_;
v___y_185_ = v_a_174_;
v___y_186_ = v_a_175_;
v___y_187_ = v_a_176_;
v___y_188_ = v_a_177_;
v___y_189_ = v_a_178_;
goto v___jp_180_;
}
else
{
lean_dec_ref(v_e_169_);
goto v___jp_202_;
}
}
else
{
lean_dec(v_declName_209_);
lean_dec_ref(v_e_169_);
goto v___jp_202_;
}
}
else
{
lean_dec_ref(v___x_208_);
v___y_181_ = v_a_170_;
v___y_182_ = v_a_171_;
v___y_183_ = v_a_172_;
v___y_184_ = v_a_173_;
v___y_185_ = v_a_174_;
v___y_186_ = v_a_175_;
v___y_187_ = v_a_176_;
v___y_188_ = v_a_177_;
v___y_189_ = v_a_178_;
goto v___jp_180_;
}
}
v___jp_180_:
{
uint8_t v___x_190_; 
v___x_190_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_hasEtaReducibleArg(v_e_169_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; uint8_t v_tag_192_; 
lean_dec_ref(v_e_169_);
v___x_191_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_191_, 0, v___x_190_);
lean_ctor_set_uint8(v___x_191_, 1, v___x_190_);
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_192_};
return _res;
}
else
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go(v_e_169_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
lean_object* v___y_195_; uint8_t v___y_196_; 
lean_inc(v___y_193_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_193_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
uint8_t v___x_197_; lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_197_ = 0;
v___x_198_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_198_, 0, v___y_193_);
lean_ctor_set(v___x_198_, 1, v___y_195_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*2, v___x_197_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*2 + 1, v___x_197_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
else
{
uint8_t v_tag_200_; 
lean_dec(v___y_193_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_195_, v_tag_200_};
return _res;
}
}
else
{
uint8_t v_tag_201_; 
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_201_};
return _res;
}
}
}
v___jp_202_:
{
lean_object* v___x_203_; uint8_t v_tag_204_; 
v___x_203_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_etaReduce___boxed(lean_object* v_e_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_etaReduce(v_e_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec(v_a_215_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(lean_object* v_e_233_){
_start:
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = l_Lean_Expr_cleanupAnnotations(v_e_233_);
v___x_239_ = l_Lean_Expr_isApp(v___x_238_);
if (v___x_239_ == 0)
{
lean_dec_ref(v___x_238_);
goto v___jp_235_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_240_ = l_Lean_Expr_appFnCleanup___redArg(v___x_238_);
lean_dec_ref(v___x_238_);
v___x_241_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___closed__3));
v___x_242_ = l_Lean_Expr_isConstOf(v___x_240_, v___x_241_);
lean_dec_ref(v___x_240_);
if (v___x_242_ == 0)
{
goto v___jp_235_;
}
else
{
uint8_t v___x_243_; lean_object* v___x_244_; uint8_t v_tag_245_; 
v___x_243_ = 0;
v___x_244_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_242_, v___x_243_);
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
}
v___jp_235_:
{
lean_object* v___x_236_; uint8_t v_tag_237_; 
v___x_236_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_237_ = 0;
struct lean_results_1 _res = {v___x_236_, v_tag_237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___redArg___boxed(lean_object* v_e_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(v_e_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec_ref(v_e_246_);
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_preMatchCond(lean_object* v_e_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
return l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(v_e_249_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_preMatchCond___boxed(lean_object* v_e_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_){
_start:
{
lean_object* v_res_273_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_preMatchCond(v_e_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_);
v_res_273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_273_, 0, _res.v0);
}
lean_dec(v_a_271_);
lean_dec_ref(v_a_270_);
lean_dec(v_a_269_);
lean_dec_ref(v_a_268_);
lean_dec(v_a_267_);
lean_dec_ref(v_a_266_);
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_e_262_);
return v_res_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg(lean_object* v_declName_274_, lean_object* v___y_275_){
_start:
{
lean_object* v___x_277_; lean_object* v_env_278_; lean_object* v___x_279_; uint8_t v_tag_280_; 
v___x_277_ = lean_st_ref_get(v___y_275_);
v_env_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc_ref(v_env_278_);
lean_dec(v___x_277_);
v___x_279_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_278_, v_declName_274_);
lean_dec_ref(v_env_278_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg___boxed(lean_object* v_declName_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg(v_declName_281_, v___y_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v___y_282_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0(lean_object* v_declName_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg(v_declName_285_, v___y_294_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___boxed(lean_object* v_declName_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0(v_declName_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly(lean_object* v_e_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
if (lean_ptr_tag(v_e_315_) == 5)
{
lean_object* v_fn_329_; lean_object* v_arg_330_; lean_object* v___x_331_; uint8_t v___x_332_; 
v_fn_329_ = lean_ctor_get(v_e_315_, 0);
lean_inc_ref(v_fn_329_);
v_arg_330_ = lean_ctor_get(v_e_315_, 1);
lean_inc_ref(v_arg_330_);
v___x_331_ = l_Lean_Expr_cleanupAnnotations(v_e_315_);
v___x_332_ = l_Lean_Expr_isApp(v___x_331_);
if (v___x_332_ == 0)
{
lean_dec_ref(v___x_331_);
lean_dec_ref(v_arg_330_);
lean_dec_ref(v_fn_329_);
lean_dec_ref_known(v_e_315_, 2);
goto v___jp_326_;
}
else
{
lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_333_ = l_Lean_Expr_appFnCleanup___redArg(v___x_331_);
lean_dec_ref(v___x_331_);
v___x_334_ = l_Lean_Expr_isApp(v___x_333_);
if (v___x_334_ == 0)
{
lean_dec_ref(v___x_333_);
lean_dec_ref(v_arg_330_);
lean_dec_ref(v_fn_329_);
lean_dec_ref_known(v_e_315_, 2);
goto v___jp_326_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_335_ = l_Lean_Expr_appFnCleanup___redArg(v___x_333_);
lean_dec_ref(v___x_333_);
v___x_336_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___closed__1));
v___x_337_ = l_Lean_Expr_isConstOf(v___x_335_, v___x_336_);
lean_dec_ref(v___x_335_);
if (v___x_337_ == 0)
{
lean_dec_ref(v_arg_330_);
lean_dec_ref(v_fn_329_);
lean_dec_ref_known(v_e_315_, 2);
goto v___jp_326_;
}
else
{
lean_object* v___x_338_; 
v___x_338_ = l_Lean_Expr_getAppFn(v_arg_330_);
if (lean_ptr_tag(v___x_338_) == 4)
{
lean_object* v_declName_339_; lean_object* v___y_340_; uint8_t v___y_341_; 
v_declName_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_declName_339_);
lean_dec_ref_known(v___x_338_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly_spec__0___redArg(v_declName_339_, v_a_324_);
v___y_340_ = _res.v0;
v___y_341_ = _res.v1;
}
if (lean_obj_tag(v___y_340_) == 1)
{
lean_object* v_val_342_; lean_object* v_numParams_343_; lean_object* v_numDiscrs_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___y_348_; uint8_t v___y_349_; 
v_val_342_ = lean_ctor_get(v___y_340_, 0);
lean_inc(v_val_342_);
lean_dec_ref_known(v___y_340_, 1);
v_numParams_343_ = lean_ctor_get(v_val_342_, 0);
lean_inc(v_numParams_343_);
v_numDiscrs_344_ = lean_ctor_get(v_val_342_, 1);
lean_inc(v_numDiscrs_344_);
lean_dec(v_val_342_);
v___x_345_ = lean_unsigned_to_nat(1u);
v___x_346_ = lean_nat_add(v_numParams_343_, v___x_345_);
lean_dec(v_numParams_343_);
v___x_347_ = lean_nat_add(v___x_346_, v_numDiscrs_344_);
lean_dec(v_numDiscrs_344_);
lean_inc_ref(v_arg_330_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgRange(v_arg_330_, v___x_346_, v___x_347_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
lean_dec(v___x_347_);
lean_dec(v___x_346_);
if (v___y_349_ == 0)
{
lean_object* v___y_350_; uint8_t v___y_351_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_e_315_, v_fn_329_, v_arg_330_, v___y_348_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
if (lean_obj_tag(v___y_350_) == 0)
{
uint8_t v_contextDependent_352_; lean_object* v___x_353_; uint8_t v_tag_354_; 
v_contextDependent_352_ = lean_ctor_get_uint8(v___y_350_, 1);
lean_dec_ref_known(v___y_350_, 0);
v___x_353_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_337_, v_contextDependent_352_);
v_tag_354_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_354_};
return _res;
}
else
{
lean_object* v_e_x27_355_; lean_object* v_proof_356_; uint8_t v_contextDependent_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_365_; 
v_e_x27_355_ = lean_ctor_get(v___y_350_, 0);
v_proof_356_ = lean_ctor_get(v___y_350_, 1);
v_contextDependent_357_ = lean_ctor_get_uint8(v___y_350_, sizeof(void*)*2 + 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v___y_350_);
if (v_isSharedCheck_365_ == 0)
{
v___x_359_ = v___y_350_;
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_proof_356_);
lean_inc(v_e_x27_355_);
lean_dec(v___y_350_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_e_x27_355_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_proof_356_);
lean_ctor_set_uint8(v_reuseFailAlloc_364_, sizeof(void*)*2 + 1, v_contextDependent_357_);
v___x_362_ = v_reuseFailAlloc_364_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
uint8_t v_tag_363_; 
lean_ctor_set_uint8(v___x_362_, sizeof(void*)*2, v___x_337_);
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_350_, v___y_351_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_330_);
lean_dec_ref_known(v_e_315_, 2);
lean_dec_ref(v_fn_329_);
struct lean_results_1 _res = {v___y_348_, v___y_349_};
return _res;
}
}
else
{
uint8_t v___x_366_; lean_object* v___x_367_; uint8_t v_tag_368_; 
lean_dec(v___y_340_);
lean_dec_ref(v_arg_330_);
lean_dec_ref(v_fn_329_);
lean_dec_ref_known(v_e_315_, 2);
v___x_366_ = 0;
v___x_367_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_337_, v___x_366_);
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
}
else
{
uint8_t v___x_369_; lean_object* v___x_370_; uint8_t v_tag_371_; 
lean_dec_ref(v___x_338_);
lean_dec_ref(v_arg_330_);
lean_dec_ref(v_fn_329_);
lean_dec_ref_known(v_e_315_, 2);
v___x_369_ = 0;
v___x_370_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_337_, v___x_369_);
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_372_; uint8_t v_tag_373_; 
lean_dec_ref(v_e_315_);
v___x_372_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
v___jp_326_:
{
lean_object* v___x_327_; uint8_t v_tag_328_; 
v___x_327_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___boxed(lean_object* v_e_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly(v_e_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
return v_res_385_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget(lean_object* v_declName_409_){
_start:
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__2));
v___x_411_ = lean_name_eq(v_declName_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__4));
v___x_413_ = lean_name_eq(v_declName_409_, v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_414_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__6));
v___x_415_ = lean_name_eq(v_declName_409_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__9));
v___x_417_ = lean_name_eq(v_declName_409_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___closed__12));
v___x_419_ = lean_name_eq(v_declName_409_, v___x_418_);
return v___x_419_;
}
else
{
return v___x_417_;
}
}
else
{
return v___x_415_;
}
}
else
{
return v___x_413_;
}
}
else
{
return v___x_411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget___boxed(lean_object* v_declName_420_){
_start:
{
uint8_t v_res_421_; lean_object* v_r_422_; 
v_res_421_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget(v_declName_420_);
lean_dec(v_declName_420_);
v_r_422_ = lean_box(v_res_421_);
return v_r_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg(lean_object* v_u_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_Expr_sort___override(v_u_423_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_426_, v___y_424_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg___boxed(lean_object* v_u_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg(v_u_429_, v___y_430_);
v_res_432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_432_, 0, _res.v0);
}
lean_dec(v___y_430_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1(lean_object* v_u_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg(v_u_433_, v___y_438_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___boxed(lean_object* v_u_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1(v_u_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
lean_dec(v___y_449_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(lean_object* v_f_458_, lean_object* v_a_u2081_459_, lean_object* v_a_u2082_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v___y_468_; uint8_t v___y_469_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v_f_458_, v_a_u2081_459_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_);
v___y_468_ = _res.v0;
v___y_469_ = _res.v1;
}
if (v___y_469_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_468_, v_a_u2082_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_);
}
else
{
lean_dec_ref(v_a_u2082_460_);
struct lean_results_1 _res = {v___y_468_, v___y_469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg___boxed(lean_object* v_f_472_, lean_object* v_a_u2081_473_, lean_object* v_a_u2082_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v_res_482_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v_f_472_, v_a_u2081_473_, v_a_u2082_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(lean_object* v_f_483_, lean_object* v_a_u2081_484_, lean_object* v_a_u2082_485_, lean_object* v_a_u2083_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v___y_497_; uint8_t v___y_498_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v_f_483_, v_a_u2081_484_, v_a_u2082_485_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v___y_497_ = _res.v0;
v___y_498_ = _res.v1;
}
if (v___y_498_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_497_, v_a_u2083_486_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
}
else
{
lean_dec_ref(v_a_u2083_486_);
struct lean_results_1 _res = {v___y_497_, v___y_498_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0___boxed(lean_object* v_f_501_, lean_object* v_a_u2081_502_, lean_object* v_a_u2082_503_, lean_object* v_a_u2083_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
lean_object* v_res_515_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v_f_501_, v_a_u2081_502_, v_a_u2082_503_, v_a_u2083_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
return v_res_515_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__5(void){
_start:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_526_ = lean_box(0);
v___x_527_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__4));
v___x_528_ = l_Lean_mkConst(v___x_527_, v___x_526_);
return v___x_528_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__8(void){
_start:
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_534_ = lean_box(0);
v___x_535_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__7));
v___x_536_ = l_Lean_mkConst(v___x_535_, v___x_534_);
return v___x_536_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__17(void){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_553_ = lean_box(0);
v___x_554_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__16));
v___x_555_ = l_Lean_mkConst(v___x_554_, v___x_553_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__20(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_561_ = lean_box(0);
v___x_562_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__19));
v___x_563_ = l_Lean_mkConst(v___x_562_, v___x_561_);
return v___x_563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpEq(lean_object* v_e_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_578_ = l_Lean_Expr_cleanupAnnotations(v_e_564_);
v___x_579_ = l_Lean_Expr_isApp(v___x_578_);
if (v___x_579_ == 0)
{
lean_dec_ref(v___x_578_);
goto v___jp_575_;
}
else
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = l_Lean_Expr_appFnCleanup___redArg(v___x_578_);
v___x_581_ = l_Lean_Expr_isApp(v___x_580_);
if (v___x_581_ == 0)
{
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_578_);
goto v___jp_575_;
}
else
{
lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_582_ = l_Lean_Expr_appFnCleanup___redArg(v___x_580_);
v___x_583_ = l_Lean_Expr_isApp(v___x_582_);
if (v___x_583_ == 0)
{
lean_dec_ref(v___x_582_);
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_578_);
goto v___jp_575_;
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_584_ = l_Lean_Expr_appFnCleanup___redArg(v___x_582_);
v___x_585_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__1));
v___x_586_ = l_Lean_Expr_isConstOf(v___x_584_, v___x_585_);
if (v___x_586_ == 0)
{
lean_dec_ref(v___x_584_);
lean_dec_ref(v___x_582_);
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_578_);
goto v___jp_575_;
}
else
{
lean_object* v_arg_587_; lean_object* v_arg_588_; lean_object* v_arg_589_; lean_object* v___y_590_; uint8_t v___y_591_; 
v_arg_587_ = lean_ctor_get(v___x_578_, 1);
lean_inc_ref(v_arg_587_);
lean_dec_ref(v___x_578_);
v_arg_588_ = lean_ctor_get(v___x_580_, 1);
lean_inc_ref(v_arg_588_);
lean_dec_ref(v___x_580_);
v_arg_589_ = lean_ctor_get(v___x_582_, 1);
lean_inc_ref_n(v_arg_589_, 2);
lean_dec_ref(v___x_582_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_589_, v_a_571_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_595_ = l_Lean_Expr_cleanupAnnotations(v___y_590_);
lean_dec(v___y_590_);
v___x_596_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__2));
v___x_597_ = l_Lean_Expr_isConstOf(v___x_595_, v___x_596_);
lean_dec_ref(v___x_595_);
if (v___x_597_ == 0)
{
size_t v___x_598_; size_t v___x_599_; uint8_t v___x_600_; 
v___x_598_ = lean_ptr_addr(v_arg_588_);
v___x_599_ = lean_ptr_addr(v_arg_587_);
v___x_600_ = lean_usize_dec_eq(v___x_598_, v___x_599_);
if (v___x_600_ == 0)
{
uint8_t v___x_601_; 
lean_dec_ref(v_arg_589_);
lean_dec_ref(v___x_584_);
v___x_601_ = l_Lean_Expr_isTrue(v_arg_587_);
if (v___x_601_ == 0)
{
uint8_t v___x_602_; 
v___x_602_ = l_Lean_Expr_isFalse(v_arg_587_);
lean_dec_ref(v_arg_587_);
if (v___x_602_ == 0)
{
lean_object* v___x_603_; uint8_t v_tag_604_; 
lean_dec_ref(v_arg_588_);
v___x_603_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_603_, 0, v___x_602_);
lean_ctor_set_uint8(v___x_603_, 1, v___x_602_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_603_, v_tag_604_};
return _res;
}
else
{
lean_object* v___y_605_; uint8_t v___y_606_; 
lean_inc_ref(v_arg_588_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_588_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; uint8_t v_tag_610_; 
v___x_607_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpEq___closed__5, &l_Lean_Meta_Grind_NormSym_simpEq___closed__5_once, _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__5);
v___x_608_ = l_Lean_Expr_app___override(v___x_607_, v_arg_588_);
v___x_609_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_609_, 0, v___y_605_);
lean_ctor_set(v___x_609_, 1, v___x_608_);
lean_ctor_set_uint8(v___x_609_, sizeof(void*)*2, v___x_601_);
lean_ctor_set_uint8(v___x_609_, sizeof(void*)*2 + 1, v___x_601_);
v_tag_610_ = 0;
struct lean_results_1 _res = {v___x_609_, v_tag_610_};
return _res;
}
else
{
uint8_t v_tag_611_; 
lean_dec_ref(v_arg_588_);
v_tag_611_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_611_};
return _res;
}
}
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v_tag_615_; 
lean_dec_ref(v_arg_587_);
v___x_612_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpEq___closed__8, &l_Lean_Meta_Grind_NormSym_simpEq___closed__8_once, _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__8);
lean_inc_ref(v_arg_588_);
v___x_613_ = l_Lean_Expr_app___override(v___x_612_, v_arg_588_);
v___x_614_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_614_, 0, v_arg_588_);
lean_ctor_set(v___x_614_, 1, v___x_613_);
lean_ctor_set_uint8(v___x_614_, sizeof(void*)*2, v___x_586_);
lean_ctor_set_uint8(v___x_614_, sizeof(void*)*2 + 1, v___x_600_);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_614_, v_tag_615_};
return _res;
}
}
else
{
lean_object* v___y_616_; uint8_t v___y_617_; 
lean_dec_ref(v_arg_587_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_568_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v_tag_623_; 
v___x_618_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__10));
v___x_619_ = l_Lean_Expr_constLevels_x21(v___x_584_);
lean_dec_ref(v___x_584_);
v___x_620_ = l_Lean_mkConst(v___x_618_, v___x_619_);
v___x_621_ = l_Lean_mkAppB(v___x_620_, v_arg_589_, v_arg_588_);
v___x_622_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_622_, 0, v___y_616_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*2, v___x_586_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*2 + 1, v___x_597_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
else
{
uint8_t v_tag_624_; 
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v___x_584_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_616_, v_tag_624_};
return _res;
}
}
}
else
{
lean_object* v___x_625_; 
v___x_625_ = l_Lean_Expr_getAppFn(v_arg_587_);
if (lean_ptr_tag(v___x_625_) == 4)
{
lean_object* v_declName_626_; lean_object* v___x_627_; uint8_t v___x_628_; 
v_declName_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_declName_626_);
lean_dec_ref_known(v___x_625_, 2);
v___x_627_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__12));
v___x_628_ = lean_name_eq(v_declName_626_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_629_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__14));
v___x_630_ = lean_name_eq(v_declName_626_, v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_Expr_getAppFn(v_arg_588_);
if (lean_ptr_tag(v___x_639_) == 4)
{
lean_object* v_declName_640_; uint8_t v___x_641_; 
v_declName_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_declName_640_);
lean_dec_ref_known(v___x_639_, 2);
v___x_641_ = lean_name_eq(v_declName_640_, v___x_627_);
if (v___x_641_ == 0)
{
uint8_t v___x_642_; 
v___x_642_ = lean_name_eq(v_declName_640_, v___x_629_);
if (v___x_642_ == 0)
{
uint8_t v___x_664_; 
v___x_664_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget(v_declName_640_);
lean_dec(v_declName_640_);
if (v___x_664_ == 0)
{
uint8_t v___x_665_; 
v___x_665_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isBoolEqTarget(v_declName_626_);
lean_dec(v_declName_626_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; uint8_t v_tag_667_; 
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v___x_666_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_666_, 0, v___x_665_);
lean_ctor_set_uint8(v___x_666_, 1, v___x_665_);
v_tag_667_ = 0;
struct lean_results_1 _res = {v___x_666_, v_tag_667_};
return _res;
}
else
{
goto v___jp_643_;
}
}
else
{
lean_dec(v_declName_626_);
goto v___jp_643_;
}
}
else
{
lean_dec(v_declName_640_);
lean_dec(v_declName_626_);
goto v___jp_631_;
}
v___jp_643_:
{
lean_object* v___y_644_; uint8_t v___y_645_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_568_);
v___y_644_ = _res.v0;
v___y_645_ = _res.v1;
}
if (v___y_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___y_647_; uint8_t v___y_648_; 
v___x_646_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00Lean_Meta_Grind_NormSym_simpEq_spec__1___redArg(v___x_646_, v_a_569_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
lean_object* v___y_649_; uint8_t v___y_650_; 
lean_inc(v___y_644_);
lean_inc_ref(v_arg_588_);
lean_inc_ref(v_arg_589_);
lean_inc_ref(v___x_584_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_584_, v_arg_589_, v_arg_588_, v___y_644_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
lean_object* v___y_651_; uint8_t v___y_652_; 
lean_inc_ref(v_arg_587_);
lean_inc_ref(v___x_584_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_584_, v_arg_589_, v_arg_587_, v___y_644_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
lean_object* v___y_653_; uint8_t v___y_654_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_584_, v___y_647_, v___y_649_, v___y_651_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v_tag_658_; 
v___x_655_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpEq___closed__20, &l_Lean_Meta_Grind_NormSym_simpEq___closed__20_once, _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__20);
v___x_656_ = l_Lean_mkAppB(v___x_655_, v_arg_588_, v_arg_587_);
v___x_657_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_657_, 0, v___y_653_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
lean_ctor_set_uint8(v___x_657_, sizeof(void*)*2, v___x_642_);
lean_ctor_set_uint8(v___x_657_, sizeof(void*)*2 + 1, v___x_642_);
v_tag_658_ = 0;
struct lean_results_1 _res = {v___x_657_, v_tag_658_};
return _res;
}
else
{
uint8_t v_tag_659_; 
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
v_tag_659_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_659_};
return _res;
}
}
else
{
uint8_t v_tag_660_; 
lean_dec(v___y_649_);
lean_dec(v___y_647_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_660_};
return _res;
}
}
else
{
uint8_t v_tag_661_; 
lean_dec(v___y_647_);
lean_dec(v___y_644_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_649_, v_tag_661_};
return _res;
}
}
else
{
uint8_t v_tag_662_; 
lean_dec(v___y_644_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v_tag_662_ = 1;
struct lean_results_1 _res = {v___y_647_, v_tag_662_};
return _res;
}
}
else
{
uint8_t v_tag_663_; 
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v_tag_663_ = 1;
struct lean_results_1 _res = {v___y_644_, v_tag_663_};
return _res;
}
}
}
else
{
lean_dec(v_declName_640_);
lean_dec(v_declName_626_);
goto v___jp_631_;
}
}
else
{
lean_object* v___x_668_; uint8_t v_tag_669_; 
lean_dec_ref(v___x_639_);
lean_dec(v_declName_626_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v___x_668_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_668_, 0, v___x_630_);
lean_ctor_set_uint8(v___x_668_, 1, v___x_630_);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
else
{
lean_dec(v_declName_626_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
goto v___jp_592_;
}
v___jp_631_:
{
lean_object* v___y_632_; uint8_t v___y_633_; 
lean_inc_ref(v_arg_588_);
lean_inc_ref(v_arg_587_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_584_, v_arg_589_, v_arg_587_, v_arg_588_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v_tag_637_; 
v___x_634_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpEq___closed__17, &l_Lean_Meta_Grind_NormSym_simpEq___closed__17_once, _init_l_Lean_Meta_Grind_NormSym_simpEq___closed__17);
v___x_635_ = l_Lean_mkAppB(v___x_634_, v_arg_588_, v_arg_587_);
v___x_636_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_636_, 0, v___y_632_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2, v___x_630_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2 + 1, v___x_630_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_637_};
return _res;
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_638_};
return _res;
}
}
}
else
{
lean_dec(v_declName_626_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
goto v___jp_592_;
}
}
else
{
lean_object* v___x_670_; uint8_t v_tag_671_; 
lean_dec_ref(v___x_625_);
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v___x_670_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_671_};
return _res;
}
}
v___jp_592_:
{
lean_object* v___x_593_; uint8_t v_tag_594_; 
v___x_593_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
}
else
{
uint8_t v_tag_672_; 
lean_dec_ref(v_arg_589_);
lean_dec_ref(v_arg_588_);
lean_dec_ref(v_arg_587_);
lean_dec_ref(v___x_584_);
v_tag_672_ = 1;
struct lean_results_1 _res = {v___y_590_, v_tag_672_};
return _res;
}
}
}
}
}
v___jp_575_:
{
lean_object* v___x_576_; uint8_t v_tag_577_; 
v___x_576_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_577_ = 0;
struct lean_results_1 _res = {v___x_576_, v_tag_577_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpEq___boxed(lean_object* v_e_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpEq(v_e_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
lean_dec(v_a_680_);
lean_dec_ref(v_a_679_);
lean_dec(v_a_678_);
lean_dec_ref(v_a_677_);
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
lean_dec(v_a_674_);
lean_dec_ref(v_e_673_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0(lean_object* v_f_685_, lean_object* v_a_u2081_686_, lean_object* v_a_u2082_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v_f_685_, v_a_u2081_686_, v_a_u2082_687_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___boxed(lean_object* v_f_700_, lean_object* v_a_u2081_701_, lean_object* v_a_u2082_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_res_713_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0(v_f_700_, v_a_u2081_701_, v_a_u2082_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_);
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
return v_res_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(lean_object* v_declName_714_, lean_object* v_us_715_, lean_object* v___y_716_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Lean_Expr_const___override(v_declName_714_, v_us_715_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_718_, v___y_716_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg___boxed(lean_object* v_declName_721_, lean_object* v_us_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v_res_725_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(v_declName_721_, v_us_722_, v___y_723_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec(v___y_723_);
return v_res_725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0(lean_object* v_declName_726_, lean_object* v_us_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(v_declName_726_, v_us_727_, v___y_732_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___boxed(lean_object* v_declName_740_, lean_object* v_us_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v_res_752_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0(v_declName_740_, v_us_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v___y_747_);
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
return v_res_752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1(lean_object* v_f_753_, lean_object* v_a_u2081_754_, lean_object* v_a_u2082_755_, lean_object* v_a_u2083_756_, lean_object* v_a_u2084_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
lean_object* v___y_768_; uint8_t v___y_769_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v_f_753_, v_a_u2081_754_, v_a_u2082_755_, v_a_u2083_756_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_768_, v_a_u2084_757_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
}
else
{
lean_dec_ref(v_a_u2084_757_);
struct lean_results_1 _res = {v___y_768_, v___y_769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1___boxed(lean_object* v_f_772_, lean_object* v_a_u2081_773_, lean_object* v_a_u2082_774_, lean_object* v_a_u2083_775_, lean_object* v_a_u2084_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v_res_787_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1(v_f_772_, v_a_u2081_773_, v_a_u2082_774_, v_a_u2083_775_, v_a_u2084_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v_res_787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_787_, 0, _res.v0);
}
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
lean_dec(v___y_777_);
return v_res_787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1(lean_object* v_f_788_, lean_object* v_a_u2081_789_, lean_object* v_a_u2082_790_, lean_object* v_a_u2083_791_, lean_object* v_a_u2084_792_, lean_object* v_a_u2085_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
lean_object* v___y_804_; uint8_t v___y_805_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1_spec__1(v_f_788_, v_a_u2081_789_, v_a_u2082_790_, v_a_u2083_791_, v_a_u2084_792_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_804_, v_a_u2085_793_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
}
else
{
lean_dec_ref(v_a_u2085_793_);
struct lean_results_1 _res = {v___y_804_, v___y_805_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1___boxed(lean_object* v_f_808_, lean_object* v_a_u2081_809_, lean_object* v_a_u2082_810_, lean_object* v_a_u2083_811_, lean_object* v_a_u2084_812_, lean_object* v_a_u2085_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v_res_824_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1(v_f_808_, v_a_u2081_809_, v_a_u2082_810_, v_a_u2083_811_, v_a_u2084_812_, v_a_u2085_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
v_res_824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_824_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
return v_res_824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpDIte(lean_object* v_e_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_){
_start:
{
lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_848_ = l_Lean_Expr_cleanupAnnotations(v_e_834_);
v___x_849_ = l_Lean_Expr_isApp(v___x_848_);
if (v___x_849_ == 0)
{
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = l_Lean_Expr_appFnCleanup___redArg(v___x_848_);
v___x_851_ = l_Lean_Expr_isApp(v___x_850_);
if (v___x_851_ == 0)
{
lean_dec_ref(v___x_850_);
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_852_ = l_Lean_Expr_appFnCleanup___redArg(v___x_850_);
v___x_853_ = l_Lean_Expr_isApp(v___x_852_);
if (v___x_853_ == 0)
{
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_850_);
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_854_ = l_Lean_Expr_appFnCleanup___redArg(v___x_852_);
v___x_855_ = l_Lean_Expr_isApp(v___x_854_);
if (v___x_855_ == 0)
{
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_850_);
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v___x_856_; uint8_t v___x_857_; 
v___x_856_ = l_Lean_Expr_appFnCleanup___redArg(v___x_854_);
v___x_857_ = l_Lean_Expr_isApp(v___x_856_);
if (v___x_857_ == 0)
{
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_850_);
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; uint8_t v___x_860_; 
v___x_858_ = l_Lean_Expr_appFnCleanup___redArg(v___x_856_);
v___x_859_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpDIte___closed__1));
v___x_860_ = l_Lean_Expr_isConstOf(v___x_858_, v___x_859_);
if (v___x_860_ == 0)
{
lean_dec_ref(v___x_858_);
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_850_);
lean_dec_ref(v___x_848_);
goto v___jp_845_;
}
else
{
lean_object* v_arg_861_; 
v_arg_861_ = lean_ctor_get(v___x_850_, 1);
lean_inc_ref(v_arg_861_);
lean_dec_ref(v___x_850_);
if (lean_ptr_tag(v_arg_861_) == 6)
{
lean_object* v_body_862_; uint8_t v___x_863_; 
v_body_862_ = lean_ctor_get(v_arg_861_, 2);
lean_inc_ref(v_body_862_);
lean_dec_ref_known(v_arg_861_, 3);
v___x_863_ = l_Lean_Expr_hasLooseBVars(v_body_862_);
if (v___x_863_ == 0)
{
lean_object* v_arg_864_; 
v_arg_864_ = lean_ctor_get(v___x_848_, 1);
lean_inc_ref(v_arg_864_);
lean_dec_ref(v___x_848_);
if (lean_ptr_tag(v_arg_864_) == 6)
{
lean_object* v_body_865_; uint8_t v___x_866_; 
v_body_865_ = lean_ctor_get(v_arg_864_, 2);
lean_inc_ref(v_body_865_);
lean_dec_ref_known(v_arg_864_, 3);
v___x_866_ = l_Lean_Expr_hasLooseBVars(v_body_865_);
if (v___x_866_ == 0)
{
lean_object* v_arg_867_; lean_object* v_arg_868_; lean_object* v_arg_869_; lean_object* v_us_870_; lean_object* v___x_871_; lean_object* v___y_872_; uint8_t v___y_873_; 
v_arg_867_ = lean_ctor_get(v___x_852_, 1);
lean_inc_ref(v_arg_867_);
lean_dec_ref(v___x_852_);
v_arg_868_ = lean_ctor_get(v___x_854_, 1);
lean_inc_ref(v_arg_868_);
lean_dec_ref(v___x_854_);
v_arg_869_ = lean_ctor_get(v___x_856_, 1);
lean_inc_ref(v_arg_869_);
lean_dec_ref(v___x_856_);
v_us_870_ = l_Lean_Expr_constLevels_x21(v___x_858_);
lean_dec_ref(v___x_858_);
v___x_871_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpDIte___closed__3));
lean_inc(v_us_870_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(v___x_871_, v_us_870_, v_a_839_);
v___y_872_ = _res.v0;
v___y_873_ = _res.v1;
}
if (v___y_873_ == 0)
{
lean_object* v___y_874_; uint8_t v___y_875_; 
lean_inc_ref(v_body_865_);
lean_inc_ref(v_body_862_);
lean_inc_ref(v_arg_867_);
lean_inc_ref(v_arg_868_);
lean_inc_ref(v_arg_869_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1(v___y_872_, v_arg_869_, v_arg_868_, v_arg_867_, v_body_862_, v_body_865_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v_tag_880_; 
v___x_876_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpDIte___closed__5));
v___x_877_ = l_Lean_mkConst(v___x_876_, v_us_870_);
v___x_878_ = l_Lean_mkApp5(v___x_877_, v_arg_868_, v_arg_869_, v_body_862_, v_body_865_, v_arg_867_);
v___x_879_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_879_, 0, v___y_874_);
lean_ctor_set(v___x_879_, 1, v___x_878_);
lean_ctor_set_uint8(v___x_879_, sizeof(void*)*2, v___x_866_);
lean_ctor_set_uint8(v___x_879_, sizeof(void*)*2 + 1, v___x_866_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v___x_879_, v_tag_880_};
return _res;
}
else
{
uint8_t v_tag_881_; 
lean_dec(v_us_870_);
lean_dec_ref(v_arg_869_);
lean_dec_ref(v_arg_868_);
lean_dec_ref(v_arg_867_);
lean_dec_ref(v_body_865_);
lean_dec_ref(v_body_862_);
v_tag_881_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_881_};
return _res;
}
}
else
{
uint8_t v_tag_882_; 
lean_dec(v_us_870_);
lean_dec_ref(v_arg_869_);
lean_dec_ref(v_arg_868_);
lean_dec_ref(v_arg_867_);
lean_dec_ref(v_body_865_);
lean_dec_ref(v_body_862_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_872_, v_tag_882_};
return _res;
}
}
else
{
lean_object* v___x_883_; uint8_t v_tag_884_; 
lean_dec_ref(v_body_865_);
lean_dec_ref(v_body_862_);
lean_dec_ref(v___x_858_);
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
v___x_883_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_883_, 0, v___x_863_);
lean_ctor_set_uint8(v___x_883_, 1, v___x_863_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_884_};
return _res;
}
}
else
{
lean_object* v___x_885_; uint8_t v_tag_886_; 
lean_dec_ref(v_arg_864_);
lean_dec_ref(v_body_862_);
lean_dec_ref(v___x_858_);
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
v___x_885_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_885_, 0, v___x_863_);
lean_ctor_set_uint8(v___x_885_, 1, v___x_863_);
v_tag_886_ = 0;
struct lean_results_1 _res = {v___x_885_, v_tag_886_};
return _res;
}
}
else
{
lean_object* v___x_887_; uint8_t v_tag_888_; 
lean_dec_ref(v_body_862_);
lean_dec_ref(v___x_858_);
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_848_);
v___x_887_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_888_ = 0;
struct lean_results_1 _res = {v___x_887_, v_tag_888_};
return _res;
}
}
else
{
lean_object* v___x_889_; uint8_t v_tag_890_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v___x_858_);
lean_dec_ref(v___x_856_);
lean_dec_ref(v___x_854_);
lean_dec_ref(v___x_852_);
lean_dec_ref(v___x_848_);
v___x_889_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_890_ = 0;
struct lean_results_1 _res = {v___x_889_, v_tag_890_};
return _res;
}
}
}
}
}
}
}
v___jp_845_:
{
lean_object* v___x_846_; uint8_t v_tag_847_; 
v___x_846_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_847_ = 0;
struct lean_results_1 _res = {v___x_846_, v_tag_847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpDIte___boxed(lean_object* v_e_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_){
_start:
{
lean_object* v_res_902_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpDIte(v_e_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_);
v_res_902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_902_, 0, _res.v0);
}
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
lean_dec(v_a_898_);
lean_dec_ref(v_a_897_);
lean_dec(v_a_896_);
lean_dec_ref(v_a_895_);
lean_dec(v_a_894_);
lean_dec_ref(v_a_893_);
lean_dec(v_a_892_);
lean_dec_ref(v_e_891_);
return v_res_902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(lean_object* v_x_903_, uint8_t v_bi_904_, lean_object* v_t_905_, lean_object* v_b_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v___y_915_; lean_object* v___x_919_; uint8_t v_debug_920_; 
v___x_919_ = lean_st_ref_get(v___y_908_);
v_debug_920_ = lean_ctor_get_uint8(v___x_919_, sizeof(void*)*13);
lean_dec(v___x_919_);
if (v_debug_920_ == 0)
{
v___y_915_ = v___y_908_;
goto v___jp_914_;
}
else
{
lean_object* v___y_921_; uint8_t v___y_922_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_905_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
lean_object* v___y_923_; uint8_t v___y_924_; 
lean_dec(v___y_921_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_dec(v___y_923_);
v___y_915_ = v___y_908_;
goto v___jp_914_;
}
else
{
uint8_t v_tag_925_; 
lean_dec_ref(v_b_906_);
lean_dec_ref(v_t_905_);
lean_dec(v_x_903_);
v_tag_925_ = 1;
struct lean_results_1 _res = {v___y_923_, v_tag_925_};
return _res;
}
}
else
{
uint8_t v_tag_926_; 
lean_dec_ref(v_b_906_);
lean_dec_ref(v_t_905_);
lean_dec(v_x_903_);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_926_};
return _res;
}
}
v___jp_914_:
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_Expr_lam___override(v_x_903_, v_t_905_, v_b_906_, v_bi_904_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_916_, v___y_915_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg___boxed(lean_object* v_x_927_, lean_object* v_bi_928_, lean_object* v_t_929_, lean_object* v_b_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
uint8_t v_bi_boxed_938_; lean_object* v_res_939_; 
v_bi_boxed_938_ = lean_unbox(v_bi_928_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_x_927_, v_bi_boxed_938_, v_t_929_, v_b_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0(lean_object* v_x_940_, uint8_t v_bi_941_, lean_object* v_t_942_, lean_object* v_b_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_x_940_, v_bi_941_, v_t_942_, v_b_943_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___boxed(lean_object* v_x_956_, lean_object* v_bi_957_, lean_object* v_t_958_, lean_object* v_b_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
uint8_t v_bi_boxed_970_; lean_object* v_res_971_; 
v_bi_boxed_970_ = lean_unbox(v_bi_957_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0(v_x_956_, v_bi_boxed_970_, v_t_958_, v_b_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg(lean_object* v_idx_972_, lean_object* v___y_973_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Lean_Expr_bvar___override(v_idx_972_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_975_, v___y_973_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg___boxed(lean_object* v_idx_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
lean_object* v_res_981_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg(v_idx_978_, v___y_979_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec(v___y_979_);
return v_res_981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1(lean_object* v_idx_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg(v_idx_982_, v___y_987_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___boxed(lean_object* v_idx_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v_res_1006_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1(v_idx_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
v_res_1006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1006_, 0, _res.v0);
}
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
return v_res_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(lean_object* v_x_1007_, uint8_t v_bi_1008_, lean_object* v_t_1009_, lean_object* v_b_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___y_1019_; lean_object* v___x_1023_; uint8_t v_debug_1024_; 
v___x_1023_ = lean_st_ref_get(v___y_1012_);
v_debug_1024_ = lean_ctor_get_uint8(v___x_1023_, sizeof(void*)*13);
lean_dec(v___x_1023_);
if (v_debug_1024_ == 0)
{
v___y_1019_ = v___y_1012_;
goto v___jp_1018_;
}
else
{
lean_object* v___y_1025_; uint8_t v___y_1026_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1009_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
if (v___y_1026_ == 0)
{
lean_object* v___y_1027_; uint8_t v___y_1028_; 
lean_dec(v___y_1025_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
lean_dec(v___y_1027_);
v___y_1019_ = v___y_1012_;
goto v___jp_1018_;
}
else
{
uint8_t v_tag_1029_; 
lean_dec_ref(v_b_1010_);
lean_dec_ref(v_t_1009_);
lean_dec(v_x_1007_);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1029_};
return _res;
}
}
else
{
uint8_t v_tag_1030_; 
lean_dec_ref(v_b_1010_);
lean_dec_ref(v_t_1009_);
lean_dec(v_x_1007_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_1025_, v_tag_1030_};
return _res;
}
}
v___jp_1018_:
{
lean_object* v___x_1020_; 
v___x_1020_ = l_Lean_Expr_forallE___override(v_x_1007_, v_t_1009_, v_b_1010_, v_bi_1008_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1020_, v___y_1019_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg___boxed(lean_object* v_x_1031_, lean_object* v_bi_1032_, lean_object* v_t_1033_, lean_object* v_b_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
uint8_t v_bi_boxed_1042_; lean_object* v_res_1043_; 
v_bi_boxed_1042_ = lean_unbox(v_bi_1032_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_x_1031_, v_bi_boxed_1042_, v_t_1033_, v_b_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2(lean_object* v_x_1044_, uint8_t v_bi_1045_, lean_object* v_t_1046_, lean_object* v_b_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_x_1044_, v_bi_1045_, v_t_1046_, v_b_1047_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___boxed(lean_object* v_x_1060_, lean_object* v_bi_1061_, lean_object* v_t_1062_, lean_object* v_b_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
uint8_t v_bi_boxed_1074_; lean_object* v_res_1075_; 
v_bi_boxed_1074_ = lean_unbox(v_bi_1061_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2(v_x_1060_, v_bi_boxed_1074_, v_t_1062_, v_b_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
return v_res_1075_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__6(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1089_ = lean_box(0);
v___x_1090_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__5));
v___x_1091_ = l_Lean_mkConst(v___x_1090_, v___x_1089_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__17(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_box(0);
v___x_1110_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__16));
v___x_1111_ = l_Lean_mkConst(v___x_1110_, v___x_1109_);
return v___x_1111_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__20(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1116_ = lean_box(0);
v___x_1117_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__19));
v___x_1118_ = l_Lean_mkConst(v___x_1117_, v___x_1116_);
return v___x_1118_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__23(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1123_ = lean_box(0);
v___x_1124_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__22));
v___x_1125_ = l_Lean_mkConst(v___x_1124_, v___x_1123_);
return v___x_1125_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__26(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1131_ = lean_box(0);
v___x_1132_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__25));
v___x_1133_ = l_Lean_mkConst(v___x_1132_, v___x_1131_);
return v___x_1133_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__29(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1139_ = lean_box(0);
v___x_1140_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__28));
v___x_1141_ = l_Lean_mkConst(v___x_1140_, v___x_1139_);
return v___x_1141_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__32(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1147_ = lean_box(0);
v___x_1148_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__31));
v___x_1149_ = l_Lean_mkConst(v___x_1148_, v___x_1147_);
return v___x_1149_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__39(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1163_ = lean_box(0);
v___x_1164_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__38));
v___x_1165_ = l_Lean_mkConst(v___x_1164_, v___x_1163_);
return v___x_1165_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__42(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1171_ = lean_box(0);
v___x_1172_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__41));
v___x_1173_ = l_Lean_mkConst(v___x_1172_, v___x_1171_);
return v___x_1173_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__45(void){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1179_ = lean_box(0);
v___x_1180_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__44));
v___x_1181_ = l_Lean_mkConst(v___x_1180_, v___x_1179_);
return v___x_1181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_pushNot(lean_object* v_e_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v___y_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___y_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
v___x_1231_ = l_Lean_Expr_cleanupAnnotations(v_e_1182_);
v___x_1232_ = l_Lean_Expr_isApp(v___x_1231_);
if (v___x_1232_ == 0)
{
lean_dec_ref(v___x_1231_);
goto v___jp_1228_;
}
else
{
lean_object* v___x_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v___x_1233_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1231_);
v___x_1234_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__3));
v___x_1235_ = l_Lean_Expr_isConstOf(v___x_1233_, v___x_1234_);
lean_dec_ref(v___x_1233_);
if (v___x_1235_ == 0)
{
lean_dec_ref(v___x_1231_);
goto v___jp_1228_;
}
else
{
lean_object* v_arg_1236_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v_arg_1236_ = lean_ctor_get(v___x_1231_, 1);
lean_inc_ref_n(v_arg_1236_, 2);
lean_dec_ref(v___x_1231_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1236_, v_a_1189_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
if (v___y_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v___x_1272_ = l_Lean_Expr_cleanupAnnotations(v___y_1270_);
lean_dec(v___y_1270_);
v___x_1273_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_1274_ = l_Lean_Expr_isConstOf(v___x_1272_, v___x_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__10));
v___x_1276_ = l_Lean_Expr_isConstOf(v___x_1272_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = l_Lean_Expr_isApp(v___x_1272_);
if (v___x_1277_ == 0)
{
lean_dec_ref(v___x_1272_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v_arg_1278_; lean_object* v___x_1279_; uint8_t v___x_1280_; 
v_arg_1278_ = lean_ctor_get(v___x_1272_, 1);
lean_inc_ref(v_arg_1278_);
v___x_1279_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1272_);
lean_dec_ref(v___x_1272_);
v___x_1280_ = l_Lean_Expr_isConstOf(v___x_1279_, v___x_1234_);
if (v___x_1280_ == 0)
{
uint8_t v___x_1281_; 
v___x_1281_ = l_Lean_Expr_isApp(v___x_1279_);
if (v___x_1281_ == 0)
{
lean_dec_ref(v___x_1279_);
lean_dec_ref(v_arg_1278_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v_arg_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; uint8_t v___x_1285_; 
v_arg_1282_ = lean_ctor_get(v___x_1279_, 1);
lean_inc_ref(v_arg_1282_);
v___x_1283_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1279_);
lean_dec_ref(v___x_1279_);
v___x_1284_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_etaReduce___closed__1));
v___x_1285_ = l_Lean_Expr_isConstOf(v___x_1283_, v___x_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1286_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__12));
v___x_1287_ = l_Lean_Expr_isConstOf(v___x_1283_, v___x_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1288_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__14));
v___x_1289_ = l_Lean_Expr_isConstOf(v___x_1283_, v___x_1288_);
if (v___x_1289_ == 0)
{
uint8_t v___x_1290_; 
v___x_1290_ = l_Lean_Expr_isApp(v___x_1283_);
if (v___x_1290_ == 0)
{
lean_dec_ref(v___x_1283_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v_arg_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; 
v_arg_1291_ = lean_ctor_get(v___x_1283_, 1);
lean_inc_ref(v_arg_1291_);
v___x_1292_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1283_);
lean_dec_ref(v___x_1283_);
v___x_1293_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__1));
v___x_1294_ = l_Lean_Expr_isConstOf(v___x_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
uint8_t v___x_1295_; 
v___x_1295_ = l_Lean_Expr_isApp(v___x_1292_);
if (v___x_1295_ == 0)
{
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1292_);
v___x_1297_ = l_Lean_Expr_isApp(v___x_1296_);
if (v___x_1297_ == 0)
{
lean_dec_ref(v___x_1296_);
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1298_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1296_);
v___x_1299_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpDIte___closed__3));
v___x_1300_ = l_Lean_Expr_isConstOf(v___x_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1296_);
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v___y_1238_ = v_a_1183_;
v___y_1239_ = v_a_1184_;
v___y_1240_ = v_a_1185_;
v___y_1241_ = v_a_1186_;
v___y_1242_ = v_a_1187_;
v___y_1243_ = v_a_1188_;
v___y_1244_ = v_a_1189_;
v___y_1245_ = v_a_1190_;
v___y_1246_ = v_a_1191_;
goto v___jp_1237_;
}
else
{
lean_object* v_arg_1301_; lean_object* v_arg_1302_; lean_object* v___y_1303_; uint8_t v___y_1304_; 
lean_dec_ref(v_arg_1236_);
v_arg_1301_ = lean_ctor_get(v___x_1292_, 1);
lean_inc_ref(v_arg_1301_);
lean_dec_ref(v___x_1292_);
v_arg_1302_ = lean_ctor_get(v___x_1296_, 1);
lean_inc_ref(v_arg_1302_);
lean_dec_ref(v___x_1296_);
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1282_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1303_ = _res.v0;
v___y_1304_ = _res.v1;
}
if (v___y_1304_ == 0)
{
lean_object* v___y_1305_; uint8_t v___y_1306_; 
lean_inc_ref(v_arg_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1278_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
lean_object* v___y_1307_; uint8_t v___y_1308_; 
lean_inc_ref(v_arg_1291_);
lean_inc_ref(v_arg_1301_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__1(v___x_1298_, v_arg_1302_, v_arg_1301_, v_arg_1291_, v___y_1303_, v___y_1305_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v_tag_1312_; 
v___x_1309_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__17, &l_Lean_Meta_Grind_NormSym_pushNot___closed__17_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__17);
v___x_1310_ = l_Lean_mkApp4(v___x_1309_, v_arg_1301_, v_arg_1291_, v_arg_1282_, v_arg_1278_);
v___x_1311_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1311_, 0, v___y_1307_);
lean_ctor_set(v___x_1311_, 1, v___x_1310_);
lean_ctor_set_uint8(v___x_1311_, sizeof(void*)*2, v___x_1294_);
lean_ctor_set_uint8(v___x_1311_, sizeof(void*)*2 + 1, v___x_1294_);
v_tag_1312_ = 0;
struct lean_results_1 _res = {v___x_1311_, v_tag_1312_};
return _res;
}
else
{
uint8_t v_tag_1313_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1313_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1313_};
return _res;
}
}
else
{
uint8_t v_tag_1314_; 
lean_dec(v___y_1303_);
lean_dec_ref(v_arg_1302_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1314_ = 1;
struct lean_results_1 _res = {v___y_1305_, v_tag_1314_};
return _res;
}
}
else
{
uint8_t v_tag_1315_; 
lean_dec_ref(v_arg_1302_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1315_ = 1;
struct lean_results_1 _res = {v___y_1303_, v_tag_1315_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_1316_; 
lean_dec_ref(v_arg_1236_);
v___x_1316_ = l_Lean_Expr_isProp(v_arg_1291_);
if (v___x_1316_ == 0)
{
lean_object* v___y_1317_; uint8_t v___y_1318_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1278_, v_a_1189_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
if (v___y_1318_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1319_ = l_Lean_Expr_cleanupAnnotations(v___y_1317_);
lean_dec(v___y_1317_);
v___x_1320_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__14));
v___x_1321_ = l_Lean_Expr_isConstOf(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__12));
v___x_1323_ = l_Lean_Expr_isConstOf(v___x_1319_, v___x_1322_);
lean_dec_ref(v___x_1319_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1324_; uint8_t v_tag_1325_; 
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
v___x_1324_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1324_, 0, v___x_1316_);
lean_ctor_set_uint8(v___x_1324_, 1, v___x_1316_);
v_tag_1325_ = 0;
struct lean_results_1 _res = {v___x_1324_, v_tag_1325_};
return _res;
}
else
{
lean_object* v___y_1326_; uint8_t v___y_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_1186_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 0)
{
lean_object* v___y_1328_; uint8_t v___y_1329_; 
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_1292_, v_arg_1291_, v_arg_1282_, v___y_1326_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1328_ = _res.v0;
v___y_1329_ = _res.v1;
}
if (v___y_1329_ == 0)
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; uint8_t v_tag_1333_; 
v___x_1330_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__20, &l_Lean_Meta_Grind_NormSym_pushNot___closed__20_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__20);
v___x_1331_ = l_Lean_Expr_app___override(v___x_1330_, v_arg_1282_);
v___x_1332_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1332_, 0, v___y_1328_);
lean_ctor_set(v___x_1332_, 1, v___x_1331_);
lean_ctor_set_uint8(v___x_1332_, sizeof(void*)*2, v___x_1316_);
lean_ctor_set_uint8(v___x_1332_, sizeof(void*)*2 + 1, v___x_1316_);
v_tag_1333_ = 0;
struct lean_results_1 _res = {v___x_1332_, v_tag_1333_};
return _res;
}
else
{
uint8_t v_tag_1334_; 
lean_dec_ref(v_arg_1282_);
v_tag_1334_ = 1;
struct lean_results_1 _res = {v___y_1328_, v_tag_1334_};
return _res;
}
}
else
{
uint8_t v_tag_1335_; 
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
v_tag_1335_ = 1;
struct lean_results_1 _res = {v___y_1326_, v_tag_1335_};
return _res;
}
}
}
else
{
lean_object* v___y_1336_; uint8_t v___y_1337_; 
lean_dec_ref(v___x_1319_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_1186_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v___y_1338_; uint8_t v___y_1339_; 
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_1292_, v_arg_1291_, v_arg_1282_, v___y_1336_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; uint8_t v_tag_1343_; 
v___x_1340_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__23, &l_Lean_Meta_Grind_NormSym_pushNot___closed__23_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__23);
v___x_1341_ = l_Lean_Expr_app___override(v___x_1340_, v_arg_1282_);
v___x_1342_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1342_, 0, v___y_1338_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
lean_ctor_set_uint8(v___x_1342_, sizeof(void*)*2, v___x_1316_);
lean_ctor_set_uint8(v___x_1342_, sizeof(void*)*2 + 1, v___x_1316_);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
else
{
uint8_t v_tag_1344_; 
lean_dec_ref(v_arg_1282_);
v_tag_1344_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1344_};
return _res;
}
}
else
{
uint8_t v_tag_1345_; 
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1345_};
return _res;
}
}
}
else
{
uint8_t v_tag_1346_; 
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
v_tag_1346_ = 1;
struct lean_results_1 _res = {v___y_1317_, v_tag_1346_};
return _res;
}
}
else
{
lean_object* v___y_1347_; uint8_t v___y_1348_; 
lean_inc_ref(v_arg_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1278_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
lean_object* v___y_1349_; uint8_t v___y_1350_; 
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0(v___x_1292_, v_arg_1291_, v_arg_1282_, v___y_1347_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; uint8_t v_tag_1354_; 
v___x_1351_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__26, &l_Lean_Meta_Grind_NormSym_pushNot___closed__26_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__26);
v___x_1352_ = l_Lean_mkAppB(v___x_1351_, v_arg_1282_, v_arg_1278_);
v___x_1353_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1353_, 0, v___y_1349_);
lean_ctor_set(v___x_1353_, 1, v___x_1352_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*2, v___x_1289_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*2 + 1, v___x_1289_);
v_tag_1354_ = 0;
struct lean_results_1 _res = {v___x_1353_, v_tag_1354_};
return _res;
}
else
{
uint8_t v_tag_1355_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1355_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1355_};
return _res;
}
}
else
{
uint8_t v_tag_1356_; 
lean_dec_ref(v___x_1292_);
lean_dec_ref(v_arg_1291_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1356_ = 1;
struct lean_results_1 _res = {v___y_1347_, v_tag_1356_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_1357_; uint8_t v___y_1358_; 
lean_dec_ref(v___x_1283_);
lean_dec_ref(v_arg_1236_);
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1282_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
lean_object* v___y_1359_; uint8_t v___y_1360_; 
lean_inc_ref(v_arg_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1278_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
lean_object* v___y_1361_; uint8_t v___y_1362_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_1357_, v___y_1359_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; uint8_t v_tag_1366_; 
v___x_1363_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__29, &l_Lean_Meta_Grind_NormSym_pushNot___closed__29_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__29);
v___x_1364_ = l_Lean_mkAppB(v___x_1363_, v_arg_1282_, v_arg_1278_);
v___x_1365_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1365_, 0, v___y_1361_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*2, v___x_1287_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*2 + 1, v___x_1287_);
v_tag_1366_ = 0;
struct lean_results_1 _res = {v___x_1365_, v_tag_1366_};
return _res;
}
else
{
uint8_t v_tag_1367_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1367_};
return _res;
}
}
else
{
uint8_t v_tag_1368_; 
lean_dec(v___y_1357_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1359_, v_tag_1368_};
return _res;
}
}
else
{
uint8_t v_tag_1369_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1369_ = 1;
struct lean_results_1 _res = {v___y_1357_, v_tag_1369_};
return _res;
}
}
}
else
{
lean_object* v___y_1370_; uint8_t v___y_1371_; 
lean_dec_ref(v___x_1283_);
lean_dec_ref(v_arg_1236_);
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1282_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1370_ = _res.v0;
v___y_1371_ = _res.v1;
}
if (v___y_1371_ == 0)
{
lean_object* v___y_1372_; uint8_t v___y_1373_; 
lean_inc_ref(v_arg_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1278_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
lean_object* v___y_1374_; uint8_t v___y_1375_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1370_, v___y_1372_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; uint8_t v_tag_1379_; 
v___x_1376_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__32, &l_Lean_Meta_Grind_NormSym_pushNot___closed__32_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__32);
v___x_1377_ = l_Lean_mkAppB(v___x_1376_, v_arg_1282_, v_arg_1278_);
v___x_1378_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1378_, 0, v___y_1374_);
lean_ctor_set(v___x_1378_, 1, v___x_1377_);
lean_ctor_set_uint8(v___x_1378_, sizeof(void*)*2, v___x_1285_);
lean_ctor_set_uint8(v___x_1378_, sizeof(void*)*2 + 1, v___x_1285_);
v_tag_1379_ = 0;
struct lean_results_1 _res = {v___x_1378_, v_tag_1379_};
return _res;
}
else
{
uint8_t v_tag_1380_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1380_ = 1;
struct lean_results_1 _res = {v___y_1374_, v_tag_1380_};
return _res;
}
}
else
{
uint8_t v_tag_1381_; 
lean_dec(v___y_1370_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___y_1372_, v_tag_1381_};
return _res;
}
}
else
{
uint8_t v_tag_1382_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1382_ = 1;
struct lean_results_1 _res = {v___y_1370_, v_tag_1382_};
return _res;
}
}
}
else
{
lean_object* v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
lean_dec_ref(v___x_1283_);
lean_dec_ref(v_arg_1236_);
v___x_1383_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__1___redArg(v___x_1383_, v_a_1187_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
if (v___y_1385_ == 0)
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___y_1389_; uint8_t v___y_1390_; 
v___x_1386_ = lean_unsigned_to_nat(1u);
v___x_1387_ = lean_mk_empty_array_with_capacity(v___x_1386_);
v___x_1388_ = lean_array_push(v___x_1387_, v___y_1384_);
lean_inc_ref(v_arg_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaS(v_arg_1278_, v___x_1388_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1389_ = _res.v0;
v___y_1390_ = _res.v1;
}
if (v___y_1390_ == 0)
{
lean_object* v___y_1391_; uint8_t v___y_1392_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1389_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
lean_object* v___x_1393_; uint8_t v___x_1394_; lean_object* v___y_1395_; uint8_t v___y_1396_; 
v___x_1393_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__34));
v___x_1394_ = 0;
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v___x_1393_, v___x_1394_, v_arg_1282_, v___y_1391_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_object* v___y_1397_; uint8_t v___y_1398_; 
lean_inc_ref(v_arg_1282_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_arg_1282_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; uint8_t v_tag_1405_; 
v___x_1399_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__36));
v___x_1400_ = lean_box(0);
v___x_1401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1401_, 0, v___y_1397_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
v___x_1402_ = l_Lean_mkConst(v___x_1399_, v___x_1401_);
v___x_1403_ = l_Lean_mkAppB(v___x_1402_, v_arg_1282_, v_arg_1278_);
v___x_1404_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1404_, 0, v___y_1395_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
lean_ctor_set_uint8(v___x_1404_, sizeof(void*)*2, v___x_1280_);
lean_ctor_set_uint8(v___x_1404_, sizeof(void*)*2 + 1, v___x_1280_);
v_tag_1405_ = 0;
struct lean_results_1 _res = {v___x_1404_, v_tag_1405_};
return _res;
}
else
{
uint8_t v_tag_1406_; 
lean_dec(v___y_1395_);
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1406_ = 1;
struct lean_results_1 _res = {v___y_1397_, v_tag_1406_};
return _res;
}
}
else
{
uint8_t v_tag_1407_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1407_ = 1;
struct lean_results_1 _res = {v___y_1395_, v_tag_1407_};
return _res;
}
}
else
{
uint8_t v_tag_1408_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1408_ = 1;
struct lean_results_1 _res = {v___y_1391_, v_tag_1408_};
return _res;
}
}
else
{
uint8_t v_tag_1409_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1409_ = 1;
struct lean_results_1 _res = {v___y_1389_, v_tag_1409_};
return _res;
}
}
else
{
uint8_t v_tag_1410_; 
lean_dec_ref(v_arg_1282_);
lean_dec_ref(v_arg_1278_);
v_tag_1410_ = 1;
struct lean_results_1 _res = {v___y_1384_, v_tag_1410_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v_tag_1414_; 
lean_dec_ref(v___x_1279_);
lean_dec_ref(v_arg_1236_);
v___x_1411_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__39, &l_Lean_Meta_Grind_NormSym_pushNot___closed__39_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__39);
lean_inc_ref(v_arg_1278_);
v___x_1412_ = l_Lean_Expr_app___override(v___x_1411_, v_arg_1278_);
v___x_1413_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1413_, 0, v_arg_1278_);
lean_ctor_set(v___x_1413_, 1, v___x_1412_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*2, v___x_1276_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*2 + 1, v___x_1276_);
v_tag_1414_ = 0;
struct lean_results_1 _res = {v___x_1413_, v_tag_1414_};
return _res;
}
}
}
else
{
lean_object* v___y_1415_; uint8_t v___y_1416_; 
lean_dec_ref(v___x_1272_);
lean_dec_ref(v_arg_1236_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_1186_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; uint8_t v_tag_1419_; 
v___x_1417_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__42, &l_Lean_Meta_Grind_NormSym_pushNot___closed__42_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__42);
v___x_1418_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1418_, 0, v___y_1415_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
lean_ctor_set_uint8(v___x_1418_, sizeof(void*)*2, v___x_1274_);
lean_ctor_set_uint8(v___x_1418_, sizeof(void*)*2 + 1, v___x_1274_);
v_tag_1419_ = 0;
struct lean_results_1 _res = {v___x_1418_, v_tag_1419_};
return _res;
}
else
{
uint8_t v_tag_1420_; 
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1420_};
return _res;
}
}
}
else
{
lean_object* v___y_1421_; uint8_t v___y_1422_; 
lean_dec_ref(v___x_1272_);
lean_dec_ref(v_arg_1236_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_1186_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
lean_object* v___x_1423_; uint8_t v___x_1424_; lean_object* v___x_1425_; uint8_t v_tag_1426_; 
v___x_1423_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__45, &l_Lean_Meta_Grind_NormSym_pushNot___closed__45_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__45);
v___x_1424_ = 0;
v___x_1425_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1425_, 0, v___y_1421_);
lean_ctor_set(v___x_1425_, 1, v___x_1423_);
lean_ctor_set_uint8(v___x_1425_, sizeof(void*)*2, v___x_1424_);
lean_ctor_set_uint8(v___x_1425_, sizeof(void*)*2 + 1, v___x_1424_);
v_tag_1426_ = 0;
struct lean_results_1 _res = {v___x_1425_, v_tag_1426_};
return _res;
}
else
{
uint8_t v_tag_1427_; 
v_tag_1427_ = 1;
struct lean_results_1 _res = {v___y_1421_, v_tag_1427_};
return _res;
}
}
}
else
{
uint8_t v_tag_1428_; 
lean_dec_ref(v_arg_1236_);
v_tag_1428_ = 1;
struct lean_results_1 _res = {v___y_1270_, v_tag_1428_};
return _res;
}
v___jp_1237_:
{
if (lean_ptr_tag(v_arg_1236_) == 7)
{
lean_object* v_binderName_1247_; lean_object* v_binderType_1248_; lean_object* v_body_1249_; uint8_t v_binderInfo_1250_; lean_object* v___y_1251_; uint8_t v___y_1252_; 
v_binderName_1247_ = lean_ctor_get(v_arg_1236_, 0);
lean_inc(v_binderName_1247_);
v_binderType_1248_ = lean_ctor_get(v_arg_1236_, 1);
lean_inc_ref_n(v_binderType_1248_, 2);
v_body_1249_ = lean_ctor_get(v_arg_1236_, 2);
lean_inc_ref(v_body_1249_);
v_binderInfo_1250_ = lean_ctor_get_uint8(v_arg_1236_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_arg_1236_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1248_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1251_ = _res.v0;
v___y_1252_ = _res.v1;
}
if (v___y_1252_ == 0)
{
uint8_t v___x_1253_; 
v___x_1253_ = l_Lean_Expr_hasLooseBVars(v_body_1249_);
if (v___x_1253_ == 0)
{
uint8_t v___x_1254_; 
v___x_1254_ = lean_unbox(v___y_1251_);
if (v___x_1254_ == 0)
{
uint8_t v___x_1255_; 
v___x_1255_ = lean_unbox(v___y_1251_);
lean_dec(v___y_1251_);
v___y_1194_ = v_body_1249_;
v___y_1195_ = v___y_1239_;
v___y_1196_ = v_binderInfo_1250_;
v___y_1197_ = v___y_1243_;
v___y_1198_ = v___y_1246_;
v___y_1199_ = v___y_1245_;
v___y_1200_ = v_binderType_1248_;
v___y_1201_ = v___y_1241_;
v___y_1202_ = v___y_1240_;
v___y_1203_ = v___y_1244_;
v___y_1204_ = v_binderName_1247_;
v___y_1205_ = v___y_1238_;
v___y_1206_ = v___y_1242_;
v___y_1207_ = v___x_1255_;
goto v___jp_1193_;
}
else
{
lean_object* v___y_1256_; uint8_t v___y_1257_; 
lean_dec(v___y_1251_);
lean_dec(v_binderName_1247_);
lean_inc_ref(v_body_1249_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_body_1249_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1256_ = _res.v0;
v___y_1257_ = _res.v1;
}
if (v___y_1257_ == 0)
{
lean_object* v___y_1258_; uint8_t v___y_1259_; 
lean_inc_ref(v_binderType_1248_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_binderType_1248_, v___y_1256_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v_tag_1263_; 
v___x_1260_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_pushNot___closed__6, &l_Lean_Meta_Grind_NormSym_pushNot___closed__6_once, _init_l_Lean_Meta_Grind_NormSym_pushNot___closed__6);
v___x_1261_ = l_Lean_mkAppB(v___x_1260_, v_binderType_1248_, v_body_1249_);
v___x_1262_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1262_, 0, v___y_1258_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
lean_ctor_set_uint8(v___x_1262_, sizeof(void*)*2, v___x_1253_);
lean_ctor_set_uint8(v___x_1262_, sizeof(void*)*2 + 1, v___x_1253_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
else
{
uint8_t v_tag_1264_; 
lean_dec_ref(v_body_1249_);
lean_dec_ref(v_binderType_1248_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1258_, v_tag_1264_};
return _res;
}
}
else
{
uint8_t v_tag_1265_; 
lean_dec_ref(v_body_1249_);
lean_dec_ref(v_binderType_1248_);
v_tag_1265_ = 1;
struct lean_results_1 _res = {v___y_1256_, v_tag_1265_};
return _res;
}
}
}
else
{
uint8_t v___x_1266_; 
lean_dec(v___y_1251_);
v___x_1266_ = 0;
v___y_1194_ = v_body_1249_;
v___y_1195_ = v___y_1239_;
v___y_1196_ = v_binderInfo_1250_;
v___y_1197_ = v___y_1243_;
v___y_1198_ = v___y_1246_;
v___y_1199_ = v___y_1245_;
v___y_1200_ = v_binderType_1248_;
v___y_1201_ = v___y_1241_;
v___y_1202_ = v___y_1240_;
v___y_1203_ = v___y_1244_;
v___y_1204_ = v_binderName_1247_;
v___y_1205_ = v___y_1238_;
v___y_1206_ = v___y_1242_;
v___y_1207_ = v___x_1266_;
goto v___jp_1193_;
}
}
else
{
uint8_t v_tag_1267_; 
lean_dec_ref(v_body_1249_);
lean_dec_ref(v_binderType_1248_);
lean_dec(v_binderName_1247_);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1251_, v_tag_1267_};
return _res;
}
}
else
{
lean_object* v___x_1268_; uint8_t v_tag_1269_; 
lean_dec_ref(v_arg_1236_);
v___x_1268_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_1269_ = 0;
struct lean_results_1 _res = {v___x_1268_, v_tag_1269_};
return _res;
}
}
}
}
v___jp_1193_:
{
lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
lean_inc_ref(v___y_1194_);
lean_inc_ref(v___y_1200_);
lean_inc(v___y_1204_);
v___x_1208_ = l_Lean_mkLambda(v___y_1204_, v___y_1196_, v___y_1200_, v___y_1194_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1194_, v___y_1201_, v___y_1206_, v___y_1197_, v___y_1203_, v___y_1199_, v___y_1198_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
lean_object* v___y_1211_; uint8_t v___y_1212_; 
lean_inc_ref(v___y_1200_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v___y_1204_, v___y_1196_, v___y_1200_, v___y_1209_, v___y_1201_, v___y_1206_, v___y_1197_, v___y_1203_, v___y_1199_, v___y_1198_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
lean_object* v___y_1213_; uint8_t v___y_1214_; 
lean_inc_ref(v___y_1200_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_1200_, v___y_1206_, v___y_1197_, v___y_1203_, v___y_1199_, v___y_1198_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
lean_object* v___y_1215_; uint8_t v___y_1216_; 
lean_inc_ref(v___y_1200_);
lean_inc(v___y_1213_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_1213_, v___y_1200_, v___y_1211_, v___y_1201_, v___y_1206_, v___y_1197_, v___y_1203_, v___y_1199_, v___y_1198_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; uint8_t v_tag_1223_; 
v___x_1217_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__1));
v___x_1218_ = lean_box(0);
v___x_1219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___y_1213_);
lean_ctor_set(v___x_1219_, 1, v___x_1218_);
v___x_1220_ = l_Lean_mkConst(v___x_1217_, v___x_1219_);
v___x_1221_ = l_Lean_mkAppB(v___x_1220_, v___y_1200_, v___x_1208_);
v___x_1222_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1222_, 0, v___y_1215_);
lean_ctor_set(v___x_1222_, 1, v___x_1221_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*2, v___y_1207_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*2 + 1, v___y_1207_);
v_tag_1223_ = 0;
struct lean_results_1 _res = {v___x_1222_, v_tag_1223_};
return _res;
}
else
{
uint8_t v_tag_1224_; 
lean_dec(v___y_1213_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v___y_1200_);
v_tag_1224_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1224_};
return _res;
}
}
else
{
uint8_t v_tag_1225_; 
lean_dec(v___y_1211_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v___y_1200_);
v_tag_1225_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1225_};
return _res;
}
}
else
{
uint8_t v_tag_1226_; 
lean_dec_ref(v___x_1208_);
lean_dec_ref(v___y_1200_);
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1226_};
return _res;
}
}
else
{
uint8_t v_tag_1227_; 
lean_dec_ref(v___x_1208_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1200_);
v_tag_1227_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1227_};
return _res;
}
}
v___jp_1228_:
{
lean_object* v___x_1229_; uint8_t v_tag_1230_; 
v___x_1229_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_1230_ = 0;
struct lean_results_1 _res = {v___x_1229_, v_tag_1230_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_pushNot___boxed(lean_object* v_e_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v_res_1440_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_pushNot(v_e_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v_a_1438_);
lean_dec_ref(v_a_1437_);
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec_ref(v_e_1429_);
return v_res_1440_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1446_ = lean_box(0);
v___x_1447_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__1));
v___x_1448_ = l_Lean_mkConst(v___x_1447_, v___x_1446_);
return v___x_1448_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1454_ = lean_box(0);
v___x_1455_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__4));
v___x_1456_ = l_Lean_mkConst(v___x_1455_, v___x_1454_);
return v___x_1456_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1460_ = lean_box(0);
v___x_1461_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__7));
v___x_1462_ = l_Lean_mkConst(v___x_1461_, v___x_1460_);
return v___x_1462_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1466_ = lean_box(0);
v___x_1467_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__10));
v___x_1468_ = l_Lean_mkConst(v___x_1467_, v___x_1466_);
return v___x_1468_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14(void){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1474_ = lean_box(0);
v___x_1475_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__13));
v___x_1476_ = l_Lean_mkConst(v___x_1475_, v___x_1474_);
return v___x_1476_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17(void){
_start:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1480_ = lean_box(0);
v___x_1481_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__16));
v___x_1482_ = l_Lean_mkConst(v___x_1481_, v___x_1480_);
return v___x_1482_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20(void){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___x_1486_ = lean_box(0);
v___x_1487_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__19));
v___x_1488_ = l_Lean_mkConst(v___x_1487_, v___x_1486_);
return v___x_1488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpOr___redArg(lean_object* v_e_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = l_Lean_Expr_cleanupAnnotations(v_e_1489_);
v___x_1504_ = l_Lean_Expr_isApp(v___x_1503_);
if (v___x_1504_ == 0)
{
lean_dec_ref(v___x_1503_);
goto v___jp_1500_;
}
else
{
lean_object* v___x_1505_; uint8_t v___x_1506_; 
v___x_1505_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1503_);
v___x_1506_ = l_Lean_Expr_isApp(v___x_1505_);
if (v___x_1506_ == 0)
{
lean_dec_ref(v___x_1505_);
lean_dec_ref(v___x_1503_);
goto v___jp_1500_;
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1508_; uint8_t v___x_1509_; 
v___x_1507_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1505_);
v___x_1508_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__12));
v___x_1509_ = l_Lean_Expr_isConstOf(v___x_1507_, v___x_1508_);
lean_dec_ref(v___x_1507_);
if (v___x_1509_ == 0)
{
lean_dec_ref(v___x_1505_);
lean_dec_ref(v___x_1503_);
goto v___jp_1500_;
}
else
{
lean_object* v_arg_1510_; lean_object* v_arg_1511_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1570_; uint8_t v___y_1571_; 
v_arg_1510_ = lean_ctor_get(v___x_1503_, 1);
lean_inc_ref(v_arg_1510_);
lean_dec_ref(v___x_1503_);
v_arg_1511_ = lean_ctor_get(v___x_1505_, 1);
lean_inc_ref_n(v_arg_1511_, 2);
lean_dec_ref(v___x_1505_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1511_, v_a_1493_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
if (v___y_1571_ == 0)
{
lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1572_ = l_Lean_Expr_cleanupAnnotations(v___y_1570_);
lean_dec(v___y_1570_);
v___x_1573_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_1574_ = l_Lean_Expr_isConstOf(v___x_1572_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__10));
v___x_1576_ = l_Lean_Expr_isConstOf(v___x_1572_, v___x_1575_);
if (v___x_1576_ == 0)
{
uint8_t v___x_1577_; 
v___x_1577_ = l_Lean_Expr_isApp(v___x_1572_);
if (v___x_1577_ == 0)
{
lean_dec_ref(v___x_1572_);
v___y_1513_ = v_a_1490_;
v___y_1514_ = v_a_1491_;
v___y_1515_ = v_a_1492_;
v___y_1516_ = v_a_1493_;
v___y_1517_ = v_a_1494_;
v___y_1518_ = v_a_1495_;
goto v___jp_1512_;
}
else
{
lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1572_);
v___x_1579_ = l_Lean_Expr_isApp(v___x_1578_);
if (v___x_1579_ == 0)
{
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1572_);
v___y_1513_ = v_a_1490_;
v___y_1514_ = v_a_1491_;
v___y_1515_ = v_a_1492_;
v___y_1516_ = v_a_1493_;
v___y_1517_ = v_a_1494_;
v___y_1518_ = v_a_1495_;
goto v___jp_1512_;
}
else
{
lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1580_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1578_);
v___x_1581_ = l_Lean_Expr_isConstOf(v___x_1580_, v___x_1508_);
lean_dec_ref(v___x_1580_);
if (v___x_1581_ == 0)
{
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1572_);
v___y_1513_ = v_a_1490_;
v___y_1514_ = v_a_1491_;
v___y_1515_ = v_a_1492_;
v___y_1516_ = v_a_1493_;
v___y_1517_ = v_a_1494_;
v___y_1518_ = v_a_1495_;
goto v___jp_1512_;
}
else
{
lean_object* v_arg_1582_; lean_object* v_arg_1583_; lean_object* v___y_1584_; uint8_t v___y_1585_; 
lean_dec_ref(v_arg_1511_);
v_arg_1582_ = lean_ctor_get(v___x_1572_, 1);
lean_inc_ref_n(v_arg_1582_, 2);
lean_dec_ref(v___x_1572_);
v_arg_1583_ = lean_ctor_get(v___x_1578_, 1);
lean_inc_ref(v_arg_1583_);
lean_dec_ref(v___x_1578_);
lean_inc_ref(v_arg_1510_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1582_, v_arg_1510_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_);
v___y_1584_ = _res.v0;
v___y_1585_ = _res.v1;
}
if (v___y_1585_ == 0)
{
lean_object* v___y_1586_; uint8_t v___y_1587_; 
lean_inc_ref(v_arg_1583_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1583_, v___y_1584_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
if (v___y_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v_tag_1591_; 
v___x_1588_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__14);
v___x_1589_ = l_Lean_mkApp3(v___x_1588_, v_arg_1583_, v_arg_1582_, v_arg_1510_);
v___x_1590_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1590_, 0, v___y_1586_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
lean_ctor_set_uint8(v___x_1590_, sizeof(void*)*2, v___x_1576_);
lean_ctor_set_uint8(v___x_1590_, sizeof(void*)*2 + 1, v___x_1576_);
v_tag_1591_ = 0;
struct lean_results_1 _res = {v___x_1590_, v_tag_1591_};
return _res;
}
else
{
uint8_t v_tag_1592_; 
lean_dec_ref(v_arg_1583_);
lean_dec_ref(v_arg_1582_);
lean_dec_ref(v_arg_1510_);
v_tag_1592_ = 1;
struct lean_results_1 _res = {v___y_1586_, v_tag_1592_};
return _res;
}
}
else
{
uint8_t v_tag_1593_; 
lean_dec_ref(v_arg_1583_);
lean_dec_ref(v_arg_1582_);
lean_dec_ref(v_arg_1510_);
v_tag_1593_ = 1;
struct lean_results_1 _res = {v___y_1584_, v_tag_1593_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; uint8_t v_tag_1597_; 
lean_dec_ref(v___x_1572_);
v___x_1594_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__17);
v___x_1595_ = l_Lean_Expr_app___override(v___x_1594_, v_arg_1510_);
v___x_1596_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1596_, 0, v_arg_1511_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
lean_ctor_set_uint8(v___x_1596_, sizeof(void*)*2, v___x_1574_);
lean_ctor_set_uint8(v___x_1596_, sizeof(void*)*2 + 1, v___x_1574_);
v_tag_1597_ = 0;
struct lean_results_1 _res = {v___x_1596_, v_tag_1597_};
return _res;
}
}
else
{
lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; lean_object* v___x_1601_; uint8_t v_tag_1602_; 
lean_dec_ref(v___x_1572_);
lean_dec_ref(v_arg_1511_);
v___x_1598_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__20);
lean_inc_ref(v_arg_1510_);
v___x_1599_ = l_Lean_Expr_app___override(v___x_1598_, v_arg_1510_);
v___x_1600_ = 0;
v___x_1601_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1601_, 0, v_arg_1510_);
lean_ctor_set(v___x_1601_, 1, v___x_1599_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*2, v___x_1600_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*2 + 1, v___x_1600_);
v_tag_1602_ = 0;
struct lean_results_1 _res = {v___x_1601_, v_tag_1602_};
return _res;
}
}
else
{
uint8_t v_tag_1603_; 
lean_dec_ref(v_arg_1511_);
lean_dec_ref(v_arg_1510_);
v_tag_1603_ = 1;
struct lean_results_1 _res = {v___y_1570_, v_tag_1603_};
return _res;
}
v___jp_1512_:
{
lean_object* v___y_1519_; uint8_t v___y_1520_; 
lean_inc_ref(v_arg_1510_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1510_, v___y_1516_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___x_1521_ = l_Lean_Expr_cleanupAnnotations(v___y_1519_);
lean_dec(v___y_1519_);
v___x_1522_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_1523_ = l_Lean_Expr_isConstOf(v___x_1521_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; uint8_t v___x_1525_; 
v___x_1524_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__10));
v___x_1525_ = l_Lean_Expr_isConstOf(v___x_1521_, v___x_1524_);
if (v___x_1525_ == 0)
{
uint8_t v___x_1526_; 
lean_dec_ref(v_arg_1510_);
v___x_1526_ = l_Lean_Expr_isApp(v___x_1521_);
if (v___x_1526_ == 0)
{
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_arg_1511_);
goto v___jp_1497_;
}
else
{
lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1527_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1521_);
v___x_1528_ = l_Lean_Expr_isApp(v___x_1527_);
if (v___x_1528_ == 0)
{
lean_dec_ref(v___x_1527_);
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_arg_1511_);
goto v___jp_1497_;
}
else
{
lean_object* v___x_1529_; uint8_t v___x_1530_; 
v___x_1529_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1527_);
v___x_1530_ = l_Lean_Expr_isConstOf(v___x_1529_, v___x_1508_);
lean_dec_ref(v___x_1529_);
if (v___x_1530_ == 0)
{
lean_dec_ref(v___x_1527_);
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_arg_1511_);
goto v___jp_1497_;
}
else
{
uint8_t v___x_1531_; 
v___x_1531_ = l_Lean_Expr_isForall(v_arg_1511_);
if (v___x_1531_ == 0)
{
lean_object* v_arg_1532_; lean_object* v_arg_1533_; uint8_t v___x_1534_; 
v_arg_1532_ = lean_ctor_get(v___x_1521_, 1);
lean_inc_ref(v_arg_1532_);
lean_dec_ref(v___x_1521_);
v_arg_1533_ = lean_ctor_get(v___x_1527_, 1);
lean_inc_ref(v_arg_1533_);
lean_dec_ref(v___x_1527_);
v___x_1534_ = l_Lean_Expr_isForall(v_arg_1533_);
if (v___x_1534_ == 0)
{
uint8_t v___x_1535_; 
v___x_1535_ = l_Lean_Expr_isForall(v_arg_1532_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; uint8_t v_tag_1537_; 
lean_dec_ref(v_arg_1533_);
lean_dec_ref(v_arg_1532_);
lean_dec_ref(v_arg_1511_);
v___x_1536_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1536_, 0, v___x_1535_);
lean_ctor_set_uint8(v___x_1536_, 1, v___x_1535_);
v_tag_1537_ = 0;
struct lean_results_1 _res = {v___x_1536_, v_tag_1537_};
return _res;
}
else
{
lean_object* v___y_1538_; uint8_t v___y_1539_; 
lean_inc_ref(v_arg_1511_);
lean_inc_ref(v_arg_1533_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1533_, v_arg_1511_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
lean_inc_ref(v_arg_1532_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1532_, v___y_1538_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v_tag_1545_; 
v___x_1542_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__2);
v___x_1543_ = l_Lean_mkApp3(v___x_1542_, v_arg_1511_, v_arg_1533_, v_arg_1532_);
v___x_1544_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1544_, 0, v___y_1540_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*2, v___x_1534_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*2 + 1, v___x_1534_);
v_tag_1545_ = 0;
struct lean_results_1 _res = {v___x_1544_, v_tag_1545_};
return _res;
}
else
{
uint8_t v_tag_1546_; 
lean_dec_ref(v_arg_1533_);
lean_dec_ref(v_arg_1532_);
lean_dec_ref(v_arg_1511_);
v_tag_1546_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1546_};
return _res;
}
}
else
{
uint8_t v_tag_1547_; 
lean_dec_ref(v_arg_1533_);
lean_dec_ref(v_arg_1532_);
lean_dec_ref(v_arg_1511_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1538_, v_tag_1547_};
return _res;
}
}
}
else
{
lean_object* v___y_1548_; uint8_t v___y_1549_; 
lean_inc_ref(v_arg_1532_);
lean_inc_ref(v_arg_1511_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1511_, v_arg_1532_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___y_1550_; uint8_t v___y_1551_; 
lean_inc_ref(v_arg_1533_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1533_, v___y_1548_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v_tag_1555_; 
v___x_1552_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__5);
v___x_1553_ = l_Lean_mkApp3(v___x_1552_, v_arg_1511_, v_arg_1533_, v_arg_1532_);
v___x_1554_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1554_, 0, v___y_1550_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
lean_ctor_set_uint8(v___x_1554_, sizeof(void*)*2, v___x_1531_);
lean_ctor_set_uint8(v___x_1554_, sizeof(void*)*2 + 1, v___x_1531_);
v_tag_1555_ = 0;
struct lean_results_1 _res = {v___x_1554_, v_tag_1555_};
return _res;
}
else
{
uint8_t v_tag_1556_; 
lean_dec_ref(v_arg_1533_);
lean_dec_ref(v_arg_1532_);
lean_dec_ref(v_arg_1511_);
v_tag_1556_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1556_};
return _res;
}
}
else
{
uint8_t v_tag_1557_; 
lean_dec_ref(v_arg_1533_);
lean_dec_ref(v_arg_1532_);
lean_dec_ref(v_arg_1511_);
v_tag_1557_ = 1;
struct lean_results_1 _res = {v___y_1548_, v_tag_1557_};
return _res;
}
}
}
else
{
lean_object* v___x_1558_; uint8_t v_tag_1559_; 
lean_dec_ref(v___x_1527_);
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_arg_1511_);
v___x_1558_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1558_, 0, v___x_1525_);
lean_ctor_set_uint8(v___x_1558_, 1, v___x_1525_);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v_tag_1563_; 
lean_dec_ref(v___x_1521_);
v___x_1560_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__8);
v___x_1561_ = l_Lean_Expr_app___override(v___x_1560_, v_arg_1511_);
v___x_1562_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1562_, 0, v_arg_1510_);
lean_ctor_set(v___x_1562_, 1, v___x_1561_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*2, v___x_1523_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*2 + 1, v___x_1523_);
v_tag_1563_ = 0;
struct lean_results_1 _res = {v___x_1562_, v_tag_1563_};
return _res;
}
}
else
{
lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; lean_object* v___x_1567_; uint8_t v_tag_1568_; 
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_arg_1510_);
v___x_1564_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11, &l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11_once, _init_l_Lean_Meta_Grind_NormSym_simpOr___redArg___closed__11);
lean_inc_ref(v_arg_1511_);
v___x_1565_ = l_Lean_Expr_app___override(v___x_1564_, v_arg_1511_);
v___x_1566_ = 0;
v___x_1567_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1567_, 0, v_arg_1511_);
lean_ctor_set(v___x_1567_, 1, v___x_1565_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*2, v___x_1566_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*2 + 1, v___x_1566_);
v_tag_1568_ = 0;
struct lean_results_1 _res = {v___x_1567_, v_tag_1568_};
return _res;
}
}
else
{
uint8_t v_tag_1569_; 
lean_dec_ref(v_arg_1511_);
lean_dec_ref(v_arg_1510_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1569_};
return _res;
}
}
}
}
}
v___jp_1497_:
{
lean_object* v___x_1498_; uint8_t v_tag_1499_; 
v___x_1498_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_1499_ = 0;
struct lean_results_1 _res = {v___x_1498_, v_tag_1499_};
return _res;
}
v___jp_1500_:
{
lean_object* v___x_1501_; uint8_t v_tag_1502_; 
v___x_1501_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_1502_ = 0;
struct lean_results_1 _res = {v___x_1501_, v_tag_1502_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpOr___redArg___boxed(lean_object* v_e_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v_res_1612_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpOr___redArg(v_e_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_);
v_res_1612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1612_, 0, _res.v0);
}
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec_ref(v_a_1607_);
lean_dec(v_a_1606_);
lean_dec_ref(v_a_1605_);
lean_dec_ref(v_e_1604_);
return v_res_1612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpOr(lean_object* v_e_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_){
_start:
{
return l_Lean_Meta_Grind_NormSym_simpOr___redArg(v_e_1613_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpOr___boxed(lean_object* v_e_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_){
_start:
{
lean_object* v_res_1637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpOr(v_e_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_);
v_res_1637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1637_, 0, _res.v0);
}
lean_dec(v_a_1635_);
lean_dec_ref(v_a_1634_);
lean_dec(v_a_1633_);
lean_dec_ref(v_a_1632_);
lean_dec(v_a_1631_);
lean_dec_ref(v_a_1630_);
lean_dec(v_a_1629_);
lean_dec_ref(v_a_1628_);
lean_dec(v_a_1627_);
lean_dec_ref(v_e_1626_);
return v_res_1637_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1638_ = lean_box(0);
v___x_1639_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_1640_ = l_Lean_mkConst(v___x_1639_, v___x_1638_);
return v___x_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0(uint8_t v___x_1641_, uint8_t v___x_1642_, lean_object* v_h_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v___y_1655_; lean_object* v___x_1658_; lean_object* v___y_1659_; uint8_t v___y_1660_; 
v___x_1658_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0, &l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0_once, _init_l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___closed__0);
lean_inc_ref(v_h_1643_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___x_1658_, v_h_1643_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v___y_1659_ = _res.v0;
v___y_1660_ = _res.v1;
}
if (v___y_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; uint8_t v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v___x_1661_ = lean_unsigned_to_nat(1u);
v___x_1662_ = lean_mk_empty_array_with_capacity(v___x_1661_);
v___x_1663_ = lean_array_push(v___x_1662_, v_h_1643_);
v___x_1664_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1663_, v___y_1659_, v___x_1641_, v___x_1642_, v___x_1641_, v___x_1642_, v___x_1664_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
lean_dec_ref(v___x_1663_);
if (v___y_1666_ == 0)
{
lean_object* v___x_1667_; uint8_t v_transparency_1668_; uint8_t v___x_1669_; uint8_t v___x_1670_; 
v___x_1667_ = l_Lean_Meta_Context_config(v___y_1649_);
v_transparency_1668_ = lean_ctor_get_uint8(v___x_1667_, 9);
lean_dec_ref(v___x_1667_);
v___x_1669_ = 1;
v___x_1670_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1668_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_object* v_keyedConfig_1671_; uint8_t v_trackZetaDelta_1672_; lean_object* v_zetaDeltaSet_1673_; lean_object* v_lctx_1674_; lean_object* v_localInstances_1675_; lean_object* v_defEqCtx_x3f_1676_; lean_object* v_synthPendingDepth_1677_; lean_object* v_customCanUnfoldPredicate_x3f_1678_; uint8_t v_univApprox_1679_; uint8_t v_inTypeClassResolution_1680_; uint8_t v_cacheInferType_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v_keyedConfig_1671_ = lean_ctor_get(v___y_1649_, 0);
v_trackZetaDelta_1672_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*7);
v_zetaDeltaSet_1673_ = lean_ctor_get(v___y_1649_, 1);
v_lctx_1674_ = lean_ctor_get(v___y_1649_, 2);
v_localInstances_1675_ = lean_ctor_get(v___y_1649_, 3);
v_defEqCtx_x3f_1676_ = lean_ctor_get(v___y_1649_, 4);
v_synthPendingDepth_1677_ = lean_ctor_get(v___y_1649_, 5);
v_customCanUnfoldPredicate_x3f_1678_ = lean_ctor_get(v___y_1649_, 6);
v_univApprox_1679_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1680_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*7 + 2);
v_cacheInferType_1681_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1671_);
v___x_1682_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1669_, v_keyedConfig_1671_);
lean_inc(v_customCanUnfoldPredicate_x3f_1678_);
lean_inc(v_synthPendingDepth_1677_);
lean_inc(v_defEqCtx_x3f_1676_);
lean_inc_ref(v_localInstances_1675_);
lean_inc_ref(v_lctx_1674_);
lean_inc(v_zetaDeltaSet_1673_);
v___x_1683_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
lean_ctor_set(v___x_1683_, 1, v_zetaDeltaSet_1673_);
lean_ctor_set(v___x_1683_, 2, v_lctx_1674_);
lean_ctor_set(v___x_1683_, 3, v_localInstances_1675_);
lean_ctor_set(v___x_1683_, 4, v_defEqCtx_x3f_1676_);
lean_ctor_set(v___x_1683_, 5, v_synthPendingDepth_1677_);
lean_ctor_set(v___x_1683_, 6, v_customCanUnfoldPredicate_x3f_1678_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7, v_trackZetaDelta_1672_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 1, v_univApprox_1679_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1680_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 3, v_cacheInferType_1681_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse_x27(v___y_1665_, v___x_1683_, v___y_1650_, v___y_1651_, v___y_1652_);
v___x_1684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1684_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1683_, 7);
v___y_1655_ = v___x_1684_;
goto v___jp_1654_;
}
else
{
lean_object* v___x_1685_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse_x27(v___y_1665_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v___x_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1685_, 0, _res.v0);
}
v___y_1655_ = v___x_1685_;
goto v___jp_1654_;
}
}
else
{
struct lean_results_1 _res = {v___y_1665_, v___y_1666_};
return _res;
}
}
else
{
lean_dec_ref(v_h_1643_);
struct lean_results_1 _res = {v___y_1659_, v___y_1660_};
return _res;
}
v___jp_1654_:
{
if (lean_ptr_tag(v___y_1655_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1655_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1655_);
lean_dec_ref(v___y_1655_);
return _res;
}
else
{
lean_object* v_a_1656_; uint8_t v_tag_1657_; 
v_a_1656_ = lean_ctor_get(v___y_1655_, 0);
lean_inc(v_a_1656_);
lean_dec_ref_known(v___y_1655_, 1);
v_tag_1657_ = 1;
struct lean_results_1 _res = {v_a_1656_, v_tag_1657_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___boxed(lean_object* v___x_1686_, lean_object* v___x_1687_, lean_object* v_h_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
uint8_t v___x_25723__boxed_1699_; uint8_t v___x_25724__boxed_1700_; lean_object* v_res_1701_; 
v___x_25723__boxed_1699_ = lean_unbox(v___x_1686_);
v___x_25724__boxed_1700_ = lean_unbox(v___x_1687_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0(v___x_25723__boxed_1699_, v___x_25724__boxed_1700_, v_h_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
return v_res_1701_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1702_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0);
v___x_1704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
return v___x_1704_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1705_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1706_ = lean_unsigned_to_nat(0u);
v___x_1707_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
lean_ctor_set(v___x_1707_, 2, v___x_1706_);
lean_ctor_set(v___x_1707_, 3, v___x_1706_);
lean_ctor_set(v___x_1707_, 4, v___x_1705_);
lean_ctor_set(v___x_1707_, 5, v___x_1705_);
lean_ctor_set(v___x_1707_, 6, v___x_1705_);
lean_ctor_set(v___x_1707_, 7, v___x_1705_);
lean_ctor_set(v___x_1707_, 8, v___x_1705_);
lean_ctor_set(v___x_1707_, 9, v___x_1705_);
lean_ctor_set(v___x_1707_, 10, v___x_1705_);
return v___x_1707_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = lean_unsigned_to_nat(32u);
v___x_1709_ = lean_mk_empty_array_with_capacity(v___x_1708_);
v___x_1710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
return v___x_1710_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4(void){
_start:
{
size_t v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1711_ = ((size_t)5ULL);
v___x_1712_ = lean_unsigned_to_nat(0u);
v___x_1713_ = lean_unsigned_to_nat(32u);
v___x_1714_ = lean_mk_empty_array_with_capacity(v___x_1713_);
v___x_1715_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3);
v___x_1716_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
lean_ctor_set(v___x_1716_, 1, v___x_1714_);
lean_ctor_set(v___x_1716_, 2, v___x_1712_);
lean_ctor_set(v___x_1716_, 3, v___x_1712_);
lean_ctor_set_usize(v___x_1716_, 4, v___x_1711_);
return v___x_1716_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1717_ = lean_box(1);
v___x_1718_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4);
v___x_1719_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1720_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1719_);
lean_ctor_set(v___x_1720_, 1, v___x_1718_);
lean_ctor_set(v___x_1720_, 2, v___x_1717_);
return v___x_1720_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1722_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6));
v___x_1723_ = l_Lean_stringToMessageData(v___x_1722_);
return v___x_1723_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1725_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8));
v___x_1726_ = l_Lean_stringToMessageData(v___x_1725_);
return v___x_1726_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11(void){
_start:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1728_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10));
v___x_1729_ = l_Lean_stringToMessageData(v___x_1728_);
return v___x_1729_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13(void){
_start:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1731_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12));
v___x_1732_ = l_Lean_stringToMessageData(v___x_1731_);
return v___x_1732_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15(void){
_start:
{
lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1734_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14));
v___x_1735_ = l_Lean_stringToMessageData(v___x_1734_);
return v___x_1735_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1737_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16));
v___x_1738_ = l_Lean_stringToMessageData(v___x_1737_);
return v___x_1738_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19(void){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18));
v___x_1741_ = l_Lean_stringToMessageData(v___x_1740_);
return v___x_1741_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21(void){
_start:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1743_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20));
v___x_1744_ = l_Lean_stringToMessageData(v___x_1743_);
return v___x_1744_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22));
v___x_1747_ = l_Lean_stringToMessageData(v___x_1746_);
return v___x_1747_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25(void){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1749_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24));
v___x_1750_ = l_Lean_stringToMessageData(v___x_1749_);
return v___x_1750_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___x_1752_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26));
v___x_1753_ = l_Lean_stringToMessageData(v___x_1752_);
return v___x_1753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_1754_, lean_object* v_declHint_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v_env_1760_; uint8_t v___x_1761_; 
v___x_1758_ = lean_box(0);
v___x_1759_ = lean_st_ref_get(v___y_1756_);
v_env_1760_ = lean_ctor_get(v___x_1759_, 0);
lean_inc_ref(v_env_1760_);
lean_dec(v___x_1759_);
v___x_1761_ = l_Lean_Name_isAnonymous(v_declHint_1755_);
if (v___x_1761_ == 0)
{
uint8_t v_isExporting_1762_; 
v_isExporting_1762_ = lean_ctor_get_uint8(v_env_1760_, sizeof(void*)*13);
if (v_isExporting_1762_ == 0)
{
uint8_t v_tag_1763_; 
lean_dec_ref(v_env_1760_);
lean_dec(v_declHint_1755_);
v_tag_1763_ = 0;
struct lean_results_1 _res = {v_msg_1754_, v_tag_1763_};
return _res;
}
else
{
lean_object* v___x_1764_; uint8_t v___x_1765_; 
lean_inc_ref(v_env_1760_);
v___x_1764_ = l_Lean_Environment_setExporting(v_env_1760_, v___x_1761_);
v___x_1765_ = l_Lean_Environment_contains(v___x_1764_, v_declHint_1755_, v_isExporting_1762_);
if (v___x_1765_ == 0)
{
uint8_t v_tag_1766_; 
lean_dec_ref(v___x_1764_);
lean_dec_ref(v_env_1760_);
lean_dec(v_declHint_1755_);
v_tag_1766_ = 0;
struct lean_results_1 _res = {v_msg_1754_, v_tag_1766_};
return _res;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v_c_1772_; lean_object* v___x_1773_; 
v___x_1767_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2);
v___x_1768_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5);
v___x_1769_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1764_);
v___x_1770_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1764_);
lean_ctor_set(v___x_1770_, 1, v___x_1767_);
lean_ctor_set(v___x_1770_, 2, v___x_1768_);
lean_ctor_set(v___x_1770_, 3, v___x_1769_);
lean_inc(v_declHint_1755_);
v___x_1771_ = l_Lean_MessageData_ofConstName(v_declHint_1755_, v___x_1761_);
v_c_1772_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1772_, 0, v___x_1770_);
lean_ctor_set(v_c_1772_, 1, v___x_1771_);
v___x_1773_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1764_, v_declHint_1755_);
lean_dec_ref(v___x_1764_);
if (!lean_is_scalar(v___x_1773_))
{
lean_object* v_val_1781_; lean_object* v___x_1782_; lean_object* v_modules_1783_; lean_object* v_moduleNames_1784_; lean_object* v_mod_1785_; uint8_t v___x_1798_; 
v_val_1781_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_val_1781_);
lean_dec_ref_known(v___x_1773_, 1);
v___x_1782_ = l_Lean_Environment_header(v_env_1760_);
lean_dec_ref(v_env_1760_);
v_modules_1783_ = lean_ctor_get(v___x_1782_, 3);
lean_inc_ref(v_modules_1783_);
v_moduleNames_1784_ = lean_ctor_get(v___x_1782_, 4);
lean_inc_ref(v_moduleNames_1784_);
lean_dec_ref(v___x_1782_);
v_mod_1785_ = lean_array_get(v___x_1758_, v_moduleNames_1784_, v_val_1781_);
lean_dec_ref(v_moduleNames_1784_);
v___x_1798_ = l_Lean_isPrivateName(v_declHint_1755_);
lean_dec(v_declHint_1755_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = lean_array_get_size(v_modules_1783_);
v___x_1800_ = lean_nat_dec_lt(v_val_1781_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_dec_ref(v_modules_1783_);
lean_dec(v_val_1781_);
goto v___jp_1786_;
}
else
{
lean_object* v___x_1801_; lean_object* v_toImport_1802_; uint8_t v_isExported_1803_; 
v___x_1801_ = lean_array_fget(v_modules_1783_, v_val_1781_);
lean_dec(v_val_1781_);
lean_dec_ref(v_modules_1783_);
v_toImport_1802_ = lean_ctor_get(v___x_1801_, 0);
lean_inc_ref(v_toImport_1802_);
lean_dec(v___x_1801_);
v_isExported_1803_ = lean_ctor_get_uint8(v_toImport_1802_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1802_);
if (v_isExported_1803_ == 0)
{
goto v___jp_1786_;
}
else
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; uint8_t v_tag_1817_; 
v___x_1804_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17);
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1804_);
lean_ctor_set(v___x_1805_, 1, v_c_1772_);
v___x_1806_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19);
v___x_1807_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1807_, 0, v___x_1805_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
v___x_1808_ = l_Lean_MessageData_ofName(v_mod_1785_);
lean_inc_ref(v___x_1808_);
v___x_1809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1807_);
lean_ctor_set(v___x_1809_, 1, v___x_1808_);
v___x_1810_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21);
v___x_1811_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1809_);
lean_ctor_set(v___x_1811_, 1, v___x_1810_);
v___x_1812_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1811_);
lean_ctor_set(v___x_1812_, 1, v___x_1808_);
v___x_1813_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23);
v___x_1814_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1812_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
v___x_1815_ = l_Lean_MessageData_note(v___x_1814_);
v___x_1816_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1816_, 0, v_msg_1754_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___x_1816_, v_tag_1817_};
return _res;
}
}
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; uint8_t v_tag_1828_; 
lean_dec_ref(v_modules_1783_);
lean_dec(v_val_1781_);
v___x_1818_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1819_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
lean_ctor_set(v___x_1819_, 1, v_c_1772_);
v___x_1820_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25);
v___x_1821_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1819_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
v___x_1822_ = l_Lean_MessageData_ofName(v_mod_1785_);
v___x_1823_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1821_);
lean_ctor_set(v___x_1823_, 1, v___x_1822_);
v___x_1824_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27);
v___x_1825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1823_);
lean_ctor_set(v___x_1825_, 1, v___x_1824_);
v___x_1826_ = l_Lean_MessageData_note(v___x_1825_);
v___x_1827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1827_, 0, v_msg_1754_);
lean_ctor_set(v___x_1827_, 1, v___x_1826_);
v_tag_1828_ = 0;
struct lean_results_1 _res = {v___x_1827_, v_tag_1828_};
return _res;
}
v___jp_1786_:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v_tag_1797_; 
v___x_1787_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11);
v___x_1788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1787_);
lean_ctor_set(v___x_1788_, 1, v_c_1772_);
v___x_1789_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13);
v___x_1790_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1788_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = l_Lean_MessageData_ofName(v_mod_1785_);
v___x_1792_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1790_);
lean_ctor_set(v___x_1792_, 1, v___x_1791_);
v___x_1793_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15);
v___x_1794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1792_);
lean_ctor_set(v___x_1794_, 1, v___x_1793_);
v___x_1795_ = l_Lean_MessageData_note(v___x_1794_);
v___x_1796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1796_, 0, v_msg_1754_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v_tag_1797_ = 0;
struct lean_results_1 _res = {v___x_1796_, v_tag_1797_};
return _res;
}
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; uint8_t v_tag_1780_; 
lean_dec_ref(v_env_1760_);
lean_dec(v_declHint_1755_);
v___x_1774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
lean_ctor_set(v___x_1775_, 1, v_c_1772_);
v___x_1776_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9);
v___x_1777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1775_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = l_Lean_MessageData_note(v___x_1777_);
v___x_1779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1779_, 0, v_msg_1754_);
lean_ctor_set(v___x_1779_, 1, v___x_1778_);
v_tag_1780_ = 0;
struct lean_results_1 _res = {v___x_1779_, v_tag_1780_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1829_; 
lean_dec_ref(v_env_1760_);
lean_dec(v_declHint_1755_);
v_tag_1829_ = 0;
struct lean_results_1 _res = {v_msg_1754_, v_tag_1829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_1830_, lean_object* v_declHint_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v_res_1834_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1830_, v_declHint_1831_, v___y_1832_);
v_res_1834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1834_, 0, _res.v0);
}
lean_dec(v___y_1832_);
return v_res_1834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_msg_1835_, lean_object* v_declHint_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v___y_1847_; uint8_t v___y_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; uint8_t v_tag_1851_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1835_, v_declHint_1836_, v___y_1845_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
v___x_1849_ = l_Lean_unknownIdentifierMessageTag;
v___x_1850_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1849_);
lean_ctor_set(v___x_1850_, 1, v___y_1847_);
v_tag_1851_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1851_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1852_, lean_object* v_declHint_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v_res_1864_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(v_msg_1852_, v_declHint_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_);
v_res_1864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1864_, 0, _res.v0);
}
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
lean_dec(v___y_1858_);
lean_dec_ref(v___y_1857_);
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v___y_1854_);
return v_res_1864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(lean_object* v_msgData_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_){
_start:
{
lean_object* v___x_1871_; lean_object* v_env_1872_; uint8_t v___x_1873_; lean_object* v_env_1874_; lean_object* v___x_1875_; lean_object* v_toCold_1876_; lean_object* v_mctx_1877_; lean_object* v_lctx_1878_; lean_object* v_options_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; uint8_t v_tag_1882_; 
v___x_1871_ = lean_st_ref_get(v___y_1869_);
v_env_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc_ref(v_env_1872_);
lean_dec(v___x_1871_);
v___x_1873_ = 0;
v_env_1874_ = l_Lean_Environment_setRecordingDeps(v_env_1872_, v___x_1873_);
v___x_1875_ = lean_st_ref_get(v___y_1867_);
v_toCold_1876_ = lean_ctor_get(v___y_1868_, 0);
v_mctx_1877_ = lean_ctor_get(v___x_1875_, 0);
lean_inc_ref(v_mctx_1877_);
lean_dec(v___x_1875_);
v_lctx_1878_ = lean_ctor_get(v___y_1866_, 2);
v_options_1879_ = lean_ctor_get(v_toCold_1876_, 2);
lean_inc_ref(v_options_1879_);
lean_inc_ref(v_lctx_1878_);
v___x_1880_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1880_, 0, v_env_1874_);
lean_ctor_set(v___x_1880_, 1, v_mctx_1877_);
lean_ctor_set(v___x_1880_, 2, v_lctx_1878_);
lean_ctor_set(v___x_1880_, 3, v_options_1879_);
v___x_1881_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v_msgData_1865_);
v_tag_1882_ = 0;
struct lean_results_1 _res = {v___x_1881_, v_tag_1882_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10___boxed(lean_object* v_msgData_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v_res_1889_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(v_msgData_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
v_res_1889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1889_, 0, _res.v0);
}
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
return v_res_1889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(lean_object* v_msg_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
lean_object* v_ref_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; lean_object* v___x_1899_; uint8_t v_tag_1900_; 
v_ref_1896_ = lean_ctor_get(v___y_1893_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(v_msg_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_inc(v_ref_1896_);
v___x_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1899_, 0, v_ref_1896_);
lean_ctor_set(v___x_1899_, 1, v___y_1897_);
v_tag_1900_ = 1;
struct lean_results_1 _res = {v___x_1899_, v_tag_1900_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object* v_msg_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
lean_object* v_res_1907_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
v_res_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1907_, 0, _res.v0);
}
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(lean_object* v_ref_1908_, lean_object* v_msg_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_){
_start:
{
lean_object* v_toCold_1920_; lean_object* v_currRecDepth_1921_; lean_object* v_ref_1922_; uint16_t v_optionFlags_1923_; uint8_t v_suppressElabErrors_1924_; uint8_t v_checkDeprecated_1925_; uint8_t v_isRecordingDeps_1926_; lean_object* v_ref_1927_; lean_object* v___x_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v_toCold_1920_ = lean_ctor_get(v___y_1917_, 0);
v_currRecDepth_1921_ = lean_ctor_get(v___y_1917_, 1);
v_ref_1922_ = lean_ctor_get(v___y_1917_, 2);
v_optionFlags_1923_ = lean_ctor_get_uint16(v___y_1917_, sizeof(void*)*3);
v_suppressElabErrors_1924_ = lean_ctor_get_uint8(v___y_1917_, sizeof(void*)*3 + 2);
v_checkDeprecated_1925_ = lean_ctor_get_uint8(v___y_1917_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1926_ = lean_ctor_get_uint8(v___y_1917_, sizeof(void*)*3 + 4);
v_ref_1927_ = l_Lean_replaceRef(v_ref_1908_, v_ref_1922_);
lean_inc(v_currRecDepth_1921_);
lean_inc_ref(v_toCold_1920_);
v___x_1928_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1928_, 0, v_toCold_1920_);
lean_ctor_set(v___x_1928_, 1, v_currRecDepth_1921_);
lean_ctor_set(v___x_1928_, 2, v_ref_1927_);
lean_ctor_set_uint16(v___x_1928_, sizeof(void*)*3, v_optionFlags_1923_);
lean_ctor_set_uint8(v___x_1928_, sizeof(void*)*3 + 2, v_suppressElabErrors_1924_);
lean_ctor_set_uint8(v___x_1928_, sizeof(void*)*3 + 3, v_checkDeprecated_1925_);
lean_ctor_set_uint8(v___x_1928_, sizeof(void*)*3 + 4, v_isRecordingDeps_1926_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_1909_, v___y_1915_, v___y_1916_, v___x_1928_, v___y_1918_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
lean_dec_ref_known(v___x_1928_, 3);
struct lean_results_1 _res = {v___y_1929_, v___y_1930_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_ref_1931_, lean_object* v_msg_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
lean_object* v_res_1943_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_1931_, v_msg_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_);
v_res_1943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1943_, 0, _res.v0);
}
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
lean_dec(v___y_1937_);
lean_dec_ref(v___y_1936_);
lean_dec(v___y_1935_);
lean_dec_ref(v___y_1934_);
lean_dec(v___y_1933_);
lean_dec(v_ref_1931_);
return v_res_1943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(lean_object* v_ref_1944_, lean_object* v_msg_1945_, lean_object* v_declHint_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___y_1957_; uint8_t v___y_1958_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(v_msg_1945_, v_declHint_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v___y_1957_ = _res.v0;
v___y_1958_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_1944_, v___y_1957_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg___boxed(lean_object* v_ref_1961_, lean_object* v_msg_1962_, lean_object* v_declHint_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_1961_, v_msg_1962_, v_declHint_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec(v_ref_1961_);
return v_res_1974_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1976_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_1977_ = l_Lean_stringToMessageData(v___x_1976_);
return v___x_1977_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2));
v___x_1980_ = l_Lean_stringToMessageData(v___x_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_1981_, lean_object* v_constName_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
lean_object* v___x_1993_; uint8_t v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1993_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1994_ = 0;
lean_inc(v_constName_1982_);
v___x_1995_ = l_Lean_MessageData_ofConstName(v_constName_1982_, v___x_1994_);
v___x_1996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1993_);
lean_ctor_set(v___x_1996_, 1, v___x_1995_);
v___x_1997_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3);
v___x_1998_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1996_);
lean_ctor_set(v___x_1998_, 1, v___x_1997_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_1981_, v___x_1998_, v_constName_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_2001_, lean_object* v_constName_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v_res_2013_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_2001_, v_constName_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_);
v_res_2013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2013_, 0, _res.v0);
}
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec(v_ref_2001_);
return v_res_2013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_){
_start:
{
lean_object* v_ref_2025_; 
v_ref_2025_ = lean_ctor_get(v___y_2022_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_2025_, v_constName_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
return v_res_2039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0(lean_object* v_constName_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
lean_object* v___x_2051_; lean_object* v_env_2052_; uint8_t v___x_2053_; lean_object* v___x_2054_; 
v___x_2051_ = lean_st_ref_get(v___y_2049_);
v_env_2052_ = lean_ctor_get(v___x_2051_, 0);
lean_inc_ref(v_env_2052_);
lean_dec(v___x_2051_);
v___x_2053_ = 0;
v___x_2054_ = l_Lean_Environment_find_x3f(v_env_2052_, v_constName_2040_, v___x_2053_);
lean_dec_ref(v_env_2052_);
if (!lean_is_scalar(v___x_2054_))
{
lean_object* v_val_2057_; uint8_t v_tag_2058_; 
lean_dec(v_constName_2040_);
v_val_2057_ = lean_ctor_get(v___x_2054_, 0);
lean_inc(v_val_2057_);
lean_dec_ref_known(v___x_2054_, 1);
v_tag_2058_ = 0;
struct lean_results_1 _res = {v_val_2057_, v_tag_2058_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0___boxed(lean_object* v_constName_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0(v_constName_2059_, v___y_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec(v___y_2060_);
return v_res_2070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0(lean_object* v_declName_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
lean_object* v___y_2082_; uint8_t v___y_2083_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0(v_declName_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
v___y_2082_ = _res.v0;
v___y_2083_ = _res.v1;
}
if (v___y_2083_ == 0)
{
if (lean_obj_tag(v___y_2082_) == 5)
{
lean_object* v_val_2084_; uint8_t v_hasLargeElim_2085_; uint8_t v_tag_2086_; lean_object* v___x_2087_; 
v_val_2084_ = lean_ctor_get(v___y_2082_, 0);
lean_inc_ref(v_val_2084_);
lean_dec_ref_known(v___y_2082_, 1);
v_hasLargeElim_2085_ = lean_ctor_get_uint8(v_val_2084_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_2084_);
v_tag_2086_ = 0;
v___x_2087_ = lean_box(v_hasLargeElim_2085_);
struct lean_results_1 _res = {v___x_2087_, v_tag_2086_};
return _res;
}
else
{
uint8_t v___x_2088_; uint8_t v_tag_2089_; lean_object* v___x_2090_; 
lean_dec(v___y_2082_);
v___x_2088_ = 0;
v_tag_2089_ = 0;
v___x_2090_ = lean_box(v___x_2088_);
struct lean_results_1 _res = {v___x_2090_, v_tag_2089_};
return _res;
}
}
else
{
uint8_t v_tag_2091_; 
v_tag_2091_ = 1;
struct lean_results_1 _res = {v___y_2082_, v_tag_2091_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0___boxed(lean_object* v_declName_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0(v_declName_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2093_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0(lean_object* v_k_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v_b_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v___x_2116_; 
lean_inc(v___y_2114_);
lean_inc_ref(v___y_2113_);
lean_inc(v___y_2112_);
lean_inc_ref(v___y_2111_);
lean_inc(v___y_2109_);
lean_inc_ref(v___y_2108_);
lean_inc(v___y_2107_);
lean_inc_ref(v___y_2106_);
lean_inc(v___y_2105_);
v___x_2116_ = lean_apply_11(v_k_2104_, v_b_2110_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2116_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2116_);
lean_dec_ref(v___x_2116_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_k_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v_b_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0(v_k_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_, v_b_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
lean_dec(v___y_2122_);
lean_dec_ref(v___y_2121_);
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
return v_res_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg(lean_object* v_name_2130_, uint8_t v_bi_2131_, lean_object* v_type_2132_, lean_object* v_k_2133_, uint8_t v_kind_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
lean_object* v___f_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; 
lean_inc(v___y_2139_);
lean_inc_ref(v___y_2138_);
lean_inc(v___y_2137_);
lean_inc_ref(v___y_2136_);
lean_inc(v___y_2135_);
v___f_2145_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_2145_, 0, v_k_2133_);
lean_closure_set(v___f_2145_, 1, v___y_2135_);
lean_closure_set(v___f_2145_, 2, v___y_2136_);
lean_closure_set(v___f_2145_, 3, v___y_2137_);
lean_closure_set(v___f_2145_, 4, v___y_2138_);
lean_closure_set(v___f_2145_, 5, v___y_2139_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2130_, v_bi_2131_, v_type_2132_, v___f_2145_, v_kind_2134_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v___y_2146_ = _res.v0;
v___y_2147_ = _res.v1;
}
if (v___y_2147_ == 0)
{
struct lean_results_1 _res = {v___y_2146_, v___y_2147_};
return _res;
}
else
{
uint8_t v_tag_2148_; 
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2146_, v_tag_2148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg___boxed(lean_object* v_name_2149_, lean_object* v_bi_2150_, lean_object* v_type_2151_, lean_object* v_k_2152_, lean_object* v_kind_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
uint8_t v_bi_boxed_2164_; uint8_t v_kind_boxed_2165_; lean_object* v_res_2166_; 
v_bi_boxed_2164_ = lean_unbox(v_bi_2150_);
v_kind_boxed_2165_ = lean_unbox(v_kind_2153_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg(v_name_2149_, v_bi_boxed_2164_, v_type_2151_, v_k_2152_, v_kind_boxed_2165_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_);
v_res_2166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2166_, 0, _res.v0);
}
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
return v_res_2166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(lean_object* v_name_2167_, lean_object* v_type_2168_, lean_object* v_k_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
uint8_t v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = 0;
v___x_2181_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg(v_name_2167_, v___x_2180_, v_type_2168_, v_k_2169_, v___x_2181_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg___boxed(lean_object* v_name_2184_, lean_object* v_type_2185_, lean_object* v_k_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_){
_start:
{
lean_object* v_res_2197_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(v_name_2184_, v_type_2185_, v_k_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
v_res_2197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2197_, 0, _res.v0);
}
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec(v___y_2193_);
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
return v_res_2197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_reduceCtorEq(lean_object* v_e_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_){
_start:
{
lean_object* v___x_2215_; uint8_t v___x_2216_; 
v___x_2215_ = l_Lean_Expr_cleanupAnnotations(v_e_2201_);
v___x_2216_ = l_Lean_Expr_isApp(v___x_2215_);
if (v___x_2216_ == 0)
{
lean_dec_ref(v___x_2215_);
lean_dec_ref(v_e_2201_);
goto v___jp_2212_;
}
else
{
lean_object* v___x_2217_; uint8_t v___x_2218_; 
v___x_2217_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2215_);
v___x_2218_ = l_Lean_Expr_isApp(v___x_2217_);
if (v___x_2218_ == 0)
{
lean_dec_ref(v___x_2217_);
lean_dec_ref(v___x_2215_);
lean_dec_ref(v_e_2201_);
goto v___jp_2212_;
}
else
{
lean_object* v___x_2219_; uint8_t v___x_2220_; 
v___x_2219_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2217_);
v___x_2220_ = l_Lean_Expr_isApp(v___x_2219_);
if (v___x_2220_ == 0)
{
lean_dec_ref(v___x_2219_);
lean_dec_ref(v___x_2217_);
lean_dec_ref(v___x_2215_);
lean_dec_ref(v_e_2201_);
goto v___jp_2212_;
}
else
{
lean_object* v___x_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2221_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2219_);
lean_dec_ref(v___x_2219_);
v___x_2222_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpEq___closed__1));
v___x_2223_ = l_Lean_Expr_isConstOf(v___x_2221_, v___x_2222_);
lean_dec_ref(v___x_2221_);
if (v___x_2223_ == 0)
{
lean_dec_ref(v___x_2217_);
lean_dec_ref(v___x_2215_);
lean_dec_ref(v_e_2201_);
goto v___jp_2212_;
}
else
{
lean_object* v_arg_2224_; lean_object* v_arg_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; 
v_arg_2224_ = lean_ctor_get(v___x_2215_, 1);
lean_inc_ref(v_arg_2224_);
lean_dec_ref(v___x_2215_);
v_arg_2225_ = lean_ctor_get(v___x_2217_, 1);
lean_inc_ref(v_arg_2225_);
lean_dec_ref(v___x_2217_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_arg_2225_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_);
v___y_2226_ = _res.v0;
v___y_2227_ = _res.v1;
}
if (v___y_2227_ == 0)
{
if (lean_obj_tag(v___y_2226_) == 1)
{
lean_object* v_val_2228_; lean_object* v___y_2229_; uint8_t v___y_2230_; 
v_val_2228_ = lean_ctor_get(v___y_2226_, 0);
lean_inc(v_val_2228_);
lean_dec_ref_known(v___y_2226_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_arg_2224_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_);
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
if (v___y_2230_ == 0)
{
if (lean_obj_tag(v___y_2229_) == 1)
{
lean_object* v_toConstantVal_2231_; lean_object* v_val_2232_; lean_object* v_toConstantVal_2233_; lean_object* v_induct_2234_; lean_object* v_name_2235_; lean_object* v_name_2236_; uint8_t v___x_2237_; 
v_toConstantVal_2231_ = lean_ctor_get(v_val_2228_, 0);
lean_inc_ref(v_toConstantVal_2231_);
v_val_2232_ = lean_ctor_get(v___y_2229_, 0);
lean_inc(v_val_2232_);
lean_dec_ref_known(v___y_2229_, 1);
v_toConstantVal_2233_ = lean_ctor_get(v_val_2232_, 0);
lean_inc_ref(v_toConstantVal_2233_);
lean_dec(v_val_2232_);
v_induct_2234_ = lean_ctor_get(v_val_2228_, 1);
lean_inc(v_induct_2234_);
lean_dec(v_val_2228_);
v_name_2235_ = lean_ctor_get(v_toConstantVal_2231_, 0);
lean_inc(v_name_2235_);
lean_dec_ref(v_toConstantVal_2231_);
v_name_2236_ = lean_ctor_get(v_toConstantVal_2233_, 0);
lean_inc(v_name_2236_);
lean_dec_ref(v_toConstantVal_2233_);
v___x_2237_ = lean_name_eq(v_name_2235_, v_name_2236_);
lean_dec(v_name_2236_);
lean_dec(v_name_2235_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___f_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; 
v___x_2238_ = lean_box(v___x_2237_);
v___x_2239_ = lean_box(v___x_2223_);
v___f_2240_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_NormSym_reduceCtorEq___lam__0___boxed), 13, 2);
lean_closure_set(v___f_2240_, 0, v___x_2238_);
lean_closure_set(v___f_2240_, 1, v___x_2239_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0(v_induct_2234_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_);
v___y_2241_ = _res.v0;
v___y_2242_ = _res.v1;
}
if (v___y_2242_ == 0)
{
uint8_t v___x_2243_; 
v___x_2243_ = lean_unbox(v___y_2241_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; uint8_t v___x_2245_; uint8_t v___x_2246_; uint8_t v_tag_2247_; 
lean_dec_ref(v___f_2240_);
lean_dec_ref(v_e_2201_);
v___x_2244_ = lean_alloc_ctor(0, 0, 2);
v___x_2245_ = lean_unbox(v___y_2241_);
lean_ctor_set_uint8(v___x_2244_, 0, v___x_2245_);
v___x_2246_ = lean_unbox(v___y_2241_);
lean_dec(v___y_2241_);
lean_ctor_set_uint8(v___x_2244_, 1, v___x_2246_);
v_tag_2247_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2247_};
return _res;
}
else
{
lean_object* v___x_2248_; lean_object* v___y_2249_; uint8_t v___y_2250_; 
lean_dec(v___y_2241_);
v___x_2248_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_reduceCtorEq___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(v___x_2248_, v_e_2201_, v___f_2240_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_);
v___y_2249_ = _res.v0;
v___y_2250_ = _res.v1;
}
if (v___y_2250_ == 0)
{
lean_object* v___y_2251_; uint8_t v___y_2252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_2205_);
v___y_2251_ = _res.v0;
v___y_2252_ = _res.v1;
}
if (v___y_2252_ == 0)
{
lean_object* v___x_2253_; uint8_t v_tag_2254_; 
v___x_2253_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2253_, 0, v___y_2251_);
lean_ctor_set(v___x_2253_, 1, v___y_2249_);
lean_ctor_set_uint8(v___x_2253_, sizeof(void*)*2, v___x_2223_);
lean_ctor_set_uint8(v___x_2253_, sizeof(void*)*2 + 1, v___x_2237_);
v_tag_2254_ = 0;
struct lean_results_1 _res = {v___x_2253_, v_tag_2254_};
return _res;
}
else
{
uint8_t v_tag_2255_; 
lean_dec(v___y_2249_);
v_tag_2255_ = 1;
struct lean_results_1 _res = {v___y_2251_, v_tag_2255_};
return _res;
}
}
else
{
uint8_t v_tag_2256_; 
v_tag_2256_ = 1;
struct lean_results_1 _res = {v___y_2249_, v_tag_2256_};
return _res;
}
}
}
else
{
uint8_t v_tag_2257_; 
lean_dec_ref(v___f_2240_);
lean_dec_ref(v_e_2201_);
v_tag_2257_ = 1;
struct lean_results_1 _res = {v___y_2241_, v_tag_2257_};
return _res;
}
}
else
{
lean_object* v___x_2258_; uint8_t v_tag_2259_; 
lean_dec(v_induct_2234_);
lean_dec_ref(v_e_2201_);
v___x_2258_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_2259_ = 0;
struct lean_results_1 _res = {v___x_2258_, v_tag_2259_};
return _res;
}
}
else
{
lean_object* v___x_2260_; uint8_t v_tag_2261_; 
lean_dec(v___y_2229_);
lean_dec(v_val_2228_);
lean_dec_ref(v_e_2201_);
v___x_2260_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_2261_ = 0;
struct lean_results_1 _res = {v___x_2260_, v_tag_2261_};
return _res;
}
}
else
{
uint8_t v_tag_2262_; 
lean_dec(v_val_2228_);
lean_dec_ref(v_e_2201_);
v_tag_2262_ = 1;
struct lean_results_1 _res = {v___y_2229_, v_tag_2262_};
return _res;
}
}
else
{
lean_object* v___x_2263_; uint8_t v_tag_2264_; 
lean_dec(v___y_2226_);
lean_dec_ref(v_arg_2224_);
lean_dec_ref(v_e_2201_);
v___x_2263_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_2264_ = 0;
struct lean_results_1 _res = {v___x_2263_, v_tag_2264_};
return _res;
}
}
else
{
uint8_t v_tag_2265_; 
lean_dec_ref(v_arg_2224_);
lean_dec_ref(v_e_2201_);
v_tag_2265_ = 1;
struct lean_results_1 _res = {v___y_2226_, v_tag_2265_};
return _res;
}
}
}
}
}
v___jp_2212_:
{
lean_object* v___x_2213_; uint8_t v_tag_2214_; 
v___x_2213_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_2214_ = 0;
struct lean_results_1 _res = {v___x_2213_, v_tag_2214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_reduceCtorEq___boxed(lean_object* v_e_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v_res_2277_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_reduceCtorEq(v_e_2266_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_);
v_res_2277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2277_, 0, _res.v0);
}
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec(v_a_2269_);
lean_dec_ref(v_a_2268_);
lean_dec(v_a_2267_);
return v_res_2277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2(lean_object* v_00_u03b1_2278_, lean_object* v_name_2279_, uint8_t v_bi_2280_, lean_object* v_type_2281_, lean_object* v_k_2282_, uint8_t v_kind_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___redArg(v_name_2279_, v_bi_2280_, v_type_2281_, v_k_2282_, v_kind_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2296_, lean_object* v_name_2297_, lean_object* v_bi_2298_, lean_object* v_type_2299_, lean_object* v_k_2300_, lean_object* v_kind_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
uint8_t v_bi_boxed_2312_; uint8_t v_kind_boxed_2313_; lean_object* v_res_2314_; 
v_bi_boxed_2312_ = lean_unbox(v_bi_2298_);
v_kind_boxed_2313_ = lean_unbox(v_kind_2301_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2(v_00_u03b1_2296_, v_name_2297_, v_bi_boxed_2312_, v_type_2299_, v_k_2300_, v_kind_boxed_2313_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v_res_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2314_, 0, _res.v0);
}
lean_dec(v___y_2310_);
lean_dec_ref(v___y_2309_);
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1(lean_object* v_00_u03b1_2315_, lean_object* v_name_2316_, lean_object* v_type_2317_, lean_object* v_k_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(v_name_2316_, v_type_2317_, v_k_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___boxed(lean_object* v_00_u03b1_2331_, lean_object* v_name_2332_, lean_object* v_type_2333_, lean_object* v_k_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
lean_object* v_res_2345_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1(v_00_u03b1_2331_, v_name_2332_, v_type_2333_, v_k_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_);
v_res_2345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2345_, 0, _res.v0);
}
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
return v_res_2345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2346_, lean_object* v_constName_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2360_, lean_object* v_constName_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_){
_start:
{
lean_object* v_res_2372_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1(v_00_u03b1_2360_, v_constName_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_);
v_res_2372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2372_, 0, _res.v0);
}
lean_dec(v___y_2370_);
lean_dec_ref(v___y_2369_);
lean_dec(v___y_2368_);
lean_dec_ref(v___y_2367_);
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v___y_2362_);
return v_res_2372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_2373_, lean_object* v_ref_2374_, lean_object* v_constName_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_2374_, v_constName_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_2388_, lean_object* v_ref_2389_, lean_object* v_constName_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_2388_, v_ref_2389_, v_constName_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v_res_2401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2401_, 0, _res.v0);
}
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec(v___y_2393_);
lean_dec_ref(v___y_2392_);
lean_dec(v___y_2391_);
lean_dec(v_ref_2389_);
return v_res_2401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object* v_00_u03b1_2402_, lean_object* v_ref_2403_, lean_object* v_msg_2404_, lean_object* v_declHint_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_2403_, v_msg_2404_, v_declHint_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2418_, lean_object* v_ref_2419_, lean_object* v_msg_2420_, lean_object* v_declHint_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_){
_start:
{
lean_object* v_res_2432_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(v_00_u03b1_2418_, v_ref_2419_, v_msg_2420_, v_declHint_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
v_res_2432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2432_, 0, _res.v0);
}
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec(v___y_2422_);
lean_dec(v_ref_2419_);
return v_res_2432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(lean_object* v_msg_2433_, lean_object* v_declHint_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_2433_, v_declHint_2434_, v___y_2443_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_2447_, lean_object* v_declHint_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(v_msg_2447_, v_declHint_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2453_);
lean_dec_ref(v___y_2452_);
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
return v_res_2459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_2460_, lean_object* v_ref_2461_, lean_object* v_msg_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_2461_, v_msg_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2475_, lean_object* v_ref_2476_, lean_object* v_msg_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_){
_start:
{
lean_object* v_res_2488_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(v_00_u03b1_2475_, v_ref_2476_, v_msg_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
v_res_2488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2488_, 0, _res.v0);
}
lean_dec(v___y_2486_);
lean_dec_ref(v___y_2485_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec(v_ref_2476_);
return v_res_2488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(lean_object* v_00_u03b1_2489_, lean_object* v_msg_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_2490_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2503_, lean_object* v_msg_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v_res_2515_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(v_00_u03b1_2503_, v_msg_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
return v_res_2515_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot(lean_object* v_e_2516_){
_start:
{
uint8_t v___x_2517_; 
v___x_2517_ = l_Lean_Expr_isForall(v_e_2516_);
if (v___x_2517_ == 0)
{
lean_object* v___x_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; 
v___x_2518_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__3));
v___x_2519_ = lean_unsigned_to_nat(1u);
v___x_2520_ = l_Lean_Expr_isAppOfArity(v_e_2516_, v___x_2518_, v___x_2519_);
return v___x_2520_;
}
else
{
return v___x_2517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot___boxed(lean_object* v_e_2521_){
_start:
{
uint8_t v_res_2522_; lean_object* v_r_2523_; 
v_res_2522_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot(v_e_2521_);
lean_dec_ref(v_e_2521_);
v_r_2523_ = lean_box(v_res_2522_);
return v_r_2523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(lean_object* v_e_2524_, lean_object* v_a_2525_){
_start:
{
if (lean_ptr_tag(v_e_2524_) == 7)
{
lean_object* v_binderName_2527_; lean_object* v_binderType_2528_; lean_object* v_body_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v_tag_2533_; 
v_binderName_2527_ = lean_ctor_get(v_e_2524_, 0);
v_binderType_2528_ = lean_ctor_get(v_e_2524_, 1);
v_body_2529_ = lean_ctor_get(v_e_2524_, 2);
lean_inc_ref(v_body_2529_);
lean_inc_ref(v_binderType_2528_);
v___x_2530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2530_, 0, v_binderType_2528_);
lean_ctor_set(v___x_2530_, 1, v_body_2529_);
lean_inc(v_binderName_2527_);
v___x_2531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2531_, 0, v_binderName_2527_);
lean_ctor_set(v___x_2531_, 1, v___x_2530_);
v___x_2532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
v_tag_2533_ = 0;
struct lean_results_1 _res = {v___x_2532_, v_tag_2533_};
return _res;
}
else
{
lean_object* v___x_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
v___x_2534_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__3));
v___x_2535_ = lean_unsigned_to_nat(1u);
v___x_2536_ = l_Lean_Expr_isAppOfArity(v_e_2524_, v___x_2534_, v___x_2535_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2537_; uint8_t v_tag_2538_; 
v___x_2537_ = lean_box(0);
v_tag_2538_ = 0;
struct lean_results_1 _res = {v___x_2537_, v_tag_2538_};
return _res;
}
else
{
lean_object* v___y_2539_; uint8_t v___y_2540_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_2525_);
v___y_2539_ = _res.v0;
v___y_2540_ = _res.v1;
}
if (v___y_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; uint8_t v_tag_2546_; 
v___x_2541_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__34));
v___x_2542_ = l_Lean_Expr_appArg_x21(v_e_2524_);
v___x_2543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2542_);
lean_ctor_set(v___x_2543_, 1, v___y_2539_);
v___x_2544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2541_);
lean_ctor_set(v___x_2544_, 1, v___x_2543_);
v___x_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2545_, 0, v___x_2544_);
v_tag_2546_ = 0;
struct lean_results_1 _res = {v___x_2545_, v_tag_2546_};
return _res;
}
else
{
uint8_t v_tag_2547_; 
v_tag_2547_ = 1;
struct lean_results_1 _res = {v___y_2539_, v_tag_2547_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg___boxed(lean_object* v_e_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_){
_start:
{
lean_object* v_res_2551_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(v_e_2548_, v_a_2549_);
v_res_2551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2551_, 0, _res.v0);
}
lean_dec_ref(v_a_2549_);
lean_dec_ref(v_e_2548_);
return v_res_2551_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f(lean_object* v_e_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(v_e_2552_, v_a_2553_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___boxed(lean_object* v_e_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v_res_2570_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f(v_e_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
v_res_2570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2570_, 0, _res.v0);
}
lean_dec(v_a_2568_);
lean_dec_ref(v_a_2567_);
lean_dec(v_a_2566_);
lean_dec_ref(v_a_2565_);
lean_dec(v_a_2564_);
lean_dec_ref(v_a_2563_);
lean_dec_ref(v_e_2562_);
return v_res_2570_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0(lean_object* v_fst_2571_, lean_object* v_a_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
lean_object* v___x_2583_; 
v___x_2583_ = lean_expr_instantiate1(v_fst_2571_, v_a_2572_);
return l_Lean_Meta_getLevel(v___x_2583_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0___boxed(lean_object* v_fst_2586_, lean_object* v_a_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_res_2598_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0(v_fst_2586_, v_a_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_);
v_res_2598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2598_, 0, _res.v0);
}
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
lean_dec(v___y_2592_);
lean_dec_ref(v___y_2591_);
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v___y_2588_);
lean_dec_ref(v_a_2587_);
lean_dec_ref(v_fst_2586_);
return v_res_2598_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f(lean_object* v_e_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_){
_start:
{
if (lean_ptr_tag(v_e_2609_) == 7)
{
lean_object* v_binderName_2623_; lean_object* v_binderType_2624_; lean_object* v_body_2625_; uint8_t v_binderInfo_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v_binderName_2623_ = lean_ctor_get(v_e_2609_, 0);
lean_inc(v_binderName_2623_);
v_binderType_2624_ = lean_ctor_get(v_e_2609_, 1);
lean_inc_ref(v_binderType_2624_);
v_body_2625_ = lean_ctor_get(v_e_2609_, 2);
lean_inc_ref(v_body_2625_);
v_binderInfo_2626_ = lean_ctor_get_uint8(v_e_2609_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2609_, 3);
v___x_2627_ = l_Lean_Expr_cleanupAnnotations(v_body_2625_);
lean_dec_ref(v_body_2625_);
v___x_2628_ = l_Lean_Expr_isApp(v___x_2627_);
if (v___x_2628_ == 0)
{
lean_dec_ref(v___x_2627_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
goto v___jp_2620_;
}
else
{
lean_object* v___x_2629_; uint8_t v___x_2630_; 
v___x_2629_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2627_);
v___x_2630_ = l_Lean_Expr_isApp(v___x_2629_);
if (v___x_2630_ == 0)
{
lean_dec_ref(v___x_2629_);
lean_dec_ref(v___x_2627_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
goto v___jp_2620_;
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2632_; uint8_t v___x_2633_; 
v___x_2631_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2629_);
v___x_2632_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__12));
v___x_2633_ = l_Lean_Expr_isConstOf(v___x_2631_, v___x_2632_);
lean_dec_ref(v___x_2631_);
if (v___x_2633_ == 0)
{
lean_dec_ref(v___x_2629_);
lean_dec_ref(v___x_2627_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
goto v___jp_2620_;
}
else
{
lean_object* v_arg_2634_; lean_object* v_arg_2635_; lean_object* v___y_2636_; uint8_t v___y_2637_; 
v_arg_2634_ = lean_ctor_get(v___x_2627_, 1);
lean_inc_ref(v_arg_2634_);
lean_dec_ref(v___x_2627_);
v_arg_2635_ = lean_ctor_get(v___x_2629_, 1);
lean_inc_ref(v_arg_2635_);
lean_dec_ref(v___x_2629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(v_arg_2635_, v_a_2613_);
v___y_2636_ = _res.v0;
v___y_2637_ = _res.v1;
}
if (v___y_2637_ == 0)
{
if (lean_obj_tag(v___y_2636_) == 1)
{
lean_object* v_val_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2696_; 
lean_dec_ref(v_arg_2635_);
v_val_2638_ = lean_ctor_get(v___y_2636_, 0);
v_isSharedCheck_2696_ = !lean_is_exclusive(v___y_2636_);
if (v_isSharedCheck_2696_ == 0)
{
v___x_2640_ = v___y_2636_;
v_isShared_2641_ = v_isSharedCheck_2696_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_val_2638_);
lean_dec(v___y_2636_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2696_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v_snd_2642_; lean_object* v_fst_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2695_; 
v_snd_2642_ = lean_ctor_get(v_val_2638_, 1);
v_fst_2643_ = lean_ctor_get(v_val_2638_, 0);
v_isSharedCheck_2695_ = !lean_is_exclusive(v_val_2638_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2645_ = v_val_2638_;
v_isShared_2646_ = v_isSharedCheck_2695_;
goto v_resetjp_2644_;
}
else
{
lean_inc(v_snd_2642_);
lean_inc(v_fst_2643_);
lean_dec(v_val_2638_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2695_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
lean_object* v_fst_2647_; lean_object* v_snd_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2694_; 
v_fst_2647_ = lean_ctor_get(v_snd_2642_, 0);
v_snd_2648_ = lean_ctor_get(v_snd_2642_, 1);
v_isSharedCheck_2694_ = !lean_is_exclusive(v_snd_2642_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2650_ = v_snd_2642_;
v_isShared_2651_ = v_isSharedCheck_2694_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_snd_2648_);
lean_inc(v_fst_2647_);
lean_dec(v_snd_2642_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2694_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v___f_2652_; lean_object* v___x_2653_; uint8_t v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___y_2658_; uint8_t v___y_2659_; 
lean_inc_n(v_fst_2647_, 3);
v___f_2652_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2652_, 0, v_fst_2647_);
lean_inc_ref(v_arg_2634_);
lean_inc_ref_n(v_binderType_2624_, 4);
lean_inc_n(v_binderName_2623_, 3);
v___x_2653_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v_arg_2634_);
v___x_2654_ = 0;
lean_inc(v_snd_2648_);
lean_inc(v_fst_2643_);
v___x_2655_ = l_Lean_mkLambda(v_fst_2643_, v___x_2654_, v_fst_2647_, v_snd_2648_);
v___x_2656_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v___x_2655_);
v___x_2657_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v_fst_2647_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2624_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
lean_object* v___y_2660_; uint8_t v___y_2661_; 
lean_inc_ref(v_binderType_2624_);
lean_inc(v_binderName_2623_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(v_binderName_2623_, v_binderType_2624_, v___f_2652_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2660_ = _res.v0;
v___y_2661_ = _res.v1;
}
if (v___y_2661_ == 0)
{
lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___y_2665_; uint8_t v___y_2666_; 
v___x_2662_ = lean_unsigned_to_nat(0u);
v___x_2663_ = lean_unsigned_to_nat(1u);
v___x_2664_ = lean_expr_lift_loose_bvars(v_arg_2634_, v___x_2662_, v___x_2663_);
lean_dec_ref(v_arg_2634_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2664_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2665_ = _res.v0;
v___y_2666_ = _res.v1;
}
if (v___y_2666_ == 0)
{
lean_object* v___y_2667_; uint8_t v___y_2668_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_snd_2648_, v___y_2665_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2667_ = _res.v0;
v___y_2668_ = _res.v1;
}
if (v___y_2668_ == 0)
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_fst_2643_, v___x_2654_, v_fst_2647_, v___y_2667_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_object* v___y_2671_; uint8_t v___y_2672_; 
lean_inc_ref(v_binderType_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v___y_2669_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2671_ = _res.v0;
v___y_2672_ = _res.v1;
}
if (v___y_2672_ == 0)
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2676_; 
v___x_2673_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__1));
v___x_2674_ = lean_box(0);
if (v_isShared_2646_ == 0)
{
lean_ctor_set_tag(v___x_2645_, 1);
lean_ctor_set(v___x_2645_, 1, v___x_2674_);
lean_ctor_set(v___x_2645_, 0, v___y_2660_);
v___x_2676_ = v___x_2645_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v___y_2660_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v___x_2674_);
v___x_2676_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2681_; 
v___x_2677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2677_, 0, v___y_2658_);
lean_ctor_set(v___x_2677_, 1, v___x_2676_);
v___x_2678_ = l_Lean_mkConst(v___x_2673_, v___x_2677_);
v___x_2679_ = l_Lean_mkApp4(v___x_2678_, v_binderType_2624_, v___x_2657_, v___x_2653_, v___x_2656_);
if (v_isShared_2651_ == 0)
{
lean_ctor_set(v___x_2650_, 1, v___x_2679_);
lean_ctor_set(v___x_2650_, 0, v___y_2671_);
v___x_2681_ = v___x_2650_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___y_2671_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v___x_2679_);
v___x_2681_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
lean_object* v___x_2683_; 
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 0, v___x_2681_);
v___x_2683_ = v___x_2640_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2681_);
v___x_2683_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
uint8_t v_tag_2684_; 
v_tag_2684_ = 0;
struct lean_results_1 _res = {v___x_2683_, v_tag_2684_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2688_; 
lean_dec(v___y_2660_);
lean_dec(v___y_2658_);
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_del_object(v___x_2650_);
lean_del_object(v___x_2645_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_binderType_2624_);
v_tag_2688_ = 1;
struct lean_results_1 _res = {v___y_2671_, v_tag_2688_};
return _res;
}
}
else
{
uint8_t v_tag_2689_; 
lean_dec(v___y_2660_);
lean_dec(v___y_2658_);
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_del_object(v___x_2650_);
lean_del_object(v___x_2645_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2689_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2689_};
return _res;
}
}
else
{
uint8_t v_tag_2690_; 
lean_dec(v___y_2660_);
lean_dec(v___y_2658_);
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_del_object(v___x_2650_);
lean_dec(v_fst_2647_);
lean_del_object(v___x_2645_);
lean_dec(v_fst_2643_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2690_ = 1;
struct lean_results_1 _res = {v___y_2667_, v_tag_2690_};
return _res;
}
}
else
{
uint8_t v_tag_2691_; 
lean_dec(v___y_2660_);
lean_dec(v___y_2658_);
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_del_object(v___x_2650_);
lean_dec(v_snd_2648_);
lean_dec(v_fst_2647_);
lean_del_object(v___x_2645_);
lean_dec(v_fst_2643_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2691_ = 1;
struct lean_results_1 _res = {v___y_2665_, v_tag_2691_};
return _res;
}
}
else
{
uint8_t v_tag_2692_; 
lean_dec(v___y_2658_);
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_del_object(v___x_2650_);
lean_dec(v_snd_2648_);
lean_dec(v_fst_2647_);
lean_del_object(v___x_2645_);
lean_dec(v_fst_2643_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_arg_2634_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2692_ = 1;
struct lean_results_1 _res = {v___y_2660_, v_tag_2692_};
return _res;
}
}
else
{
uint8_t v_tag_2693_; 
lean_dec_ref(v___x_2657_);
lean_dec_ref(v___x_2656_);
lean_dec_ref(v___x_2653_);
lean_dec_ref(v___f_2652_);
lean_del_object(v___x_2650_);
lean_dec(v_snd_2648_);
lean_dec(v_fst_2647_);
lean_del_object(v___x_2645_);
lean_dec(v_fst_2643_);
lean_del_object(v___x_2640_);
lean_dec_ref(v_arg_2634_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2693_ = 1;
struct lean_results_1 _res = {v___y_2658_, v_tag_2693_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_2697_; uint8_t v___y_2698_; 
lean_dec(v___y_2636_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrNot_x3f___redArg(v_arg_2634_, v_a_2613_);
v___y_2697_ = _res.v0;
v___y_2698_ = _res.v1;
}
lean_dec_ref(v_arg_2634_);
if (v___y_2698_ == 0)
{
if (lean_obj_tag(v___y_2697_) == 1)
{
lean_object* v_val_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2757_; 
v_val_2699_ = lean_ctor_get(v___y_2697_, 0);
v_isSharedCheck_2757_ = !lean_is_exclusive(v___y_2697_);
if (v_isSharedCheck_2757_ == 0)
{
v___x_2701_ = v___y_2697_;
v_isShared_2702_ = v_isSharedCheck_2757_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_val_2699_);
lean_dec(v___y_2697_);
v___x_2701_ = lean_box(0);
v_isShared_2702_ = v_isSharedCheck_2757_;
goto v_resetjp_2700_;
}
v_resetjp_2700_:
{
lean_object* v_snd_2703_; lean_object* v_fst_2704_; lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_2756_; 
v_snd_2703_ = lean_ctor_get(v_val_2699_, 1);
v_fst_2704_ = lean_ctor_get(v_val_2699_, 0);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_val_2699_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2706_ = v_val_2699_;
v_isShared_2707_ = v_isSharedCheck_2756_;
goto v_resetjp_2705_;
}
else
{
lean_inc(v_snd_2703_);
lean_inc(v_fst_2704_);
lean_dec(v_val_2699_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_2756_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
lean_object* v_fst_2708_; lean_object* v_snd_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2755_; 
v_fst_2708_ = lean_ctor_get(v_snd_2703_, 0);
v_snd_2709_ = lean_ctor_get(v_snd_2703_, 1);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_snd_2703_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2711_ = v_snd_2703_;
v_isShared_2712_ = v_isSharedCheck_2755_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_snd_2709_);
lean_inc(v_fst_2708_);
lean_dec(v_snd_2703_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2755_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v___f_2713_; lean_object* v___x_2714_; uint8_t v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___y_2719_; uint8_t v___y_2720_; 
lean_inc_n(v_fst_2708_, 3);
v___f_2713_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2713_, 0, v_fst_2708_);
lean_inc_ref(v_arg_2635_);
lean_inc_ref_n(v_binderType_2624_, 4);
lean_inc_n(v_binderName_2623_, 3);
v___x_2714_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v_arg_2635_);
v___x_2715_ = 0;
lean_inc(v_snd_2709_);
lean_inc(v_fst_2704_);
v___x_2716_ = l_Lean_mkLambda(v_fst_2704_, v___x_2715_, v_fst_2708_, v_snd_2709_);
v___x_2717_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v___x_2716_);
v___x_2718_ = l_Lean_mkLambda(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v_fst_2708_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2624_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
lean_object* v___y_2721_; uint8_t v___y_2722_; 
lean_inc_ref(v_binderType_2624_);
lean_inc(v_binderName_2623_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1___redArg(v_binderName_2623_, v_binderType_2624_, v___f_2713_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2721_ = _res.v0;
v___y_2722_ = _res.v1;
}
if (v___y_2722_ == 0)
{
lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___y_2726_; uint8_t v___y_2727_; 
v___x_2723_ = lean_unsigned_to_nat(0u);
v___x_2724_ = lean_unsigned_to_nat(1u);
v___x_2725_ = lean_expr_lift_loose_bvars(v_arg_2635_, v___x_2723_, v___x_2724_);
lean_dec_ref(v_arg_2635_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2725_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2726_ = _res.v0;
v___y_2727_ = _res.v1;
}
if (v___y_2727_ == 0)
{
lean_object* v___y_2728_; uint8_t v___y_2729_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_2726_, v_snd_2709_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2728_ = _res.v0;
v___y_2729_ = _res.v1;
}
if (v___y_2729_ == 0)
{
lean_object* v___y_2730_; uint8_t v___y_2731_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_fst_2704_, v___x_2715_, v_fst_2708_, v___y_2728_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2730_ = _res.v0;
v___y_2731_ = _res.v1;
}
if (v___y_2731_ == 0)
{
lean_object* v___y_2732_; uint8_t v___y_2733_; 
lean_inc_ref(v_binderType_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__2___redArg(v_binderName_2623_, v_binderInfo_2626_, v_binderType_2624_, v___y_2730_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
if (v___y_2733_ == 0)
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2737_; 
v___x_2734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___closed__3));
v___x_2735_ = lean_box(0);
if (v_isShared_2707_ == 0)
{
lean_ctor_set_tag(v___x_2706_, 1);
lean_ctor_set(v___x_2706_, 1, v___x_2735_);
lean_ctor_set(v___x_2706_, 0, v___y_2721_);
v___x_2737_ = v___x_2706_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___y_2721_);
lean_ctor_set(v_reuseFailAlloc_2748_, 1, v___x_2735_);
v___x_2737_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2742_; 
v___x_2738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___y_2719_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
v___x_2739_ = l_Lean_mkConst(v___x_2734_, v___x_2738_);
v___x_2740_ = l_Lean_mkApp4(v___x_2739_, v_binderType_2624_, v___x_2718_, v___x_2714_, v___x_2717_);
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 1, v___x_2740_);
lean_ctor_set(v___x_2711_, 0, v___y_2732_);
v___x_2742_ = v___x_2711_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___y_2732_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v___x_2740_);
v___x_2742_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
lean_object* v___x_2744_; 
if (v_isShared_2702_ == 0)
{
lean_ctor_set(v___x_2701_, 0, v___x_2742_);
v___x_2744_ = v___x_2701_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2742_);
v___x_2744_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
uint8_t v_tag_2745_; 
v_tag_2745_ = 0;
struct lean_results_1 _res = {v___x_2744_, v_tag_2745_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2749_; 
lean_dec(v___y_2721_);
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_del_object(v___x_2711_);
lean_del_object(v___x_2706_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_binderType_2624_);
v_tag_2749_ = 1;
struct lean_results_1 _res = {v___y_2732_, v_tag_2749_};
return _res;
}
}
else
{
uint8_t v_tag_2750_; 
lean_dec(v___y_2721_);
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_del_object(v___x_2711_);
lean_del_object(v___x_2706_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2750_ = 1;
struct lean_results_1 _res = {v___y_2730_, v_tag_2750_};
return _res;
}
}
else
{
uint8_t v_tag_2751_; 
lean_dec(v___y_2721_);
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_del_object(v___x_2711_);
lean_dec(v_fst_2708_);
lean_del_object(v___x_2706_);
lean_dec(v_fst_2704_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2751_ = 1;
struct lean_results_1 _res = {v___y_2728_, v_tag_2751_};
return _res;
}
}
else
{
uint8_t v_tag_2752_; 
lean_dec(v___y_2721_);
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_del_object(v___x_2711_);
lean_dec(v_snd_2709_);
lean_dec(v_fst_2708_);
lean_del_object(v___x_2706_);
lean_dec(v_fst_2704_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2752_ = 1;
struct lean_results_1 _res = {v___y_2726_, v_tag_2752_};
return _res;
}
}
else
{
uint8_t v_tag_2753_; 
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_del_object(v___x_2711_);
lean_dec(v_snd_2709_);
lean_dec(v_fst_2708_);
lean_del_object(v___x_2706_);
lean_dec(v_fst_2704_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_arg_2635_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2753_ = 1;
struct lean_results_1 _res = {v___y_2721_, v_tag_2753_};
return _res;
}
}
else
{
uint8_t v_tag_2754_; 
lean_dec_ref(v___x_2718_);
lean_dec_ref(v___x_2717_);
lean_dec_ref(v___x_2714_);
lean_dec_ref(v___f_2713_);
lean_del_object(v___x_2711_);
lean_dec(v_snd_2709_);
lean_dec(v_fst_2708_);
lean_del_object(v___x_2706_);
lean_dec(v_fst_2704_);
lean_del_object(v___x_2701_);
lean_dec_ref(v_arg_2635_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2754_ = 1;
struct lean_results_1 _res = {v___y_2719_, v_tag_2754_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2758_; uint8_t v_tag_2759_; 
lean_dec(v___y_2697_);
lean_dec_ref(v_arg_2635_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v___x_2758_ = lean_box(0);
v_tag_2759_ = 0;
struct lean_results_1 _res = {v___x_2758_, v_tag_2759_};
return _res;
}
}
else
{
uint8_t v_tag_2760_; 
lean_dec_ref(v_arg_2635_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2760_ = 1;
struct lean_results_1 _res = {v___y_2697_, v_tag_2760_};
return _res;
}
}
}
else
{
uint8_t v_tag_2761_; 
lean_dec_ref(v_arg_2635_);
lean_dec_ref(v_arg_2634_);
lean_dec_ref(v_binderType_2624_);
lean_dec(v_binderName_2623_);
v_tag_2761_ = 1;
struct lean_results_1 _res = {v___y_2636_, v_tag_2761_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2762_; uint8_t v_tag_2763_; 
lean_dec_ref(v_e_2609_);
v___x_2762_ = lean_box(0);
v_tag_2763_ = 0;
struct lean_results_1 _res = {v___x_2762_, v_tag_2763_};
return _res;
}
v___jp_2620_:
{
lean_object* v___x_2621_; uint8_t v_tag_2622_; 
v___x_2621_ = lean_box(0);
v_tag_2622_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f___boxed(lean_object* v_e_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_){
_start:
{
lean_object* v_res_2775_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f(v_e_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_);
v_res_2775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2775_, 0, _res.v0);
}
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec(v_a_2771_);
lean_dec_ref(v_a_2770_);
lean_dec(v_a_2769_);
lean_dec_ref(v_a_2768_);
lean_dec(v_a_2767_);
lean_dec_ref(v_a_2766_);
lean_dec(v_a_2765_);
return v_res_2775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg(lean_object* v_fvarId_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Lean_Expr_fvar___override(v_fvarId_2776_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2779_, v___y_2777_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg___boxed(lean_object* v_fvarId_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_){
_start:
{
lean_object* v_res_2785_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg(v_fvarId_2782_, v___y_2783_);
v_res_2785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2785_, 0, _res.v0);
}
lean_dec(v___y_2783_);
return v_res_2785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0(lean_object* v___y_2786_, lean_object* v_k_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v_b_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
lean_object* v___x_2798_; lean_object* v___y_2799_; uint8_t v___y_2800_; 
v___x_2798_ = l_Lean_Expr_fvarId_x21(v_b_2792_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg(v___x_2798_, v___y_2786_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
lean_object* v___x_2801_; 
lean_inc(v___y_2796_);
lean_inc_ref(v___y_2795_);
lean_inc(v___y_2794_);
lean_inc_ref(v___y_2793_);
lean_inc(v___y_2786_);
lean_inc_ref(v___y_2791_);
lean_inc(v___y_2790_);
lean_inc_ref(v___y_2789_);
lean_inc(v___y_2788_);
v___x_2801_ = lean_apply_11(v_k_2787_, v___y_2799_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_, v___y_2786_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2801_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2801_);
lean_dec_ref(v___x_2801_);
return _res;
}
else
{
uint8_t v_tag_2802_; 
lean_dec_ref(v_k_2787_);
v_tag_2802_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0___boxed(lean_object* v___y_2803_, lean_object* v_k_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v_b_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v_res_2815_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0(v___y_2803_, v_k_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v_b_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_);
v_res_2815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2815_, 0, _res.v0);
}
lean_dec(v___y_2813_);
lean_dec_ref(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec_ref(v___y_2810_);
lean_dec_ref(v_b_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec(v___y_2803_);
return v_res_2815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg(lean_object* v_k_2816_, lean_object* v_name_2817_, uint8_t v_bi_2818_, lean_object* v_type_2819_, uint8_t v_kind_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v___f_2831_; lean_object* v___y_2832_; uint8_t v___y_2833_; 
lean_inc_ref(v___y_2824_);
lean_inc(v___y_2823_);
lean_inc_ref(v___y_2822_);
lean_inc(v___y_2821_);
lean_inc(v___y_2825_);
v___f_2831_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_2831_, 0, v___y_2825_);
lean_closure_set(v___f_2831_, 1, v_k_2816_);
lean_closure_set(v___f_2831_, 2, v___y_2821_);
lean_closure_set(v___f_2831_, 3, v___y_2822_);
lean_closure_set(v___f_2831_, 4, v___y_2823_);
lean_closure_set(v___f_2831_, 5, v___y_2824_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2817_, v_bi_2818_, v_type_2819_, v___f_2831_, v_kind_2820_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
v___y_2832_ = _res.v0;
v___y_2833_ = _res.v1;
}
if (v___y_2833_ == 0)
{
struct lean_results_1 _res = {v___y_2832_, v___y_2833_};
return _res;
}
else
{
uint8_t v_tag_2834_; 
v_tag_2834_ = 1;
struct lean_results_1 _res = {v___y_2832_, v_tag_2834_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg___boxed(lean_object* v_k_2835_, lean_object* v_name_2836_, lean_object* v_bi_2837_, lean_object* v_type_2838_, lean_object* v_kind_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_){
_start:
{
uint8_t v_bi_boxed_2850_; uint8_t v_kind_boxed_2851_; lean_object* v_res_2852_; 
v_bi_boxed_2850_ = lean_unbox(v_bi_2837_);
v_kind_boxed_2851_ = lean_unbox(v_kind_2839_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg(v_k_2835_, v_name_2836_, v_bi_boxed_2850_, v_type_2838_, v_kind_boxed_2851_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
v_res_2852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2852_, 0, _res.v0);
}
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
lean_dec(v___y_2846_);
lean_dec_ref(v___y_2845_);
lean_dec(v___y_2844_);
lean_dec_ref(v___y_2843_);
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2840_);
return v_res_2852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg(lean_object* v_name_2853_, uint8_t v_bi_2854_, lean_object* v_type_2855_, lean_object* v_k_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_){
_start:
{
uint8_t v___x_2867_; 
v___x_2867_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg(v_k_2856_, v_name_2853_, v_bi_2854_, v_type_2855_, v___x_2867_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg___boxed(lean_object* v_name_2870_, lean_object* v_bi_2871_, lean_object* v_type_2872_, lean_object* v_k_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_){
_start:
{
uint8_t v_bi_boxed_2884_; lean_object* v_res_2885_; 
v_bi_boxed_2884_ = lean_unbox(v_bi_2871_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg(v_name_2870_, v_bi_boxed_2884_, v_type_2872_, v_k_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_);
v_res_2885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2885_, 0, _res.v0);
}
lean_dec(v___y_2882_);
lean_dec_ref(v___y_2881_);
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0___boxed(lean_object* v_xs_2886_, lean_object* v_body_2887_, lean_object* v_x_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_){
_start:
{
lean_object* v_res_2899_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0(v_xs_2886_, v_body_2887_, v_x_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_);
v_res_2899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2899_, 0, _res.v0);
}
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec(v___y_2891_);
lean_dec_ref(v___y_2890_);
lean_dec(v___y_2889_);
return v_res_2899_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go(lean_object* v_xs_2900_, lean_object* v_e_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_){
_start:
{
if (lean_ptr_tag(v_e_2901_) == 7)
{
lean_object* v_binderName_2912_; lean_object* v_binderType_2913_; lean_object* v_body_2914_; uint8_t v_binderInfo_2915_; uint8_t v___x_2916_; 
v_binderName_2912_ = lean_ctor_get(v_e_2901_, 0);
v_binderType_2913_ = lean_ctor_get(v_e_2901_, 1);
v_body_2914_ = lean_ctor_get(v_e_2901_, 2);
v_binderInfo_2915_ = lean_ctor_get_uint8(v_e_2901_, sizeof(void*)*3 + 8);
v___x_2916_ = l_Lean_Expr_isForall(v_body_2914_);
if (v___x_2916_ == 0)
{
lean_object* v___x_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v___x_2917_ = lean_array_get_size(v_xs_2900_);
v___x_2918_ = lean_unsigned_to_nat(0u);
v___x_2919_ = lean_nat_dec_eq(v___x_2917_, v___x_2918_);
if (v___x_2919_ == 0)
{
uint8_t v___x_2920_; lean_object* v___y_2921_; uint8_t v___y_2922_; 
v___x_2920_ = 1;
lean_inc_ref(v_xs_2900_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_e_2901_, v___x_2918_, v___x_2917_, v_xs_2900_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2921_ = _res.v0;
v___y_2922_ = _res.v1;
}
if (v___y_2922_ == 0)
{
lean_object* v___y_2923_; uint8_t v___y_2924_; 
lean_inc(v___y_2921_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f(v___y_2921_, v_a_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
if (v___y_2924_ == 0)
{
if (lean_obj_tag(v___y_2923_) == 1)
{
lean_object* v_val_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2959_; 
v_val_2925_ = lean_ctor_get(v___y_2923_, 0);
v_isSharedCheck_2959_ = !lean_is_exclusive(v___y_2923_);
if (v_isSharedCheck_2959_ == 0)
{
v___x_2927_ = v___y_2923_;
v_isShared_2928_ = v_isSharedCheck_2959_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_val_2925_);
lean_dec(v___y_2923_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2959_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v_fst_2929_; lean_object* v_snd_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2958_; 
v_fst_2929_ = lean_ctor_get(v_val_2925_, 0);
v_snd_2930_ = lean_ctor_get(v_val_2925_, 1);
v_isSharedCheck_2958_ = !lean_is_exclusive(v_val_2925_);
if (v_isSharedCheck_2958_ == 0)
{
v___x_2932_ = v_val_2925_;
v_isShared_2933_ = v_isSharedCheck_2958_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_snd_2930_);
lean_inc(v_fst_2929_);
lean_dec(v_val_2925_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2958_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v___y_2934_; uint8_t v___y_2935_; 
lean_inc_ref(v_xs_2900_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor(v_xs_2900_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2934_ = _res.v0;
v___y_2935_ = _res.v1;
}
if (v___y_2935_ == 0)
{
uint8_t v___x_2936_; lean_object* v___y_2937_; uint8_t v___y_2938_; 
v___x_2936_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2900_, v___y_2921_, v___x_2919_, v___x_2920_, v___x_2919_, v___x_2920_, v___x_2936_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2937_ = _res.v0;
v___y_2938_ = _res.v1;
}
if (v___y_2938_ == 0)
{
lean_object* v___y_2939_; uint8_t v___y_2940_; 
lean_inc(v_fst_2929_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2900_, v_fst_2929_, v___x_2919_, v___x_2920_, v___x_2919_, v___x_2920_, v___x_2936_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2939_ = _res.v0;
v___y_2940_ = _res.v1;
}
if (v___y_2940_ == 0)
{
lean_object* v___y_2941_; uint8_t v___y_2942_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2900_, v_snd_2930_, v___x_2919_, v___x_2920_, v___x_2919_, v___x_2920_, v___x_2936_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2941_ = _res.v0;
v___y_2942_ = _res.v1;
}
if (v___y_2942_ == 0)
{
lean_object* v___x_2943_; lean_object* v___y_2944_; uint8_t v___y_2945_; 
v___x_2943_ = l_Lean_mkApp3(v___y_2934_, v___y_2937_, v___y_2939_, v___y_2941_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_2900_, v_fst_2929_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2944_ = _res.v0;
v___y_2945_ = _res.v1;
}
if (v___y_2945_ == 0)
{
lean_object* v___x_2947_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 1, v___x_2943_);
lean_ctor_set(v___x_2932_, 0, v___y_2944_);
v___x_2947_ = v___x_2932_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v___y_2944_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v___x_2943_);
v___x_2947_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
lean_object* v___x_2949_; 
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 0, v___x_2947_);
v___x_2949_ = v___x_2927_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___x_2947_);
v___x_2949_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
uint8_t v_tag_2950_; 
v_tag_2950_ = 0;
struct lean_results_1 _res = {v___x_2949_, v_tag_2950_};
return _res;
}
}
}
else
{
uint8_t v_tag_2953_; 
lean_dec_ref(v___x_2943_);
lean_del_object(v___x_2932_);
lean_del_object(v___x_2927_);
v_tag_2953_ = 1;
struct lean_results_1 _res = {v___y_2944_, v_tag_2953_};
return _res;
}
}
else
{
uint8_t v_tag_2954_; 
lean_dec(v___y_2939_);
lean_dec(v___y_2937_);
lean_dec(v___y_2934_);
lean_del_object(v___x_2932_);
lean_dec(v_fst_2929_);
lean_del_object(v___x_2927_);
lean_dec_ref(v_xs_2900_);
v_tag_2954_ = 1;
struct lean_results_1 _res = {v___y_2941_, v_tag_2954_};
return _res;
}
}
else
{
uint8_t v_tag_2955_; 
lean_dec(v___y_2937_);
lean_dec(v___y_2934_);
lean_del_object(v___x_2932_);
lean_dec(v_snd_2930_);
lean_dec(v_fst_2929_);
lean_del_object(v___x_2927_);
lean_dec_ref(v_xs_2900_);
v_tag_2955_ = 1;
struct lean_results_1 _res = {v___y_2939_, v_tag_2955_};
return _res;
}
}
else
{
uint8_t v_tag_2956_; 
lean_dec(v___y_2934_);
lean_del_object(v___x_2932_);
lean_dec(v_snd_2930_);
lean_dec(v_fst_2929_);
lean_del_object(v___x_2927_);
lean_dec_ref(v_xs_2900_);
v_tag_2956_ = 1;
struct lean_results_1 _res = {v___y_2937_, v_tag_2956_};
return _res;
}
}
else
{
uint8_t v_tag_2957_; 
lean_del_object(v___x_2932_);
lean_dec(v_snd_2930_);
lean_dec(v_fst_2929_);
lean_del_object(v___x_2927_);
lean_dec(v___y_2921_);
lean_dec_ref(v_xs_2900_);
v_tag_2957_ = 1;
struct lean_results_1 _res = {v___y_2934_, v_tag_2957_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2960_; uint8_t v_tag_2961_; 
lean_dec(v___y_2923_);
lean_dec(v___y_2921_);
lean_dec_ref(v_xs_2900_);
v___x_2960_ = lean_box(0);
v_tag_2961_ = 0;
struct lean_results_1 _res = {v___x_2960_, v_tag_2961_};
return _res;
}
}
else
{
lean_dec(v___y_2921_);
lean_dec_ref(v_xs_2900_);
struct lean_results_1 _res = {v___y_2923_, v___y_2924_};
return _res;
}
}
else
{
uint8_t v_tag_2962_; 
lean_dec_ref(v_xs_2900_);
v_tag_2962_ = 1;
struct lean_results_1 _res = {v___y_2921_, v_tag_2962_};
return _res;
}
}
else
{
lean_dec_ref(v_xs_2900_);
return l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOrCore_x3f(v_e_2901_, v_a_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
}
}
else
{
lean_object* v___f_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___y_2968_; uint8_t v___y_2969_; 
lean_inc_ref(v_body_2914_);
lean_inc_ref(v_binderType_2913_);
lean_inc(v_binderName_2912_);
lean_dec_ref_known(v_e_2901_, 3);
lean_inc_ref(v_xs_2900_);
v___f_2965_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0___boxed), 13, 2);
lean_closure_set(v___f_2965_, 0, v_xs_2900_);
lean_closure_set(v___f_2965_, 1, v_body_2914_);
v___x_2966_ = lean_unsigned_to_nat(0u);
v___x_2967_ = lean_array_get_size(v_xs_2900_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_binderType_2913_, v___x_2966_, v___x_2967_, v_xs_2900_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
v___y_2968_ = _res.v0;
v___y_2969_ = _res.v1;
}
if (v___y_2969_ == 0)
{
return l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg(v_binderName_2912_, v_binderInfo_2915_, v___y_2968_, v___f_2965_, v_a_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
}
else
{
uint8_t v_tag_2972_; 
lean_dec_ref(v___f_2965_);
lean_dec(v_binderName_2912_);
v_tag_2972_ = 1;
struct lean_results_1 _res = {v___y_2968_, v_tag_2972_};
return _res;
}
}
}
else
{
lean_object* v___x_2973_; uint8_t v_tag_2974_; 
lean_dec_ref(v_e_2901_);
lean_dec_ref(v_xs_2900_);
v___x_2973_ = lean_box(0);
v_tag_2974_ = 0;
struct lean_results_1 _res = {v___x_2973_, v_tag_2974_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___lam__0(lean_object* v_xs_2975_, lean_object* v_body_2976_, lean_object* v_x_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_){
_start:
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_array_push(v_xs_2975_, v_x_2977_);
return l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go(v___x_2988_, v_body_2976_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go___boxed(lean_object* v_xs_2991_, lean_object* v_e_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_){
_start:
{
lean_object* v_res_3003_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go(v_xs_2991_, v_e_2992_, v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_);
v_res_3003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3003_, 0, _res.v0);
}
lean_dec(v_a_3001_);
lean_dec_ref(v_a_3000_);
lean_dec(v_a_2999_);
lean_dec_ref(v_a_2998_);
lean_dec(v_a_2997_);
lean_dec_ref(v_a_2996_);
lean_dec(v_a_2995_);
lean_dec_ref(v_a_2994_);
lean_dec(v_a_2993_);
return v_res_3003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0(lean_object* v_fvarId_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___redArg(v_fvarId_3004_, v___y_3006_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0___boxed(lean_object* v_fvarId_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_){
_start:
{
lean_object* v_res_3022_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__0(v_fvarId_3014_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_);
v_res_3022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3022_, 0, _res.v0);
}
lean_dec(v___y_3020_);
lean_dec_ref(v___y_3019_);
lean_dec(v___y_3018_);
lean_dec_ref(v___y_3017_);
lean_dec(v___y_3016_);
lean_dec_ref(v___y_3015_);
return v_res_3022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2(lean_object* v_00_u03b1_3023_, lean_object* v_k_3024_, lean_object* v_name_3025_, uint8_t v_bi_3026_, lean_object* v_type_3027_, uint8_t v_kind_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___redArg(v_k_3024_, v_name_3025_, v_bi_3026_, v_type_3027_, v_kind_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3041_, lean_object* v_k_3042_, lean_object* v_name_3043_, lean_object* v_bi_3044_, lean_object* v_type_3045_, lean_object* v_kind_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_){
_start:
{
uint8_t v_bi_boxed_3057_; uint8_t v_kind_boxed_3058_; lean_object* v_res_3059_; 
v_bi_boxed_3057_ = lean_unbox(v_bi_3044_);
v_kind_boxed_3058_ = lean_unbox(v_kind_3046_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_NormSym_reduceCtorEq_spec__1_spec__2___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0_spec__2(v_00_u03b1_3041_, v_k_3042_, v_name_3043_, v_bi_boxed_3057_, v_type_3045_, v_kind_boxed_3058_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v_res_3059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3059_, 0, _res.v0);
}
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec_ref(v___y_3048_);
lean_dec(v___y_3047_);
return v_res_3059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0(lean_object* v_00_u03b1_3060_, lean_object* v_name_3061_, uint8_t v_bi_3062_, lean_object* v_type_3063_, lean_object* v_k_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_){
_start:
{
return l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___redArg(v_name_3061_, v_bi_3062_, v_type_3063_, v_k_3064_, v___y_3065_, v___y_3066_, v___y_3067_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0___boxed(lean_object* v_00_u03b1_3077_, lean_object* v_name_3078_, lean_object* v_bi_3079_, lean_object* v_type_3080_, lean_object* v_k_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
uint8_t v_bi_boxed_3092_; lean_object* v_res_3093_; 
v_bi_boxed_3092_ = lean_unbox(v_bi_3079_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go_spec__0(v_00_u03b1_3077_, v_name_3078_, v_bi_boxed_3092_, v_type_3080_, v_k_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3093_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec(v___y_3082_);
return v_res_3093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f(lean_object* v_e_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_){
_start:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v___x_3114_ = l_Lean_Expr_getForallBody(v_e_3096_);
v___x_3115_ = l_Lean_Expr_cleanupAnnotations(v___x_3114_);
lean_dec_ref(v___x_3114_);
v___x_3116_ = l_Lean_Expr_isApp(v___x_3115_);
if (v___x_3116_ == 0)
{
lean_dec_ref(v___x_3115_);
lean_dec_ref(v_e_3096_);
goto v___jp_3107_;
}
else
{
lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3115_);
v___x_3118_ = l_Lean_Expr_isApp(v___x_3117_);
if (v___x_3118_ == 0)
{
lean_dec_ref(v___x_3117_);
lean_dec_ref(v___x_3115_);
lean_dec_ref(v_e_3096_);
goto v___jp_3107_;
}
else
{
lean_object* v___x_3119_; lean_object* v___x_3120_; uint8_t v___x_3121_; 
v___x_3119_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3117_);
v___x_3120_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__12));
v___x_3121_ = l_Lean_Expr_isConstOf(v___x_3119_, v___x_3120_);
lean_dec_ref(v___x_3119_);
if (v___x_3121_ == 0)
{
lean_dec_ref(v___x_3117_);
lean_dec_ref(v___x_3115_);
lean_dec_ref(v_e_3096_);
goto v___jp_3107_;
}
else
{
lean_object* v_arg_3122_; uint8_t v___x_3123_; 
v_arg_3122_ = lean_ctor_get(v___x_3117_, 1);
lean_inc_ref(v_arg_3122_);
lean_dec_ref(v___x_3117_);
v___x_3123_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot(v_arg_3122_);
lean_dec_ref(v_arg_3122_);
if (v___x_3123_ == 0)
{
lean_object* v_arg_3124_; uint8_t v___x_3125_; 
v_arg_3124_ = lean_ctor_get(v___x_3115_, 1);
lean_inc_ref(v_arg_3124_);
lean_dec_ref(v___x_3115_);
v___x_3125_ = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_isForallOrNot(v_arg_3124_);
lean_dec_ref(v_arg_3124_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; uint8_t v_tag_3127_; 
lean_dec_ref(v_e_3096_);
v___x_3126_ = lean_box(0);
v_tag_3127_ = 0;
struct lean_results_1 _res = {v___x_3126_, v_tag_3127_};
return _res;
}
else
{
goto v___jp_3110_;
}
}
else
{
lean_dec_ref(v___x_3115_);
goto v___jp_3110_;
}
}
}
}
v___jp_3107_:
{
lean_object* v___x_3108_; uint8_t v_tag_3109_; 
v___x_3108_ = lean_box(0);
v_tag_3109_ = 0;
struct lean_results_1 _res = {v___x_3108_, v_tag_3109_};
return _res;
}
v___jp_3110_:
{
lean_object* v___x_3111_; 
v___x_3111_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___closed__0));
return l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f_go(v___x_3111_, v_e_3096_, v_a_3097_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f___boxed(lean_object* v_e_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_){
_start:
{
lean_object* v_res_3139_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f(v_e_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_, v_a_3134_, v_a_3135_, v_a_3136_, v_a_3137_);
v_res_3139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3139_, 0, _res.v0);
}
lean_dec(v_a_3137_);
lean_dec_ref(v_a_3136_);
lean_dec(v_a_3135_);
lean_dec_ref(v_a_3134_);
lean_dec(v_a_3133_);
lean_dec_ref(v_a_3132_);
lean_dec(v_a_3131_);
lean_dec_ref(v_a_3130_);
lean_dec(v_a_3129_);
return v_res_3139_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__2(void){
_start:
{
lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; 
v___x_3145_ = lean_box(0);
v___x_3146_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__1));
v___x_3147_ = l_Lean_mkConst(v___x_3146_, v___x_3145_);
return v___x_3147_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__7(void){
_start:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
v___x_3156_ = lean_box(0);
v___x_3157_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__6));
v___x_3158_ = l_Lean_mkConst(v___x_3157_, v___x_3156_);
return v___x_3158_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__10(void){
_start:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3164_ = lean_box(0);
v___x_3165_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__9));
v___x_3166_ = l_Lean_mkConst(v___x_3165_, v___x_3164_);
return v___x_3166_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__13(void){
_start:
{
lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3172_ = lean_box(0);
v___x_3173_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__12));
v___x_3174_ = l_Lean_mkConst(v___x_3173_, v___x_3172_);
return v___x_3174_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__18(void){
_start:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; 
v___x_3184_ = lean_box(0);
v___x_3185_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__17));
v___x_3186_ = l_Lean_mkConst(v___x_3185_, v___x_3184_);
return v___x_3186_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__19(void){
_start:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3187_ = lean_unsigned_to_nat(0u);
v___x_3188_ = l_Lean_Level_ofNat(v___x_3187_);
return v___x_3188_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__20(void){
_start:
{
lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3189_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__19, &l_Lean_Meta_Grind_NormSym_simpForall___closed__19_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__19);
v___x_3190_ = l_Lean_mkSort(v___x_3189_);
return v___x_3190_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__23(void){
_start:
{
lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3194_ = lean_box(0);
v___x_3195_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__22));
v___x_3196_ = l_Lean_mkConst(v___x_3195_, v___x_3194_);
return v___x_3196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpForall(lean_object* v_e_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_){
_start:
{
lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; 
if (lean_ptr_tag(v_e_3197_) == 7)
{
lean_object* v_binderName_3249_; lean_object* v_binderType_3250_; lean_object* v_body_3251_; uint8_t v_binderInfo_3252_; uint8_t v___x_3253_; 
v_binderName_3249_ = lean_ctor_get(v_e_3197_, 0);
v_binderType_3250_ = lean_ctor_get(v_e_3197_, 1);
v_body_3251_ = lean_ctor_get(v_e_3197_, 2);
v_binderInfo_3252_ = lean_ctor_get_uint8(v_e_3197_, sizeof(void*)*3 + 8);
v___x_3253_ = l_Lean_Expr_hasLooseBVars(v_body_3251_);
if (v___x_3253_ == 0)
{
uint8_t v___x_3254_; lean_object* v___y_3255_; uint8_t v___y_3256_; 
v___x_3254_ = 1;
lean_inc_ref(v_binderType_3250_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_3250_, v_a_3204_);
v___y_3255_ = _res.v0;
v___y_3256_ = _res.v1;
}
if (v___y_3256_ == 0)
{
lean_object* v___x_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3257_ = l_Lean_Expr_cleanupAnnotations(v___y_3255_);
lean_dec(v___y_3255_);
v___x_3258_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_3259_ = l_Lean_Expr_isConstOf(v___x_3257_, v___x_3258_);
if (v___x_3259_ == 0)
{
lean_object* v___x_3260_; uint8_t v___x_3261_; 
v___x_3260_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__10));
v___x_3261_ = l_Lean_Expr_isConstOf(v___x_3257_, v___x_3260_);
lean_dec_ref(v___x_3257_);
if (v___x_3261_ == 0)
{
lean_object* v___y_3262_; uint8_t v___y_3263_; 
lean_inc_ref(v_body_3251_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_3251_, v_a_3204_);
v___y_3262_ = _res.v0;
v___y_3263_ = _res.v1;
}
if (v___y_3263_ == 0)
{
lean_object* v___x_3264_; uint8_t v___x_3265_; 
v___x_3264_ = l_Lean_Expr_cleanupAnnotations(v___y_3262_);
lean_dec(v___y_3262_);
v___x_3265_ = l_Lean_Expr_isConstOf(v___x_3264_, v___x_3258_);
if (v___x_3265_ == 0)
{
uint8_t v___x_3266_; 
v___x_3266_ = l_Lean_Expr_isConstOf(v___x_3264_, v___x_3260_);
lean_dec_ref(v___x_3264_);
if (v___x_3266_ == 0)
{
lean_object* v___y_3267_; uint8_t v___y_3268_; 
lean_inc_ref(v_binderType_3250_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_3250_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3267_ = _res.v0;
v___y_3268_ = _res.v1;
}
if (v___y_3268_ == 0)
{
size_t v___x_3269_; size_t v___x_3270_; uint8_t v___x_3271_; 
v___x_3269_ = lean_ptr_addr(v_binderType_3250_);
v___x_3270_ = lean_ptr_addr(v_body_3251_);
v___x_3271_ = lean_usize_dec_eq(v___x_3269_, v___x_3270_);
if (v___x_3271_ == 0)
{
lean_dec(v___y_3267_);
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
uint8_t v___x_3272_; 
v___x_3272_ = lean_unbox(v___y_3267_);
lean_dec(v___y_3267_);
if (v___x_3272_ == 0)
{
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___y_3273_; uint8_t v___y_3274_; 
lean_inc_ref(v_binderType_3250_);
lean_dec_ref_known(v_e_3197_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_3201_);
v___y_3273_ = _res.v0;
v___y_3274_ = _res.v1;
}
if (v___y_3274_ == 0)
{
lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; uint8_t v_tag_3278_; 
v___x_3275_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__2, &l_Lean_Meta_Grind_NormSym_simpForall___closed__2_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__2);
v___x_3276_ = l_Lean_Expr_app___override(v___x_3275_, v_binderType_3250_);
v___x_3277_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3277_, 0, v___y_3273_);
lean_ctor_set(v___x_3277_, 1, v___x_3276_);
lean_ctor_set_uint8(v___x_3277_, sizeof(void*)*2, v___x_3254_);
lean_ctor_set_uint8(v___x_3277_, sizeof(void*)*2 + 1, v___x_3266_);
v_tag_3278_ = 0;
struct lean_results_1 _res = {v___x_3277_, v_tag_3278_};
return _res;
}
else
{
uint8_t v_tag_3279_; 
lean_dec_ref(v_binderType_3250_);
v_tag_3279_ = 1;
struct lean_results_1 _res = {v___y_3273_, v_tag_3279_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3280_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3280_ = 1;
struct lean_results_1 _res = {v___y_3267_, v_tag_3280_};
return _res;
}
}
else
{
lean_object* v___y_3281_; uint8_t v___y_3282_; 
lean_inc_ref(v_binderType_3250_);
lean_dec_ref_known(v_e_3197_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_3201_);
v___y_3281_ = _res.v0;
v___y_3282_ = _res.v1;
}
if (v___y_3282_ == 0)
{
lean_object* v___y_3283_; uint8_t v___y_3284_; 
lean_inc_ref(v_binderType_3250_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_3250_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3283_ = _res.v0;
v___y_3284_ = _res.v1;
}
if (v___y_3284_ == 0)
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; uint8_t v_tag_3291_; 
v___x_3285_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__4));
v___x_3286_ = lean_box(0);
v___x_3287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3287_, 0, v___y_3283_);
lean_ctor_set(v___x_3287_, 1, v___x_3286_);
v___x_3288_ = l_Lean_mkConst(v___x_3285_, v___x_3287_);
v___x_3289_ = l_Lean_Expr_app___override(v___x_3288_, v_binderType_3250_);
v___x_3290_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3290_, 0, v___y_3281_);
lean_ctor_set(v___x_3290_, 1, v___x_3289_);
lean_ctor_set_uint8(v___x_3290_, sizeof(void*)*2, v___x_3254_);
lean_ctor_set_uint8(v___x_3290_, sizeof(void*)*2 + 1, v___x_3265_);
v_tag_3291_ = 0;
struct lean_results_1 _res = {v___x_3290_, v_tag_3291_};
return _res;
}
else
{
uint8_t v_tag_3292_; 
lean_dec(v___y_3281_);
lean_dec_ref(v_binderType_3250_);
v_tag_3292_ = 1;
struct lean_results_1 _res = {v___y_3283_, v_tag_3292_};
return _res;
}
}
else
{
uint8_t v_tag_3293_; 
lean_dec_ref(v_binderType_3250_);
v_tag_3293_ = 1;
struct lean_results_1 _res = {v___y_3281_, v_tag_3293_};
return _res;
}
}
}
else
{
lean_object* v___y_3294_; uint8_t v___y_3295_; 
lean_dec_ref(v___x_3264_);
lean_inc_ref(v_binderType_3250_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_3250_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3294_ = _res.v0;
v___y_3295_ = _res.v1;
}
if (v___y_3295_ == 0)
{
uint8_t v___x_3296_; 
v___x_3296_ = lean_unbox(v___y_3294_);
lean_dec(v___y_3294_);
if (v___x_3296_ == 0)
{
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___y_3297_; uint8_t v___y_3298_; 
lean_inc_ref_n(v_binderType_3250_, 2);
lean_dec_ref_known(v_e_3197_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_binderType_3250_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3297_ = _res.v0;
v___y_3298_ = _res.v1;
}
if (v___y_3298_ == 0)
{
lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; uint8_t v_tag_3302_; 
v___x_3299_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__7, &l_Lean_Meta_Grind_NormSym_simpForall___closed__7_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__7);
v___x_3300_ = l_Lean_Expr_app___override(v___x_3299_, v_binderType_3250_);
v___x_3301_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3301_, 0, v___y_3297_);
lean_ctor_set(v___x_3301_, 1, v___x_3300_);
lean_ctor_set_uint8(v___x_3301_, sizeof(void*)*2, v___x_3261_);
lean_ctor_set_uint8(v___x_3301_, sizeof(void*)*2 + 1, v___x_3261_);
v_tag_3302_ = 0;
struct lean_results_1 _res = {v___x_3301_, v_tag_3302_};
return _res;
}
else
{
uint8_t v_tag_3303_; 
lean_dec_ref(v_binderType_3250_);
v_tag_3303_ = 1;
struct lean_results_1 _res = {v___y_3297_, v_tag_3303_};
return _res;
}
}
}
else
{
uint8_t v_tag_3304_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3304_ = 1;
struct lean_results_1 _res = {v___y_3294_, v_tag_3304_};
return _res;
}
}
}
else
{
uint8_t v_tag_3305_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3305_ = 1;
struct lean_results_1 _res = {v___y_3262_, v_tag_3305_};
return _res;
}
}
else
{
lean_object* v___y_3306_; uint8_t v___y_3307_; 
lean_inc_ref(v_body_3251_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_3251_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
if (v___y_3307_ == 0)
{
uint8_t v___x_3308_; 
v___x_3308_ = lean_unbox(v___y_3306_);
lean_dec(v___y_3306_);
if (v___x_3308_ == 0)
{
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; uint8_t v_tag_3312_; 
lean_inc_ref_n(v_body_3251_, 2);
lean_dec_ref_known(v_e_3197_, 3);
v___x_3309_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__10, &l_Lean_Meta_Grind_NormSym_simpForall___closed__10_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__10);
v___x_3310_ = l_Lean_Expr_app___override(v___x_3309_, v_body_3251_);
v___x_3311_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3311_, 0, v_body_3251_);
lean_ctor_set(v___x_3311_, 1, v___x_3310_);
lean_ctor_set_uint8(v___x_3311_, sizeof(void*)*2, v___x_3254_);
lean_ctor_set_uint8(v___x_3311_, sizeof(void*)*2 + 1, v___x_3259_);
v_tag_3312_ = 0;
struct lean_results_1 _res = {v___x_3311_, v_tag_3312_};
return _res;
}
}
else
{
uint8_t v_tag_3313_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3313_ = 1;
struct lean_results_1 _res = {v___y_3306_, v_tag_3313_};
return _res;
}
}
}
else
{
lean_object* v___y_3314_; uint8_t v___y_3315_; 
lean_dec_ref(v___x_3257_);
lean_inc_ref(v_body_3251_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_3251_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3314_ = _res.v0;
v___y_3315_ = _res.v1;
}
if (v___y_3315_ == 0)
{
uint8_t v___x_3316_; 
v___x_3316_ = lean_unbox(v___y_3314_);
lean_dec(v___y_3314_);
if (v___x_3316_ == 0)
{
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___y_3317_; uint8_t v___y_3318_; 
lean_inc_ref(v_body_3251_);
lean_dec_ref_known(v_e_3197_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_3201_);
v___y_3317_ = _res.v0;
v___y_3318_ = _res.v1;
}
if (v___y_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; uint8_t v_tag_3322_; 
v___x_3319_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__13, &l_Lean_Meta_Grind_NormSym_simpForall___closed__13_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__13);
v___x_3320_ = l_Lean_Expr_app___override(v___x_3319_, v_body_3251_);
v___x_3321_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3321_, 0, v___y_3317_);
lean_ctor_set(v___x_3321_, 1, v___x_3320_);
lean_ctor_set_uint8(v___x_3321_, sizeof(void*)*2, v___x_3254_);
lean_ctor_set_uint8(v___x_3321_, sizeof(void*)*2 + 1, v___x_3253_);
v_tag_3322_ = 0;
struct lean_results_1 _res = {v___x_3321_, v_tag_3322_};
return _res;
}
else
{
uint8_t v_tag_3323_; 
lean_dec_ref(v_body_3251_);
v_tag_3323_ = 1;
struct lean_results_1 _res = {v___y_3317_, v_tag_3323_};
return _res;
}
}
}
else
{
uint8_t v_tag_3324_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3324_ = 1;
struct lean_results_1 _res = {v___y_3314_, v_tag_3324_};
return _res;
}
}
}
else
{
uint8_t v_tag_3325_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3325_ = 1;
struct lean_results_1 _res = {v___y_3255_, v_tag_3325_};
return _res;
}
}
else
{
uint8_t v___x_3326_; lean_object* v___y_3327_; uint8_t v___y_3328_; 
v___x_3326_ = 0;
lean_inc_ref(v_binderType_3250_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_3250_, v_a_3204_);
v___y_3327_ = _res.v0;
v___y_3328_ = _res.v1;
}
if (v___y_3328_ == 0)
{
lean_object* v___x_3329_; lean_object* v___x_3330_; uint8_t v___x_3331_; 
v___x_3329_ = l_Lean_Expr_cleanupAnnotations(v___y_3327_);
lean_dec(v___y_3327_);
v___x_3330_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__8));
v___x_3331_ = l_Lean_Expr_isConstOf(v___x_3329_, v___x_3330_);
if (v___x_3331_ == 0)
{
lean_object* v___x_3332_; uint8_t v___x_3333_; 
v___x_3332_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__10));
v___x_3333_ = l_Lean_Expr_isConstOf(v___x_3329_, v___x_3332_);
lean_dec_ref(v___x_3329_);
if (v___x_3333_ == 0)
{
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___y_3336_; uint8_t v___y_3337_; 
v___x_3334_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpForall___closed__15));
v___x_3335_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(v___x_3334_, v___x_3335_, v_a_3202_);
v___y_3336_ = _res.v0;
v___y_3337_ = _res.v1;
}
if (v___y_3337_ == 0)
{
lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___y_3341_; uint8_t v___y_3342_; 
v___x_3338_ = lean_unsigned_to_nat(1u);
v___x_3339_ = lean_mk_empty_array_with_capacity(v___x_3338_);
v___x_3340_ = lean_array_push(v___x_3339_, v___y_3336_);
lean_inc_ref(v_body_3251_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v_body_3251_, v___x_3340_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3341_ = _res.v0;
v___y_3342_ = _res.v1;
}
if (v___y_3342_ == 0)
{
lean_object* v___y_3343_; uint8_t v___y_3344_; 
lean_inc(v___y_3341_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_3341_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3343_ = _res.v0;
v___y_3344_ = _res.v1;
}
if (v___y_3344_ == 0)
{
uint8_t v___x_3345_; 
v___x_3345_ = lean_unbox(v___y_3343_);
lean_dec(v___y_3343_);
if (v___x_3345_ == 0)
{
lean_dec(v___y_3341_);
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; uint8_t v_tag_3350_; 
lean_inc_ref(v_body_3251_);
lean_inc_ref(v_binderType_3250_);
lean_inc(v_binderName_3249_);
lean_dec_ref_known(v_e_3197_, 3);
v___x_3346_ = l_Lean_mkLambda(v_binderName_3249_, v_binderInfo_3252_, v_binderType_3250_, v_body_3251_);
v___x_3347_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__18, &l_Lean_Meta_Grind_NormSym_simpForall___closed__18_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__18);
v___x_3348_ = l_Lean_Expr_app___override(v___x_3347_, v___x_3346_);
v___x_3349_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3349_, 0, v___y_3341_);
lean_ctor_set(v___x_3349_, 1, v___x_3348_);
lean_ctor_set_uint8(v___x_3349_, sizeof(void*)*2, v___x_3253_);
lean_ctor_set_uint8(v___x_3349_, sizeof(void*)*2 + 1, v___x_3326_);
v_tag_3350_ = 0;
struct lean_results_1 _res = {v___x_3349_, v_tag_3350_};
return _res;
}
}
else
{
uint8_t v_tag_3351_; 
lean_dec(v___y_3341_);
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3343_, v_tag_3351_};
return _res;
}
}
else
{
uint8_t v_tag_3352_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3352_ = 1;
struct lean_results_1 _res = {v___y_3341_, v_tag_3352_};
return _res;
}
}
else
{
uint8_t v_tag_3353_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3353_ = 1;
struct lean_results_1 _res = {v___y_3336_, v_tag_3353_};
return _res;
}
}
}
else
{
lean_object* v___x_3354_; lean_object* v___x_3355_; 
lean_dec_ref(v___x_3329_);
lean_inc_ref(v_body_3251_);
lean_inc_ref(v_binderType_3250_);
lean_inc(v_binderName_3249_);
v___x_3354_ = l_Lean_mkLambda(v_binderName_3249_, v_binderInfo_3252_, v_binderType_3250_, v_body_3251_);
lean_inc_ref(v___x_3354_);
v___x_3355_ = lean_infer_type(v___x_3354_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
if (lean_ptr_tag(v___x_3355_) == 0)
{
lean_object* v_a_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___y_3359_; uint8_t v___y_3360_; 
v_a_3356_ = lean_ctor_get(v___x_3355_, 0);
lean_inc(v_a_3356_);
lean_dec_ref_known(v___x_3355_, 1);
v___x_3357_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__20, &l_Lean_Meta_Grind_NormSym_simpForall___closed__20_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__20);
lean_inc_ref(v_binderType_3250_);
lean_inc(v_binderName_3249_);
v___x_3358_ = l_Lean_mkForall(v_binderName_3249_, v_binderInfo_3252_, v_binderType_3250_, v___x_3357_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_3356_, v___x_3358_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v___y_3359_ = _res.v0;
v___y_3360_ = _res.v1;
}
if (v___y_3360_ == 0)
{
uint8_t v___x_3361_; 
v___x_3361_ = lean_unbox(v___y_3359_);
lean_dec(v___y_3359_);
if (v___x_3361_ == 0)
{
lean_dec_ref(v___x_3354_);
v___y_3209_ = v_a_3198_;
v___y_3210_ = v_a_3199_;
v___y_3211_ = v_a_3200_;
v___y_3212_ = v_a_3201_;
v___y_3213_ = v_a_3202_;
v___y_3214_ = v_a_3203_;
v___y_3215_ = v_a_3204_;
v___y_3216_ = v_a_3205_;
v___y_3217_ = v_a_3206_;
goto v___jp_3208_;
}
else
{
lean_object* v___y_3362_; uint8_t v___y_3363_; 
lean_dec_ref_known(v_e_3197_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_3201_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; uint8_t v_tag_3367_; 
v___x_3364_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpForall___closed__23, &l_Lean_Meta_Grind_NormSym_simpForall___closed__23_once, _init_l_Lean_Meta_Grind_NormSym_simpForall___closed__23);
v___x_3365_ = l_Lean_Expr_app___override(v___x_3364_, v___x_3354_);
v___x_3366_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3366_, 0, v___y_3362_);
lean_ctor_set(v___x_3366_, 1, v___x_3365_);
lean_ctor_set_uint8(v___x_3366_, sizeof(void*)*2, v___x_3253_);
lean_ctor_set_uint8(v___x_3366_, sizeof(void*)*2 + 1, v___x_3326_);
v_tag_3367_ = 0;
struct lean_results_1 _res = {v___x_3366_, v_tag_3367_};
return _res;
}
else
{
uint8_t v_tag_3368_; 
lean_dec_ref(v___x_3354_);
v_tag_3368_ = 1;
struct lean_results_1 _res = {v___y_3362_, v_tag_3368_};
return _res;
}
}
}
else
{
uint8_t v_tag_3369_; 
lean_dec_ref(v___x_3354_);
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3369_ = 1;
struct lean_results_1 _res = {v___y_3359_, v_tag_3369_};
return _res;
}
}
else
{
lean_object* v_a_3370_; uint8_t v_tag_3371_; 
lean_dec_ref(v___x_3354_);
lean_dec_ref_known(v_e_3197_, 3);
v_a_3370_ = lean_ctor_get(v___x_3355_, 0);
lean_inc(v_a_3370_);
lean_dec_ref_known(v___x_3355_, 1);
v_tag_3371_ = 1;
struct lean_results_1 _res = {v_a_3370_, v_tag_3371_};
return _res;
}
}
}
else
{
uint8_t v_tag_3372_; 
lean_dec_ref_known(v_e_3197_, 3);
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3327_, v_tag_3372_};
return _res;
}
}
}
else
{
lean_object* v___x_3373_; uint8_t v_tag_3374_; 
lean_dec_ref(v_e_3197_);
v___x_3373_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3374_ = 0;
struct lean_results_1 _res = {v___x_3373_, v_tag_3374_};
return _res;
}
v___jp_3208_:
{
lean_object* v___y_3218_; uint8_t v___y_3219_; 
lean_inc_ref(v_e_3197_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_forallOr_x3f(v_e_3197_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
if (lean_obj_tag(v___y_3218_) == 1)
{
lean_object* v_val_3220_; lean_object* v_fst_3221_; lean_object* v_snd_3222_; uint8_t v___x_3223_; lean_object* v___x_3224_; uint8_t v_tag_3225_; 
lean_dec_ref(v_e_3197_);
v_val_3220_ = lean_ctor_get(v___y_3218_, 0);
lean_inc(v_val_3220_);
lean_dec_ref_known(v___y_3218_, 1);
v_fst_3221_ = lean_ctor_get(v_val_3220_, 0);
lean_inc(v_fst_3221_);
v_snd_3222_ = lean_ctor_get(v_val_3220_, 1);
lean_inc(v_snd_3222_);
lean_dec(v_val_3220_);
v___x_3223_ = 0;
v___x_3224_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3224_, 0, v_fst_3221_);
lean_ctor_set(v___x_3224_, 1, v_snd_3222_);
lean_ctor_set_uint8(v___x_3224_, sizeof(void*)*2, v___x_3223_);
lean_ctor_set_uint8(v___x_3224_, sizeof(void*)*2 + 1, v___x_3223_);
v_tag_3225_ = 0;
struct lean_results_1 _res = {v___x_3224_, v_tag_3225_};
return _res;
}
else
{
lean_object* v___y_3226_; uint8_t v___y_3227_; 
lean_dec(v___y_3218_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_forallImpAnd_x3f(v_e_3197_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v___y_3226_ = _res.v0;
v___y_3227_ = _res.v1;
}
if (v___y_3227_ == 0)
{
if (lean_obj_tag(v___y_3226_) == 1)
{
lean_object* v_val_3228_; lean_object* v_snd_3229_; lean_object* v_fst_3230_; lean_object* v_fst_3231_; lean_object* v_snd_3232_; lean_object* v___y_3233_; uint8_t v___y_3234_; 
v_val_3228_ = lean_ctor_get(v___y_3226_, 0);
lean_inc(v_val_3228_);
lean_dec_ref_known(v___y_3226_, 1);
v_snd_3229_ = lean_ctor_get(v_val_3228_, 1);
lean_inc(v_snd_3229_);
v_fst_3230_ = lean_ctor_get(v_val_3228_, 0);
lean_inc(v_fst_3230_);
lean_dec(v_val_3228_);
v_fst_3231_ = lean_ctor_get(v_snd_3229_, 0);
lean_inc(v_fst_3231_);
v_snd_3232_ = lean_ctor_get(v_snd_3229_, 1);
lean_inc(v_snd_3232_);
lean_dec(v_snd_3229_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_fst_3230_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
if (v___y_3234_ == 0)
{
lean_object* v___y_3235_; uint8_t v___y_3236_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_fst_3231_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v___y_3235_ = _res.v0;
v___y_3236_ = _res.v1;
}
if (v___y_3236_ == 0)
{
lean_object* v___y_3237_; uint8_t v___y_3238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_3233_, v___y_3235_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v___y_3237_ = _res.v0;
v___y_3238_ = _res.v1;
}
if (v___y_3238_ == 0)
{
uint8_t v___x_3239_; lean_object* v___x_3240_; uint8_t v_tag_3241_; 
v___x_3239_ = 0;
v___x_3240_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3240_, 0, v___y_3237_);
lean_ctor_set(v___x_3240_, 1, v_snd_3232_);
lean_ctor_set_uint8(v___x_3240_, sizeof(void*)*2, v___x_3239_);
lean_ctor_set_uint8(v___x_3240_, sizeof(void*)*2 + 1, v___x_3239_);
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
else
{
uint8_t v_tag_3242_; 
lean_dec(v_snd_3232_);
v_tag_3242_ = 1;
struct lean_results_1 _res = {v___y_3237_, v_tag_3242_};
return _res;
}
}
else
{
uint8_t v_tag_3243_; 
lean_dec(v___y_3233_);
lean_dec(v_snd_3232_);
v_tag_3243_ = 1;
struct lean_results_1 _res = {v___y_3235_, v_tag_3243_};
return _res;
}
}
else
{
uint8_t v_tag_3244_; 
lean_dec(v_snd_3232_);
lean_dec(v_fst_3231_);
v_tag_3244_ = 1;
struct lean_results_1 _res = {v___y_3233_, v_tag_3244_};
return _res;
}
}
else
{
lean_object* v___x_3245_; uint8_t v_tag_3246_; 
lean_dec(v___y_3226_);
v___x_3245_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3246_ = 0;
struct lean_results_1 _res = {v___x_3245_, v_tag_3246_};
return _res;
}
}
else
{
uint8_t v_tag_3247_; 
v_tag_3247_ = 1;
struct lean_results_1 _res = {v___y_3226_, v_tag_3247_};
return _res;
}
}
}
else
{
uint8_t v_tag_3248_; 
lean_dec_ref(v_e_3197_);
v_tag_3248_ = 1;
struct lean_results_1 _res = {v___y_3218_, v_tag_3248_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpForall___boxed(lean_object* v_e_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_){
_start:
{
lean_object* v_res_3386_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpForall(v_e_3375_, v_a_3376_, v_a_3377_, v_a_3378_, v_a_3379_, v_a_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_);
v_res_3386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3386_, 0, _res.v0);
}
lean_dec(v_a_3384_);
lean_dec_ref(v_a_3383_);
lean_dec(v_a_3382_);
lean_dec_ref(v_a_3381_);
lean_dec(v_a_3380_);
lean_dec_ref(v_a_3379_);
lean_dec(v_a_3378_);
lean_dec_ref(v_a_3377_);
lean_dec(v_a_3376_);
return v_res_3386_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6(void){
_start:
{
lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v___x_3400_ = lean_box(0);
v___x_3401_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__5));
v___x_3402_ = l_Lean_mkConst(v___x_3401_, v___x_3400_);
return v___x_3402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpExists___redArg(lean_object* v_e_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_){
_start:
{
lean_object* v___x_3432_; uint8_t v___x_3433_; 
v___x_3432_ = l_Lean_Expr_cleanupAnnotations(v_e_3418_);
v___x_3433_ = l_Lean_Expr_isApp(v___x_3432_);
if (v___x_3433_ == 0)
{
lean_dec_ref(v___x_3432_);
goto v___jp_3429_;
}
else
{
lean_object* v___x_3434_; uint8_t v___x_3435_; 
v___x_3434_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3432_);
v___x_3435_ = l_Lean_Expr_isApp(v___x_3434_);
if (v___x_3435_ == 0)
{
lean_dec_ref(v___x_3434_);
lean_dec_ref(v___x_3432_);
goto v___jp_3429_;
}
else
{
lean_object* v___x_3436_; lean_object* v___x_3437_; uint8_t v___x_3438_; 
v___x_3436_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3434_);
v___x_3437_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_etaReduce___closed__1));
v___x_3438_ = l_Lean_Expr_isConstOf(v___x_3436_, v___x_3437_);
if (v___x_3438_ == 0)
{
lean_dec_ref(v___x_3436_);
lean_dec_ref(v___x_3434_);
lean_dec_ref(v___x_3432_);
goto v___jp_3429_;
}
else
{
lean_object* v_arg_3439_; 
v_arg_3439_ = lean_ctor_get(v___x_3432_, 1);
lean_inc_ref(v_arg_3439_);
lean_dec_ref(v___x_3432_);
if (lean_ptr_tag(v_arg_3439_) == 6)
{
lean_object* v_binderName_3440_; lean_object* v_body_3441_; lean_object* v_arg_3442_; lean_object* v_u_3443_; lean_object* v___y_3445_; lean_object* v___y_3446_; lean_object* v___y_3447_; lean_object* v___y_3448_; lean_object* v___y_3449_; lean_object* v___y_3450_; uint8_t v___x_3481_; 
v_binderName_3440_ = lean_ctor_get(v_arg_3439_, 0);
lean_inc(v_binderName_3440_);
v_body_3441_ = lean_ctor_get(v_arg_3439_, 2);
lean_inc_ref(v_body_3441_);
lean_dec_ref_known(v_arg_3439_, 3);
v_arg_3442_ = lean_ctor_get(v___x_3434_, 1);
lean_inc_ref(v_arg_3442_);
lean_dec_ref(v___x_3434_);
v_u_3443_ = l_Lean_Expr_constLevels_x21(v___x_3436_);
v___x_3481_ = l_Lean_Expr_isApp(v_body_3441_);
if (v___x_3481_ == 0)
{
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v___y_3445_ = v_a_3419_;
v___y_3446_ = v_a_3420_;
v___y_3447_ = v_a_3421_;
v___y_3448_ = v_a_3422_;
v___y_3449_ = v_a_3423_;
v___y_3450_ = v_a_3424_;
goto v___jp_3444_;
}
else
{
lean_object* v___x_3482_; lean_object* v___x_3483_; uint8_t v___x_3484_; 
v___x_3482_ = l_Lean_Expr_getAppNumArgs(v_body_3441_);
v___x_3483_ = lean_unsigned_to_nat(2u);
v___x_3484_ = lean_nat_dec_eq(v___x_3482_, v___x_3483_);
lean_dec(v___x_3482_);
if (v___x_3484_ == 0)
{
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v___y_3445_ = v_a_3419_;
v___y_3446_ = v_a_3420_;
v___y_3447_ = v_a_3421_;
v___y_3448_ = v_a_3422_;
v___y_3449_ = v_a_3423_;
v___y_3450_ = v_a_3424_;
goto v___jp_3444_;
}
else
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
v___x_3485_ = l_Lean_Expr_appFn_x21(v_body_3441_);
v___x_3486_ = l_Lean_Expr_appFn_x21(v___x_3485_);
if (lean_ptr_tag(v___x_3486_) == 4)
{
lean_object* v_declName_3487_; lean_object* v___x_3488_; uint8_t v___x_3489_; 
v_declName_3487_ = lean_ctor_get(v___x_3486_, 0);
lean_inc(v_declName_3487_);
lean_dec_ref_known(v___x_3486_, 2);
v___x_3488_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__12));
v___x_3489_ = lean_name_eq(v_declName_3487_, v___x_3488_);
if (v___x_3489_ == 0)
{
lean_object* v___x_3490_; uint8_t v___x_3491_; 
v___x_3490_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_pushNot___closed__14));
v___x_3491_ = lean_name_eq(v_declName_3487_, v___x_3490_);
lean_dec(v_declName_3487_);
if (v___x_3491_ == 0)
{
lean_dec_ref(v___x_3485_);
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v___y_3445_ = v_a_3419_;
v___y_3446_ = v_a_3420_;
v___y_3447_ = v_a_3421_;
v___y_3448_ = v_a_3422_;
v___y_3449_ = v_a_3423_;
v___y_3450_ = v_a_3424_;
goto v___jp_3444_;
}
else
{
lean_object* v_b_3492_; lean_object* v_b_3493_; uint8_t v___x_3494_; 
v_b_3492_ = l_Lean_Expr_appArg_x21(v___x_3485_);
lean_dec_ref(v___x_3485_);
v_b_3493_ = l_Lean_Expr_appArg_x21(v_body_3441_);
v___x_3494_ = l_Lean_Expr_hasLooseBVars(v_b_3492_);
if (v___x_3494_ == 0)
{
uint8_t v___x_3495_; lean_object* v___y_3496_; uint8_t v___y_3497_; 
lean_dec_ref(v_body_3441_);
v___x_3495_ = 0;
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_binderName_3440_, v___x_3495_, v_arg_3442_, v_b_3493_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3496_ = _res.v0;
v___y_3497_ = _res.v1;
}
if (v___y_3497_ == 0)
{
lean_object* v___y_3498_; uint8_t v___y_3499_; 
lean_inc(v___y_3496_);
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v___x_3436_, v_arg_3442_, v___y_3496_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3498_ = _res.v0;
v___y_3499_ = _res.v1;
}
if (v___y_3499_ == 0)
{
lean_object* v___y_3500_; uint8_t v___y_3501_; 
lean_inc_ref(v_b_3492_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_b_3492_, v___y_3498_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; uint8_t v_tag_3506_; 
v___x_3502_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__8));
v___x_3503_ = l_Lean_mkConst(v___x_3502_, v_u_3443_);
v___x_3504_ = l_Lean_mkApp3(v___x_3503_, v_arg_3442_, v___y_3496_, v_b_3492_);
v___x_3505_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3505_, 0, v___y_3500_);
lean_ctor_set(v___x_3505_, 1, v___x_3504_);
lean_ctor_set_uint8(v___x_3505_, sizeof(void*)*2, v___x_3489_);
lean_ctor_set_uint8(v___x_3505_, sizeof(void*)*2 + 1, v___x_3489_);
v_tag_3506_ = 0;
struct lean_results_1 _res = {v___x_3505_, v_tag_3506_};
return _res;
}
else
{
uint8_t v_tag_3507_; 
lean_dec(v___y_3496_);
lean_dec_ref(v_b_3492_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3507_ = 1;
struct lean_results_1 _res = {v___y_3500_, v_tag_3507_};
return _res;
}
}
else
{
uint8_t v_tag_3508_; 
lean_dec(v___y_3496_);
lean_dec_ref(v_b_3492_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3508_ = 1;
struct lean_results_1 _res = {v___y_3498_, v_tag_3508_};
return _res;
}
}
else
{
uint8_t v_tag_3509_; 
lean_dec_ref(v_b_3492_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v___x_3436_);
v_tag_3509_ = 1;
struct lean_results_1 _res = {v___y_3496_, v_tag_3509_};
return _res;
}
}
else
{
uint8_t v___x_3510_; 
v___x_3510_ = l_Lean_Expr_hasLooseBVars(v_b_3493_);
if (v___x_3510_ == 0)
{
uint8_t v___x_3511_; lean_object* v___y_3512_; uint8_t v___y_3513_; 
lean_dec_ref(v_body_3441_);
v___x_3511_ = 0;
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_binderName_3440_, v___x_3511_, v_arg_3442_, v_b_3492_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3512_ = _res.v0;
v___y_3513_ = _res.v1;
}
if (v___y_3513_ == 0)
{
lean_object* v___y_3514_; uint8_t v___y_3515_; 
lean_inc(v___y_3512_);
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v___x_3436_, v_arg_3442_, v___y_3512_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3514_ = _res.v0;
v___y_3515_ = _res.v1;
}
if (v___y_3515_ == 0)
{
lean_object* v___y_3516_; uint8_t v___y_3517_; 
lean_inc_ref(v_b_3493_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_3514_, v_b_3493_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3516_ = _res.v0;
v___y_3517_ = _res.v1;
}
if (v___y_3517_ == 0)
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; uint8_t v_tag_3522_; 
v___x_3518_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__10));
v___x_3519_ = l_Lean_mkConst(v___x_3518_, v_u_3443_);
v___x_3520_ = l_Lean_mkApp3(v___x_3519_, v_arg_3442_, v___y_3512_, v_b_3493_);
v___x_3521_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3521_, 0, v___y_3516_);
lean_ctor_set(v___x_3521_, 1, v___x_3520_);
lean_ctor_set_uint8(v___x_3521_, sizeof(void*)*2, v___x_3489_);
lean_ctor_set_uint8(v___x_3521_, sizeof(void*)*2 + 1, v___x_3489_);
v_tag_3522_ = 0;
struct lean_results_1 _res = {v___x_3521_, v_tag_3522_};
return _res;
}
else
{
uint8_t v_tag_3523_; 
lean_dec(v___y_3512_);
lean_dec_ref(v_b_3493_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3523_ = 1;
struct lean_results_1 _res = {v___y_3516_, v_tag_3523_};
return _res;
}
}
else
{
uint8_t v_tag_3524_; 
lean_dec(v___y_3512_);
lean_dec_ref(v_b_3493_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3524_ = 1;
struct lean_results_1 _res = {v___y_3514_, v_tag_3524_};
return _res;
}
}
else
{
uint8_t v_tag_3525_; 
lean_dec_ref(v_b_3493_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v___x_3436_);
v_tag_3525_ = 1;
struct lean_results_1 _res = {v___y_3512_, v_tag_3525_};
return _res;
}
}
else
{
lean_dec_ref(v_b_3493_);
lean_dec_ref(v_b_3492_);
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v___y_3445_ = v_a_3419_;
v___y_3446_ = v_a_3420_;
v___y_3447_ = v_a_3421_;
v___y_3448_ = v_a_3422_;
v___y_3449_ = v_a_3423_;
v___y_3450_ = v_a_3424_;
goto v___jp_3444_;
}
}
}
}
else
{
lean_object* v_pRaw_3526_; lean_object* v_qRaw_3527_; uint8_t v___x_3528_; lean_object* v___y_3529_; uint8_t v___y_3530_; 
lean_dec(v_declName_3487_);
v_pRaw_3526_ = l_Lean_Expr_appArg_x21(v___x_3485_);
lean_dec_ref(v___x_3485_);
v_qRaw_3527_ = l_Lean_Expr_appArg_x21(v_body_3441_);
lean_dec_ref(v_body_3441_);
v___x_3528_ = 0;
lean_inc_ref(v_arg_3442_);
lean_inc(v_binderName_3440_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_binderName_3440_, v___x_3528_, v_arg_3442_, v_pRaw_3526_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3529_ = _res.v0;
v___y_3530_ = _res.v1;
}
if (v___y_3530_ == 0)
{
lean_object* v___y_3531_; uint8_t v___y_3532_; 
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Grind_NormSym_pushNot_spec__0___redArg(v_binderName_3440_, v___x_3528_, v_arg_3442_, v_qRaw_3527_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3531_ = _res.v0;
v___y_3532_ = _res.v1;
}
if (v___y_3532_ == 0)
{
lean_object* v___y_3533_; uint8_t v___y_3534_; 
lean_inc(v___y_3529_);
lean_inc_ref(v_arg_3442_);
lean_inc_ref(v___x_3436_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v___x_3436_, v_arg_3442_, v___y_3529_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3533_ = _res.v0;
v___y_3534_ = _res.v1;
}
if (v___y_3534_ == 0)
{
lean_object* v___y_3535_; uint8_t v___y_3536_; 
lean_inc(v___y_3531_);
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Grind_NormSym_simpEq_spec__0_spec__0___redArg(v___x_3436_, v_arg_3442_, v___y_3531_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3535_ = _res.v0;
v___y_3536_ = _res.v1;
}
if (v___y_3536_ == 0)
{
lean_object* v___y_3537_; uint8_t v___y_3538_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_3533_, v___y_3535_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
if (v___y_3538_ == 0)
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; uint8_t v___x_3542_; lean_object* v___x_3543_; uint8_t v_tag_3544_; 
v___x_3539_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__12));
v___x_3540_ = l_Lean_mkConst(v___x_3539_, v_u_3443_);
v___x_3541_ = l_Lean_mkApp3(v___x_3540_, v_arg_3442_, v___y_3529_, v___y_3531_);
v___x_3542_ = 0;
v___x_3543_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3543_, 0, v___y_3537_);
lean_ctor_set(v___x_3543_, 1, v___x_3541_);
lean_ctor_set_uint8(v___x_3543_, sizeof(void*)*2, v___x_3542_);
lean_ctor_set_uint8(v___x_3543_, sizeof(void*)*2 + 1, v___x_3542_);
v_tag_3544_ = 0;
struct lean_results_1 _res = {v___x_3543_, v_tag_3544_};
return _res;
}
else
{
uint8_t v_tag_3545_; 
lean_dec(v___y_3531_);
lean_dec(v___y_3529_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3545_ = 1;
struct lean_results_1 _res = {v___y_3537_, v_tag_3545_};
return _res;
}
}
else
{
uint8_t v_tag_3546_; 
lean_dec(v___y_3533_);
lean_dec(v___y_3531_);
lean_dec(v___y_3529_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
v_tag_3546_ = 1;
struct lean_results_1 _res = {v___y_3535_, v_tag_3546_};
return _res;
}
}
else
{
uint8_t v_tag_3547_; 
lean_dec(v___y_3531_);
lean_dec(v___y_3529_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v___x_3436_);
v_tag_3547_ = 1;
struct lean_results_1 _res = {v___y_3533_, v_tag_3547_};
return _res;
}
}
else
{
uint8_t v_tag_3548_; 
lean_dec(v___y_3529_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v___x_3436_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3531_, v_tag_3548_};
return _res;
}
}
else
{
uint8_t v_tag_3549_; 
lean_dec_ref(v_qRaw_3527_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v_tag_3549_ = 1;
struct lean_results_1 _res = {v___y_3529_, v_tag_3549_};
return _res;
}
}
}
else
{
lean_object* v___x_3550_; uint8_t v_tag_3551_; 
lean_dec_ref(v___x_3486_);
lean_dec_ref(v___x_3485_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
lean_dec(v_binderName_3440_);
lean_dec_ref(v___x_3436_);
v___x_3550_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3551_ = 0;
struct lean_results_1 _res = {v___x_3550_, v_tag_3551_};
return _res;
}
}
}
v___jp_3444_:
{
uint8_t v___x_3451_; 
v___x_3451_ = l_Lean_Expr_hasLooseBVars(v_body_3441_);
if (v___x_3451_ == 0)
{
lean_object* v___y_3452_; uint8_t v___y_3453_; 
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_arg_3442_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
if (v___y_3453_ == 0)
{
uint8_t v___x_3454_; 
v___x_3454_ = lean_unbox(v___y_3452_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; lean_object* v___y_3456_; uint8_t v___y_3457_; 
v___x_3455_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__1));
lean_inc(v_u_3443_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Grind_NormSym_simpDIte_spec__0___redArg(v___x_3455_, v_u_3443_, v___y_3446_);
v___y_3456_ = _res.v0;
v___y_3457_ = _res.v1;
}
if (v___y_3457_ == 0)
{
lean_object* v___y_3458_; uint8_t v___y_3459_; 
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Tactic_Grind_NormSymProcs_0__Lean_Meta_Grind_NormSym_etaReduce_go_spec__0___redArg(v___y_3456_, v_arg_3442_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
v___y_3458_ = _res.v0;
v___y_3459_ = _res.v1;
}
if (v___y_3459_ == 0)
{
lean_object* v___y_3460_; uint8_t v___y_3461_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_3458_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
v___y_3460_ = _res.v0;
v___y_3461_ = _res.v1;
}
if (v___y_3461_ == 0)
{
if (lean_obj_tag(v___y_3460_) == 1)
{
lean_object* v_val_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; uint8_t v___x_3467_; uint8_t v___x_3468_; uint8_t v_tag_3469_; 
v_val_3462_ = lean_ctor_get(v___y_3460_, 0);
lean_inc(v_val_3462_);
lean_dec_ref_known(v___y_3460_, 1);
v___x_3463_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__3));
v___x_3464_ = l_Lean_mkConst(v___x_3463_, v_u_3443_);
lean_inc_ref(v_body_3441_);
v___x_3465_ = l_Lean_mkApp3(v___x_3464_, v_arg_3442_, v_val_3462_, v_body_3441_);
v___x_3466_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3466_, 0, v_body_3441_);
lean_ctor_set(v___x_3466_, 1, v___x_3465_);
v___x_3467_ = lean_unbox(v___y_3452_);
lean_ctor_set_uint8(v___x_3466_, sizeof(void*)*2, v___x_3467_);
v___x_3468_ = lean_unbox(v___y_3452_);
lean_dec(v___y_3452_);
lean_ctor_set_uint8(v___x_3466_, sizeof(void*)*2 + 1, v___x_3468_);
v_tag_3469_ = 0;
struct lean_results_1 _res = {v___x_3466_, v_tag_3469_};
return _res;
}
else
{
lean_dec(v___y_3460_);
lean_dec(v___y_3452_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
goto v___jp_3426_;
}
}
else
{
uint8_t v_tag_3470_; 
lean_dec(v___y_3452_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
v_tag_3470_ = 1;
struct lean_results_1 _res = {v___y_3460_, v_tag_3470_};
return _res;
}
}
else
{
uint8_t v_tag_3471_; 
lean_dec(v___y_3452_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
v_tag_3471_ = 1;
struct lean_results_1 _res = {v___y_3458_, v_tag_3471_};
return _res;
}
}
else
{
uint8_t v_tag_3472_; 
lean_dec(v___y_3452_);
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
v_tag_3472_ = 1;
struct lean_results_1 _res = {v___y_3456_, v_tag_3472_};
return _res;
}
}
else
{
lean_object* v___y_3473_; uint8_t v___y_3474_; 
lean_dec(v___y_3452_);
lean_dec(v_u_3443_);
lean_inc_ref(v_body_3441_);
lean_inc_ref(v_arg_3442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_arg_3442_, v_body_3441_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
v___y_3473_ = _res.v0;
v___y_3474_ = _res.v1;
}
if (v___y_3474_ == 0)
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; uint8_t v_tag_3478_; 
v___x_3475_ = lean_obj_once(&l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6, &l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6_once, _init_l_Lean_Meta_Grind_NormSym_simpExists___redArg___closed__6);
v___x_3476_ = l_Lean_mkAppB(v___x_3475_, v_arg_3442_, v_body_3441_);
v___x_3477_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3477_, 0, v___y_3473_);
lean_ctor_set(v___x_3477_, 1, v___x_3476_);
lean_ctor_set_uint8(v___x_3477_, sizeof(void*)*2, v___x_3451_);
lean_ctor_set_uint8(v___x_3477_, sizeof(void*)*2 + 1, v___x_3451_);
v_tag_3478_ = 0;
struct lean_results_1 _res = {v___x_3477_, v_tag_3478_};
return _res;
}
else
{
uint8_t v_tag_3479_; 
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
v_tag_3479_ = 1;
struct lean_results_1 _res = {v___y_3473_, v_tag_3479_};
return _res;
}
}
}
else
{
uint8_t v_tag_3480_; 
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
v_tag_3480_ = 1;
struct lean_results_1 _res = {v___y_3452_, v_tag_3480_};
return _res;
}
}
else
{
lean_dec(v_u_3443_);
lean_dec_ref(v_arg_3442_);
lean_dec_ref(v_body_3441_);
goto v___jp_3426_;
}
}
}
else
{
lean_object* v___x_3552_; uint8_t v_tag_3553_; 
lean_dec_ref(v_arg_3439_);
lean_dec_ref(v___x_3436_);
lean_dec_ref(v___x_3434_);
v___x_3552_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___x_3552_, v_tag_3553_};
return _res;
}
}
}
}
v___jp_3426_:
{
lean_object* v___x_3427_; uint8_t v_tag_3428_; 
v___x_3427_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3428_ = 0;
struct lean_results_1 _res = {v___x_3427_, v_tag_3428_};
return _res;
}
v___jp_3429_:
{
lean_object* v___x_3430_; uint8_t v_tag_3431_; 
v___x_3430_ = ((lean_object*)(l_Lean_Meta_Grind_NormSym_eraseMData___redArg___closed__0));
v_tag_3431_ = 0;
struct lean_results_1 _res = {v___x_3430_, v_tag_3431_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpExists___redArg___boxed(lean_object* v_e_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_){
_start:
{
lean_object* v_res_3562_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpExists___redArg(v_e_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_);
v_res_3562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3562_, 0, _res.v0);
}
lean_dec(v_a_3560_);
lean_dec_ref(v_a_3559_);
lean_dec(v_a_3558_);
lean_dec_ref(v_a_3557_);
lean_dec(v_a_3556_);
lean_dec_ref(v_a_3555_);
lean_dec_ref(v_e_3554_);
return v_res_3562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpExists(lean_object* v_e_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_){
_start:
{
return l_Lean_Meta_Grind_NormSym_simpExists___redArg(v_e_3563_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSym_simpExists___boxed(lean_object* v_e_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_){
_start:
{
lean_object* v_res_3587_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpExists(v_e_3576_, v_a_3577_, v_a_3578_, v_a_3579_, v_a_3580_, v_a_3581_, v_a_3582_, v_a_3583_, v_a_3584_, v_a_3585_);
v_res_3587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3587_, 0, _res.v0);
}
lean_dec(v_a_3585_);
lean_dec_ref(v_a_3584_);
lean_dec(v_a_3583_);
lean_dec_ref(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec_ref(v_a_3580_);
lean_dec(v_a_3579_);
lean_dec_ref(v_a_3578_);
lean_dec(v_a_3577_);
lean_dec_ref(v_e_3576_);
return v_res_3587_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_NormSymProcs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_NormSymProcs(builtin);
}
#ifdef __cplusplus
}
#endif
