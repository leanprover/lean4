// Lean compiler output
// Module: Lean.Meta.Tactic.Cbv.ControlFlow
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.Simp.Result import Lean.Meta.Sym.Simp.Rewrite import Lean.Meta.Sym.Simp.ControlFlow import Lean.Meta.Sym.Simp.Discharger import Lean.Meta.Sym.Simp.Forall import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.InferType import Lean.Meta.Sym.Simp.App import Lean.Meta.SynthInstance import Lean.Meta.WHNF import Lean.Meta.AppBuilder import Init.Sym.Lemmas import Lean.Meta.Sym.Simp.TheoremsLookup import Lean.Meta.Tactic.Cbv.Opaque import Lean.Meta.Tactic.Cbv.CbvEvalExt import Lean.Compiler.NoncomputableAttr import Init.CbvSimproc import Lean.Meta.Tactic.Cbv.CbvSimproc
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Simp_getMatchTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_getConfig___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResult(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_project_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_isCbvOpaque___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_canUnfoldDefault(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_canUnfoldAtMatcher(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppRev(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Expr_replaceFn(lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_propagateOverApplied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simpCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpInterlaced(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_reduceRecMatcher_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 237, 71, 156, 244, 3, 80, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__5_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ite_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__9_value),LEAN_SCALAR_PTR_LITERAL(168, 126, 169, 138, 86, 190, 160, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ite_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__11_value),LEAN_SCALAR_PTR_LITERAL(101, 74, 75, 252, 5, 15, 175, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ite_true_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 140, 45, 159, 71, 73, 13, 89)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "ite_false_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(132, 158, 180, 207, 199, 71, 79, 30)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 96, 65, 173, 152, 155, 4, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__4_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ite_of_decide_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__11_value),LEAN_SCALAR_PTR_LITERAL(127, 109, 237, 55, 39, 153, 107, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ite_of_decide_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__13_value),LEAN_SCALAR_PTR_LITERAL(192, 96, 211, 151, 176, 247, 209, 172)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "ite_of_decide_eq_true_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 197, 90, 170, 26, 195, 233, 177)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "ite_of_decide_eq_false_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(240, 196, 167, 224, 128, 157, 64, 86)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 115, 5, 135, 85, 70, 205, 95)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__11_value),LEAN_SCALAR_PTR_LITERAL(217, 231, 214, 152, 207, 100, 121, 38)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__9_value),LEAN_SCALAR_PTR_LITERAL(28, 219, 17, 217, 43, 100, 109, 98)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ite_eq_right_of_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(85, 26, 223, 35, 242, 130, 83, 13)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ite_eq_left_of_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(73, 84, 15, 184, 226, 12, 142, 9)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Cbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(93, 144, 236, 69, 149, 78, 215, 228)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__9_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ControlFlow"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__9_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__9_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__10_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__9_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(153, 75, 2, 199, 142, 91, 93, 201)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__10_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__10_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__11_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__10_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(252, 60, 118, 117, 62, 213, 206, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__11_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__11_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__12_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__11_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(157, 4, 12, 27, 152, 101, 133, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__12_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__12_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__13_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__12_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(245, 145, 82, 72, 75, 94, 216, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__13_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__13_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__14_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__13_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(144, 2, 145, 22, 246, 43, 198, 251)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__14_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__14_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__15_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__15_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__15_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__14_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__15_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(124, 100, 175, 78, 162, 84, 105, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__17_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "simpIteCbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__17_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__17_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__18_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__17_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(74, 233, 198, 147, 223, 175, 34, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__18_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__18_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__19_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__1_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__19_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__19_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__20_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__19_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__20_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__20_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "dite_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 79, 213, 134, 118, 203, 8, 228)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dite_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__2_value),LEAN_SCALAR_PTR_LITERAL(26, 82, 15, 17, 1, 91, 226, 1)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mpr_prop"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 177, 76, 157, 211, 15, 217, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dite_true_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(120, 185, 89, 138, 56, 95, 240, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mpr_not"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__5_value),LEAN_SCALAR_PTR_LITERAL(121, 56, 250, 51, 9, 123, 141, 181)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "dite_false_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__8_value),LEAN_SCALAR_PTR_LITERAL(200, 44, 51, 241, 184, 46, 57, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "of_decide_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 143, 142, 104, 169, 34, 63, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "of_decide_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(101, 242, 48, 138, 187, 4, 117, 248)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(72, 238, 116, 219, 106, 19, 52, 46)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 21, 178, 198, 97, 164, 246, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__2_value),LEAN_SCALAR_PTR_LITERAL(78, 119, 178, 178, 249, 126, 188, 7)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 218, 189, 96, 14, 237, 238, 210)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "dite_eq_right_of_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(181, 72, 248, 145, 136, 9, 228, 221)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "dite_eq_left_of_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(36, 253, 19, 136, 170, 78, 36, 13)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__15_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "simpDIteCbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(190, 122, 172, 160, 23, 10, 186, 34)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__1_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "decide_isTrue"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 238, 232, 136, 147, 64, 116, 79)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "decide_isFalse"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__3_value),LEAN_SCALAR_PTR_LITERAL(30, 93, 112, 198, 213, 0, 204, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "decide_isTrue_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 46, 253, 225, 97, 126, 88, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "decide_isFalse_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(210, 108, 78, 146, 25, 88, 128, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "decide_eq_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 73, 110, 63, 16, 22, 220, 5)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "congr_simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "decide_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 46, 65, 221, 159, 136, 150, 89)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "decide_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(205, 8, 17, 237, 36, 213, 18, 105)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "decide_prop_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(55, 242, 168, 209, 35, 165, 174, 215)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "decide_prop_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__8_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(91, 57, 77, 17, 146, 195, 162, 163)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "simpDecideCbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__16_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value),LEAN_SCALAR_PTR_LITERAL(115, 206, 175, 80, 231, 183, 173, 95)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simpCond___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__13_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(76, 195, 71, 185, 148, 180, 220, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(30, 114, 151, 242, 65, 185, 169, 185)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "simpCbvCond"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(159, 133, 67, 239, 99, 33, 147, 98)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__6_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__7_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cbv"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 58, 216, 170, 2, 199, 127, 134)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__1_value),LEAN_SCALAR_PTR_LITERAL(174, 58, 109, 183, 100, 138, 243, 210)}};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "recMatcher:"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\n==>"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "simpDecidableRec"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(80, 52, 244, 154, 141, 147, 125, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rec"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(158, 146, 92, 125, 27, 135, 153, 152)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19____boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simp___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simpArrowTelescope___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "controlFlow"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 58, 216, 170, 2, 199, 127, 134)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 7, 140, 41, 97, 241, 74, 13)}};
static const lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "match `"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`:"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_tryMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0(lean_object* v_customCanUnfoldPredicate_x3f_1_, uint8_t v_canUnfoldPredicateConfig_2_, lean_object* v_cfg_3_, lean_object* v_info_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; lean_object* v___y_9_; uint8_t v___y_10_; 
v___x_8_ = l_Lean_ConstantInfo_name(v_info_4_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_isCbvOpaque___redArg(v___x_8_, v___y_6_);
v___y_9_ = _res.v0;
v___y_10_ = _res.v1;
}
lean_dec(v___x_8_);
if (v___y_10_ == 0)
{
uint8_t v___x_11_; 
v___x_11_ = lean_unbox(v___y_9_);
lean_dec(v___y_9_);
if (v___x_11_ == 0)
{
if (!lean_is_scalar(v_customCanUnfoldPredicate_x3f_1_))
{
lean_object* v_val_16_; lean_object* v___x_17_; 
v_val_16_ = lean_ctor_get(v_customCanUnfoldPredicate_x3f_1_, 0);
lean_inc(v_val_16_);
lean_dec_ref_known(v_customCanUnfoldPredicate_x3f_1_, 1);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
v___x_17_ = lean_apply_5(v_val_16_, v_cfg_3_, v_info_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_17_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_17_);
lean_dec_ref(v___x_17_);
return _res;
}
else
{
if (v_canUnfoldPredicateConfig_2_ == 0)
{
lean_object* v___y_12_; uint8_t v___y_13_; 
{
struct lean_results_1 _res = l_Lean_Meta_canUnfoldDefault(v_cfg_3_, v_info_4_, v___y_5_, v___y_6_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
lean_dec_ref(v_info_4_);
lean_dec_ref(v_cfg_3_);
struct lean_results_1 _res = {v___y_12_, v___y_13_};
return _res;
}
else
{
lean_object* v___y_14_; uint8_t v___y_15_; 
{
struct lean_results_1 _res = l_Lean_Meta_canUnfoldAtMatcher(v_cfg_3_, v_info_4_, v___y_5_, v___y_6_);
v___y_14_ = _res.v0;
v___y_15_ = _res.v1;
}
lean_dec_ref(v_info_4_);
lean_dec_ref(v_cfg_3_);
struct lean_results_1 _res = {v___y_14_, v___y_15_};
return _res;
}
}
}
else
{
uint8_t v___x_18_; uint8_t v_tag_19_; lean_object* v___x_20_; 
lean_dec_ref(v_info_4_);
lean_dec_ref(v_cfg_3_);
lean_dec(v_customCanUnfoldPredicate_x3f_1_);
v___x_18_ = 0;
v_tag_19_ = 0;
v___x_20_ = lean_box(v___x_18_);
struct lean_results_1 _res = {v___x_20_, v_tag_19_};
return _res;
}
}
else
{
lean_dec_ref(v_info_4_);
lean_dec_ref(v_cfg_3_);
lean_dec(v_customCanUnfoldPredicate_x3f_1_);
struct lean_results_1 _res = {v___y_9_, v___y_10_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0___boxed(lean_object* v_customCanUnfoldPredicate_x3f_21_, lean_object* v_canUnfoldPredicateConfig_22_, lean_object* v_cfg_23_, lean_object* v_info_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
uint8_t v_canUnfoldPredicateConfig_boxed_28_; lean_object* v_res_29_; 
v_canUnfoldPredicateConfig_boxed_28_ = lean_unbox(v_canUnfoldPredicateConfig_22_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0(v_customCanUnfoldPredicate_x3f_21_, v_canUnfoldPredicateConfig_boxed_28_, v_cfg_23_, v_info_24_, v___y_25_, v___y_26_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(lean_object* v_x_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_keyedConfig_36_; uint8_t v_trackZetaDelta_37_; lean_object* v_zetaDeltaSet_38_; lean_object* v_lctx_39_; lean_object* v_localInstances_40_; lean_object* v_defEqCtx_x3f_41_; lean_object* v_synthPendingDepth_42_; lean_object* v_customCanUnfoldPredicate_x3f_43_; uint8_t v_univApprox_44_; uint8_t v_inTypeClassResolution_45_; uint8_t v_cacheInferType_46_; lean_object* v___x_47_; uint8_t v_canUnfoldPredicateConfig_48_; lean_object* v___x_49_; lean_object* v___f_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v_keyedConfig_36_ = lean_ctor_get(v_a_31_, 0);
v_trackZetaDelta_37_ = lean_ctor_get_uint8(v_a_31_, sizeof(void*)*7);
v_zetaDeltaSet_38_ = lean_ctor_get(v_a_31_, 1);
v_lctx_39_ = lean_ctor_get(v_a_31_, 2);
v_localInstances_40_ = lean_ctor_get(v_a_31_, 3);
v_defEqCtx_x3f_41_ = lean_ctor_get(v_a_31_, 4);
v_synthPendingDepth_42_ = lean_ctor_get(v_a_31_, 5);
v_customCanUnfoldPredicate_x3f_43_ = lean_ctor_get(v_a_31_, 6);
v_univApprox_44_ = lean_ctor_get_uint8(v_a_31_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_45_ = lean_ctor_get_uint8(v_a_31_, sizeof(void*)*7 + 2);
v_cacheInferType_46_ = lean_ctor_get_uint8(v_a_31_, sizeof(void*)*7 + 3);
v___x_47_ = l_Lean_Meta_Context_config(v_a_31_);
v_canUnfoldPredicateConfig_48_ = lean_ctor_get_uint8(v___x_47_, 19);
lean_dec_ref(v___x_47_);
v___x_49_ = lean_box(v_canUnfoldPredicateConfig_48_);
lean_inc(v_customCanUnfoldPredicate_x3f_43_);
v___f_50_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_50_, 0, v_customCanUnfoldPredicate_x3f_43_);
lean_closure_set(v___f_50_, 1, v___x_49_);
v___x_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_51_, 0, v___f_50_);
lean_inc(v_synthPendingDepth_42_);
lean_inc(v_defEqCtx_x3f_41_);
lean_inc_ref(v_localInstances_40_);
lean_inc_ref(v_lctx_39_);
lean_inc(v_zetaDeltaSet_38_);
lean_inc_ref(v_keyedConfig_36_);
v___x_52_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_52_, 0, v_keyedConfig_36_);
lean_ctor_set(v___x_52_, 1, v_zetaDeltaSet_38_);
lean_ctor_set(v___x_52_, 2, v_lctx_39_);
lean_ctor_set(v___x_52_, 3, v_localInstances_40_);
lean_ctor_set(v___x_52_, 4, v_defEqCtx_x3f_41_);
lean_ctor_set(v___x_52_, 5, v_synthPendingDepth_42_);
lean_ctor_set(v___x_52_, 6, v___x_51_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*7, v_trackZetaDelta_37_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*7 + 1, v_univApprox_44_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*7 + 2, v_inTypeClassResolution_45_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*7 + 3, v_cacheInferType_46_);
lean_inc(v_a_34_);
lean_inc_ref(v_a_33_);
lean_inc(v_a_32_);
v___x_53_ = lean_apply_5(v_x_30_, v___x_52_, v_a_32_, v_a_33_, v_a_34_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_53_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_53_);
lean_dec_ref(v___x_53_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg___boxed(lean_object* v_x_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v_x_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard(lean_object* v_00_u03b1_61_, lean_object* v_x_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
return l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v_x_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___boxed(lean_object* v_00_u03b1_70_, lean_object* v_x_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v_res_77_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard(v_00_u03b1_70_, v_x_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v_a_75_);
lean_dec_ref(v_a_74_);
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
return v_res_77_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0(lean_object* v_k_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v_b_84_, lean_object* v_c_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v___x_91_; 
lean_inc(v___y_89_);
lean_inc_ref(v___y_88_);
lean_inc(v___y_87_);
lean_inc_ref(v___y_86_);
lean_inc(v___y_83_);
lean_inc_ref(v___y_82_);
lean_inc(v___y_81_);
lean_inc_ref(v___y_80_);
lean_inc(v___y_79_);
v___x_91_ = lean_apply_12(v_k_78_, v_b_84_, v_c_85_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_91_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_91_);
lean_dec_ref(v___x_91_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0___boxed(lean_object* v_k_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v_b_98_, lean_object* v_c_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0(v_k_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v_b_98_, v_c_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg(lean_object* v_type_106_, lean_object* v_k_107_, uint8_t v_cleanupAnnotations_108_, uint8_t v_whnfType_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v___f_120_; lean_object* v___y_121_; uint8_t v___y_122_; 
lean_inc(v___y_114_);
lean_inc_ref(v___y_113_);
lean_inc(v___y_112_);
lean_inc_ref(v___y_111_);
lean_inc(v___y_110_);
v___f_120_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___lam__0___boxed), 13, 6);
lean_closure_set(v___f_120_, 0, v_k_107_);
lean_closure_set(v___f_120_, 1, v___y_110_);
lean_closure_set(v___f_120_, 2, v___y_111_);
lean_closure_set(v___f_120_, 3, v___y_112_);
lean_closure_set(v___f_120_, 4, v___y_113_);
lean_closure_set(v___f_120_, 5, v___y_114_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_106_, v___f_120_, v_cleanupAnnotations_108_, v_whnfType_109_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
if (v___y_122_ == 0)
{
struct lean_results_1 _res = {v___y_121_, v___y_122_};
return _res;
}
else
{
uint8_t v_tag_123_; 
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_121_, v_tag_123_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg___boxed(lean_object* v_type_124_, lean_object* v_k_125_, lean_object* v_cleanupAnnotations_126_, lean_object* v_whnfType_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_138_; uint8_t v_whnfType_boxed_139_; lean_object* v_res_140_; 
v_cleanupAnnotations_boxed_138_ = lean_unbox(v_cleanupAnnotations_126_);
v_whnfType_boxed_139_ = lean_unbox(v_whnfType_127_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg(v_type_124_, v_k_125_, v_cleanupAnnotations_boxed_138_, v_whnfType_boxed_139_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
return v_res_140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0(lean_object* v_00_u03b1_141_, lean_object* v_type_142_, lean_object* v_k_143_, uint8_t v_cleanupAnnotations_144_, uint8_t v_whnfType_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg(v_type_142_, v_k_143_, v_cleanupAnnotations_144_, v_whnfType_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___boxed(lean_object* v_00_u03b1_158_, lean_object* v_type_159_, lean_object* v_k_160_, lean_object* v_cleanupAnnotations_161_, lean_object* v_whnfType_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_173_; uint8_t v_whnfType_boxed_174_; lean_object* v_res_175_; 
v_cleanupAnnotations_boxed_173_ = lean_unbox(v_cleanupAnnotations_161_);
v_whnfType_boxed_174_ = lean_unbox(v_whnfType_162_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0(v_00_u03b1_158_, v_type_159_, v_k_160_, v_cleanupAnnotations_boxed_173_, v_whnfType_boxed_174_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0(uint8_t v___x_179_, lean_object* v_inst_180_, lean_object* v___x_181_, uint8_t v___x_182_, lean_object* v_vars_183_, lean_object* v_body_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = l_Lean_Expr_cleanupAnnotations(v_body_184_);
v___x_201_ = l_Lean_Expr_isApp(v___x_200_);
if (v___x_201_ == 0)
{
lean_dec_ref(v___x_200_);
goto v___jp_195_;
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_202_ = l_Lean_Expr_appFnCleanup___redArg(v___x_200_);
v___x_203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__1));
v___x_204_ = l_Lean_Expr_isConstOf(v___x_202_, v___x_203_);
lean_dec_ref(v___x_202_);
if (v___x_204_ == 0)
{
lean_dec_ref(v___x_200_);
goto v___jp_195_;
}
else
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = lean_array_get_size(v_vars_183_);
v___x_206_ = lean_nat_dec_eq(v___x_205_, v___x_181_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v_tag_210_; 
lean_dec_ref(v___x_200_);
v___x_207_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_207_, 0, v___x_206_);
lean_ctor_set_uint8(v___x_207_, 1, v___x_206_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_207_);
lean_ctor_set(v___x_208_, 1, v_inst_180_);
v___x_209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
v_tag_210_ = 0;
struct lean_results_1 _res = {v___x_209_, v_tag_210_};
return _res;
}
else
{
lean_object* v_arg_211_; uint8_t v___x_212_; lean_object* v___y_213_; uint8_t v___y_214_; 
lean_dec_ref(v_inst_180_);
v_arg_211_ = lean_ctor_get(v___x_200_, 1);
lean_inc_ref(v_arg_211_);
lean_dec_ref(v___x_200_);
v___x_212_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_vars_183_, v_arg_211_, v___x_179_, v___x_182_, v___x_179_, v___x_182_, v___x_212_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
lean_object* v___x_215_; uint8_t v_tag_216_; 
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v___y_213_);
v_tag_216_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_216_};
return _res;
}
else
{
uint8_t v_tag_217_; 
v_tag_217_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_217_};
return _res;
}
}
}
}
v___jp_195_:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_196_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_196_, 0, v___x_179_);
lean_ctor_set_uint8(v___x_196_, 1, v___x_179_);
v___x_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v_inst_180_);
v___x_198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___boxed(lean_object* v___x_218_, lean_object* v_inst_219_, lean_object* v___x_220_, lean_object* v___x_221_, lean_object* v_vars_222_, lean_object* v_body_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
uint8_t v___x_15447__boxed_234_; uint8_t v___x_15449__boxed_235_; lean_object* v_res_236_; 
v___x_15447__boxed_234_ = lean_unbox(v___x_218_);
v___x_15449__boxed_235_ = lean_unbox(v___x_221_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0(v___x_15447__boxed_234_, v_inst_219_, v___x_220_, v___x_15449__boxed_235_, v_vars_222_, v_body_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_232_);
lean_dec_ref(v___y_231_);
lean_dec(v___y_230_);
lean_dec_ref(v___y_229_);
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v_body_223_);
lean_dec_ref(v_vars_222_);
lean_dec(v___x_220_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(lean_object* v_f_237_, lean_object* v_a_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
lean_object* v___y_247_; lean_object* v___x_251_; uint8_t v_debug_252_; 
v___x_251_ = lean_st_ref_get(v___y_240_);
v_debug_252_ = lean_ctor_get_uint8(v___x_251_, sizeof(void*)*13);
lean_dec(v___x_251_);
if (v_debug_252_ == 0)
{
v___y_247_ = v___y_240_;
goto v___jp_246_;
}
else
{
lean_object* v___y_253_; uint8_t v___y_254_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_237_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
lean_object* v___y_255_; uint8_t v___y_256_; 
lean_dec(v___y_253_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
if (v___y_256_ == 0)
{
lean_dec(v___y_255_);
v___y_247_ = v___y_240_;
goto v___jp_246_;
}
else
{
uint8_t v_tag_257_; 
lean_dec_ref(v_a_238_);
lean_dec_ref(v_f_237_);
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_255_, v_tag_257_};
return _res;
}
}
else
{
uint8_t v_tag_258_; 
lean_dec_ref(v_a_238_);
lean_dec_ref(v_f_237_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_258_};
return _res;
}
}
v___jp_246_:
{
lean_object* v___x_248_; 
v___x_248_ = l_Lean_Expr_app___override(v_f_237_, v_a_238_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_248_, v___y_247_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_f_259_, lean_object* v_a_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v_f_259_, v_a_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1(lean_object* v_args_269_, lean_object* v_endIdx_270_, lean_object* v_b_271_, lean_object* v_i_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = lean_nat_dec_le(v_endIdx_270_, v_i_272_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
v___x_284_ = l_Lean_instInhabitedExpr;
v___x_285_ = lean_array_get_borrowed(v___x_284_, v_args_269_, v_i_272_);
lean_inc(v___x_285_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v_b_271_, v___x_285_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = lean_nat_add(v_i_272_, v___x_288_);
lean_dec(v_i_272_);
v_b_271_ = v___y_286_;
v_i_272_ = v___x_289_;
goto _start;
}
else
{
lean_dec(v_i_272_);
struct lean_results_1 _res = {v___y_286_, v___y_287_};
return _res;
}
}
else
{
uint8_t v_tag_292_; 
lean_dec(v_i_272_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v_b_271_, v_tag_292_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1___boxed(lean_object* v_args_293_, lean_object* v_endIdx_294_, lean_object* v_b_295_, lean_object* v_i_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1(v_args_293_, v_endIdx_294_, v_b_295_, v_i_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec(v_endIdx_294_);
lean_dec_ref(v_args_293_);
return v_res_307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1(lean_object* v_f_308_, lean_object* v_args_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_array_get_size(v_args_309_);
return l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1(v_args_309_, v___x_321_, v_f_308_, v___x_320_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1___boxed(lean_object* v_f_324_, lean_object* v_args_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1(v_f_324_, v_args_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v_args_325_);
return v_res_336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(lean_object* v_inst_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; uint8_t v___y_357_; lean_object* v___y_358_; uint8_t v___y_359_; lean_object* v___y_360_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_364_; lean_object* v_fn_373_; lean_object* v_args_374_; lean_object* v___y_375_; lean_object* v___y_376_; lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = l_Lean_Expr_getAppFn(v_inst_341_);
v___x_425_ = l_Lean_Expr_isApp(v_inst_341_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; 
v___x_426_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__0));
v_fn_373_ = v___x_424_;
v_args_374_ = v___x_426_;
v___y_375_ = v_a_342_;
v___y_376_ = v_a_343_;
v___y_377_ = v_a_344_;
v___y_378_ = v_a_345_;
v___y_379_ = v_a_346_;
v___y_380_ = v_a_347_;
v___y_381_ = v_a_348_;
v___y_382_ = v_a_349_;
v___y_383_ = v_a_350_;
goto v___jp_372_;
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = l_Lean_Expr_getAppNumArgs(v_inst_341_);
v___x_428_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_427_, v_inst_341_);
lean_dec(v___x_427_);
v_fn_373_ = v___x_424_;
v_args_374_ = v___x_428_;
v___y_375_ = v_a_342_;
v___y_376_ = v_a_343_;
v___y_377_ = v_a_344_;
v___y_378_ = v_a_345_;
v___y_379_ = v_a_346_;
v___y_380_ = v_a_347_;
v___y_381_ = v_a_348_;
v___y_382_ = v_a_349_;
v___y_383_ = v_a_350_;
goto v___jp_372_;
}
v___jp_352_:
{
lean_object* v___y_365_; uint8_t v___y_366_; 
lean_inc_ref(v___y_364_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaRevS(v___y_358_, v___y_364_, v___y_361_, v___y_353_, v___y_360_, v___y_363_, v___y_356_, v___y_355_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; uint8_t v_tag_370_; 
v___x_367_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_367_, 0, v___y_365_);
lean_ctor_set(v___x_367_, 1, v___y_362_);
lean_ctor_set_uint8(v___x_367_, sizeof(void*)*2, v___y_357_);
lean_ctor_set_uint8(v___x_367_, sizeof(void*)*2 + 1, v___y_359_);
v___x_368_ = l_Lean_mkAppRev(v___y_354_, v___y_364_);
lean_dec_ref(v___y_364_);
v___x_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_369_, 0, v___x_367_);
lean_ctor_set(v___x_369_, 1, v___x_368_);
v_tag_370_ = 0;
struct lean_results_1 _res = {v___x_369_, v_tag_370_};
return _res;
}
else
{
uint8_t v_tag_371_; 
lean_dec_ref(v___y_364_);
lean_dec_ref(v___y_362_);
lean_dec_ref(v___y_354_);
v_tag_371_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_371_};
return _res;
}
}
v___jp_372_:
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_array_get_size(v_args_374_);
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_nat_dec_eq(v___x_384_, v___x_385_);
if (v___x_386_ == 0)
{
uint8_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___f_390_; lean_object* v___x_391_; 
v___x_387_ = 1;
v___x_388_ = lean_box(v___x_386_);
v___x_389_ = lean_box(v___x_387_);
lean_inc_ref(v_inst_341_);
v___f_390_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___boxed), 16, 4);
lean_closure_set(v___f_390_, 0, v___x_388_);
lean_closure_set(v___f_390_, 1, v_inst_341_);
lean_closure_set(v___f_390_, 2, v___x_384_);
lean_closure_set(v___f_390_, 3, v___x_389_);
lean_inc_ref(v_fn_373_);
v___x_391_ = lean_infer_type(v_fn_373_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
if (lean_ptr_tag(v___x_391_) == 0)
{
lean_object* v_a_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
v_a_392_ = lean_ctor_get(v___x_391_, 0);
lean_inc(v_a_392_);
lean_dec_ref_known(v___x_391_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__0___redArg(v_a_392_, v___f_390_, v___x_386_, v___x_387_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
if (lean_obj_tag(v___y_393_) == 0)
{
lean_object* v_a_395_; uint8_t v_tag_396_; 
lean_dec_ref(v_args_374_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_a_395_ = lean_ctor_get(v___y_393_, 0);
lean_inc(v_a_395_);
lean_dec_ref_known(v___y_393_, 1);
v_tag_396_ = 0;
struct lean_results_1 _res = {v_a_395_, v_tag_396_};
return _res;
}
else
{
lean_object* v_a_397_; lean_object* v___y_398_; uint8_t v___y_399_; 
v_a_397_ = lean_ctor_get(v___y_393_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v___y_393_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_a_397_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_398_ = _res.v0;
v___y_399_ = _res.v1;
}
if (v___y_399_ == 0)
{
lean_object* v___y_400_; uint8_t v___y_401_; 
lean_inc(v___y_398_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1(v___y_398_, v_args_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
lean_dec_ref(v_args_374_);
if (v___y_401_ == 0)
{
lean_object* v___y_402_; uint8_t v___y_403_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgRange(v___y_400_, v___x_385_, v___x_384_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_402_ = _res.v0;
v___y_403_ = _res.v1;
}
if (v___y_403_ == 0)
{
if (lean_obj_tag(v___y_402_) == 0)
{
lean_object* v___x_404_; uint8_t v_tag_405_; 
lean_dec(v___y_398_);
lean_dec_ref(v_fn_373_);
v___x_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_404_, 0, v___y_402_);
lean_ctor_set(v___x_404_, 1, v_inst_341_);
v_tag_405_ = 0;
struct lean_results_1 _res = {v___x_404_, v_tag_405_};
return _res;
}
else
{
lean_object* v_e_x27_406_; lean_object* v_proof_407_; uint8_t v_done_408_; uint8_t v_contextDependent_409_; uint8_t v___x_410_; 
lean_dec_ref(v_inst_341_);
v_e_x27_406_ = lean_ctor_get(v___y_402_, 0);
lean_inc_ref(v_e_x27_406_);
v_proof_407_ = lean_ctor_get(v___y_402_, 1);
lean_inc_ref(v_proof_407_);
v_done_408_ = lean_ctor_get_uint8(v___y_402_, sizeof(void*)*2);
v_contextDependent_409_ = lean_ctor_get_uint8(v___y_402_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_402_, 2);
v___x_410_ = l_Lean_Expr_isApp(v_e_x27_406_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; 
lean_dec_ref(v_e_x27_406_);
v___x_411_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__0));
v___y_353_ = v___y_379_;
v___y_354_ = v_fn_373_;
v___y_355_ = v___y_383_;
v___y_356_ = v___y_382_;
v___y_357_ = v_done_408_;
v___y_358_ = v___y_398_;
v___y_359_ = v_contextDependent_409_;
v___y_360_ = v___y_380_;
v___y_361_ = v___y_378_;
v___y_362_ = v_proof_407_;
v___y_363_ = v___y_381_;
v___y_364_ = v___x_411_;
goto v___jp_352_;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = l_Lean_Expr_getAppNumArgs(v_e_x27_406_);
v___x_413_ = lean_mk_empty_array_with_capacity(v___x_412_);
lean_dec(v___x_412_);
v___x_414_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_x27_406_, v___x_413_);
lean_dec_ref(v_e_x27_406_);
v___y_353_ = v___y_379_;
v___y_354_ = v_fn_373_;
v___y_355_ = v___y_383_;
v___y_356_ = v___y_382_;
v___y_357_ = v_done_408_;
v___y_358_ = v___y_398_;
v___y_359_ = v_contextDependent_409_;
v___y_360_ = v___y_380_;
v___y_361_ = v___y_378_;
v___y_362_ = v_proof_407_;
v___y_363_ = v___y_381_;
v___y_364_ = v___x_414_;
goto v___jp_352_;
}
}
}
else
{
uint8_t v_tag_415_; 
lean_dec(v___y_398_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_tag_415_ = 1;
struct lean_results_1 _res = {v___y_402_, v_tag_415_};
return _res;
}
}
else
{
uint8_t v_tag_416_; 
lean_dec(v___y_398_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_tag_416_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_416_};
return _res;
}
}
else
{
uint8_t v_tag_417_; 
lean_dec_ref(v_args_374_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_398_, v_tag_417_};
return _res;
}
}
}
else
{
uint8_t v_tag_418_; 
lean_dec_ref(v_args_374_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___y_393_, v_tag_418_};
return _res;
}
}
else
{
lean_object* v_a_419_; uint8_t v_tag_420_; 
lean_dec_ref(v___f_390_);
lean_dec_ref(v_args_374_);
lean_dec_ref(v_fn_373_);
lean_dec_ref(v_inst_341_);
v_a_419_ = lean_ctor_get(v___x_391_, 0);
lean_inc(v_a_419_);
lean_dec_ref_known(v___x_391_, 1);
v_tag_420_ = 1;
struct lean_results_1 _res = {v_a_419_, v_tag_420_};
return _res;
}
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v_tag_423_; 
lean_dec_ref(v_args_374_);
lean_dec_ref(v_fn_373_);
v___x_421_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1));
v___x_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
lean_ctor_set(v___x_422_, 1, v_inst_341_);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___boxed(lean_object* v_inst_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(v_inst_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2(lean_object* v_f_441_, lean_object* v_a_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v_f_441_, v_a_442_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___boxed(lean_object* v_f_455_, lean_object* v_a_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2(v_f_455_, v_a_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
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
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable(lean_object* v_f_493_, lean_object* v_00_u03b1_494_, lean_object* v_c_495_, lean_object* v_inst_496_, lean_object* v_a_497_, lean_object* v_b_498_, lean_object* v_instToMatch_499_, lean_object* v_fallback_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___y_511_; uint8_t v___y_512_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_instToMatch_499_, v_a_507_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = l_Lean_Expr_cleanupAnnotations(v___y_511_);
lean_dec(v___y_511_);
v___x_514_ = l_Lean_Expr_isApp(v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; 
lean_dec_ref(v___x_513_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
lean_inc(v_a_507_);
lean_inc_ref(v_a_506_);
lean_inc(v_a_505_);
lean_inc_ref(v_a_504_);
lean_inc(v_a_503_);
lean_inc_ref(v_a_502_);
lean_inc(v_a_501_);
v___x_515_ = lean_apply_10(v_fallback_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_515_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_515_);
lean_dec_ref(v___x_515_);
return _res;
}
else
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = l_Lean_Expr_appFnCleanup___redArg(v___x_513_);
v___x_517_ = l_Lean_Expr_isApp(v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; 
lean_dec_ref(v___x_516_);
lean_dec_ref(v___x_513_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
lean_inc(v_a_507_);
lean_inc_ref(v_a_506_);
lean_inc(v_a_505_);
lean_inc_ref(v_a_504_);
lean_inc(v_a_503_);
lean_inc_ref(v_a_502_);
lean_inc(v_a_501_);
v___x_518_ = lean_apply_10(v_fallback_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_518_);
lean_dec_ref(v___x_518_);
return _res;
}
else
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = l_Lean_Expr_appFnCleanup___redArg(v___x_516_);
v___x_520_ = l_Lean_Expr_isApp(v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; 
lean_dec_ref(v___x_519_);
lean_dec_ref(v___x_516_);
lean_dec_ref(v___x_513_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
lean_inc(v_a_507_);
lean_inc_ref(v_a_506_);
lean_inc(v_a_505_);
lean_inc_ref(v_a_504_);
lean_inc(v_a_503_);
lean_inc_ref(v_a_502_);
lean_inc(v_a_501_);
v___x_521_ = lean_apply_10(v_fallback_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_521_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_521_);
lean_dec_ref(v___x_521_);
return _res;
}
else
{
lean_object* v___x_522_; lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_522_ = l_Lean_Expr_appFnCleanup___redArg(v___x_519_);
lean_dec_ref(v___x_519_);
v___x_523_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_524_ = l_Lean_Expr_isConstOf(v___x_522_, v___x_523_);
lean_dec_ref(v___x_522_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; 
lean_dec_ref(v___x_516_);
lean_dec_ref(v___x_513_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
lean_inc(v_a_507_);
lean_inc_ref(v_a_506_);
lean_inc(v_a_505_);
lean_inc_ref(v_a_504_);
lean_inc(v_a_503_);
lean_inc_ref(v_a_502_);
lean_inc(v_a_501_);
v___x_525_ = lean_apply_10(v_fallback_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_525_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_525_);
lean_dec_ref(v___x_525_);
return _res;
}
else
{
lean_object* v_arg_526_; lean_object* v_arg_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
v_arg_526_ = lean_ctor_get(v___x_513_, 1);
lean_inc_ref(v_arg_526_);
lean_dec_ref(v___x_513_);
v_arg_527_ = lean_ctor_get(v___x_516_, 1);
lean_inc_ref(v_arg_527_);
lean_dec_ref(v___x_516_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_527_, v_a_507_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_530_ = l_Lean_Expr_cleanupAnnotations(v___y_528_);
lean_dec(v___y_528_);
v___x_531_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_532_ = l_Lean_Expr_isConstOf(v___x_530_, v___x_531_);
if (v___x_532_ == 0)
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_534_ = l_Lean_Expr_isConstOf(v___x_530_, v___x_533_);
lean_dec_ref(v___x_530_);
if (v___x_534_ == 0)
{
lean_object* v___x_535_; 
lean_dec_ref(v_arg_526_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
lean_inc(v_a_507_);
lean_inc_ref(v_a_506_);
lean_inc(v_a_505_);
lean_inc_ref(v_a_504_);
lean_inc(v_a_503_);
lean_inc_ref(v_a_502_);
lean_inc(v_a_501_);
v___x_535_ = lean_apply_10(v_fallback_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_535_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_535_);
lean_dec_ref(v___x_535_);
return _res;
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v_tag_541_; 
lean_dec_ref(v_fallback_500_);
v___x_536_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__10));
v___x_537_ = l_Lean_Expr_constLevels_x21(v_f_493_);
v___x_538_ = l_Lean_mkConst(v___x_536_, v___x_537_);
lean_inc_ref(v_a_497_);
v___x_539_ = l_Lean_mkApp6(v___x_538_, v_00_u03b1_494_, v_c_495_, v_inst_496_, v_a_497_, v_b_498_, v_arg_526_);
v___x_540_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_540_, 0, v_a_497_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
lean_ctor_set_uint8(v___x_540_, sizeof(void*)*2, v___x_532_);
lean_ctor_set_uint8(v___x_540_, sizeof(void*)*2 + 1, v___x_532_);
v_tag_541_ = 0;
struct lean_results_1 _res = {v___x_540_, v_tag_541_};
return _res;
}
}
else
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; uint8_t v___x_546_; lean_object* v___x_547_; uint8_t v_tag_548_; 
lean_dec_ref(v___x_530_);
lean_dec_ref(v_fallback_500_);
v___x_542_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__12));
v___x_543_ = l_Lean_Expr_constLevels_x21(v_f_493_);
v___x_544_ = l_Lean_mkConst(v___x_542_, v___x_543_);
lean_inc_ref(v_b_498_);
v___x_545_ = l_Lean_mkApp6(v___x_544_, v_00_u03b1_494_, v_c_495_, v_inst_496_, v_a_497_, v_b_498_, v_arg_526_);
v___x_546_ = 0;
v___x_547_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_547_, 0, v_b_498_);
lean_ctor_set(v___x_547_, 1, v___x_545_);
lean_ctor_set_uint8(v___x_547_, sizeof(void*)*2, v___x_546_);
lean_ctor_set_uint8(v___x_547_, sizeof(void*)*2 + 1, v___x_546_);
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_547_, v_tag_548_};
return _res;
}
}
else
{
uint8_t v_tag_549_; 
lean_dec_ref(v_arg_526_);
lean_dec_ref(v_fallback_500_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_528_, v_tag_549_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_550_; 
lean_dec_ref(v_fallback_500_);
lean_dec_ref(v_b_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_inst_496_);
lean_dec_ref(v_c_495_);
lean_dec_ref(v_00_u03b1_494_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_511_, v_tag_550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___boxed(lean_object** _args){
lean_object* v_f_551_ = _args[0];
lean_object* v_00_u03b1_552_ = _args[1];
lean_object* v_c_553_ = _args[2];
lean_object* v_inst_554_ = _args[3];
lean_object* v_a_555_ = _args[4];
lean_object* v_b_556_ = _args[5];
lean_object* v_instToMatch_557_ = _args[6];
lean_object* v_fallback_558_ = _args[7];
lean_object* v_a_559_ = _args[8];
lean_object* v_a_560_ = _args[9];
lean_object* v_a_561_ = _args[10];
lean_object* v_a_562_ = _args[11];
lean_object* v_a_563_ = _args[12];
lean_object* v_a_564_ = _args[13];
lean_object* v_a_565_ = _args[14];
lean_object* v_a_566_ = _args[15];
lean_object* v_a_567_ = _args[16];
lean_object* v_a_568_ = _args[17];
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable(v_f_551_, v_00_u03b1_552_, v_c_553_, v_inst_554_, v_a_555_, v_b_556_, v_instToMatch_557_, v_fallback_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_f_551_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr(lean_object* v_f_580_, lean_object* v_00_u03b1_581_, lean_object* v_c_582_, lean_object* v_inst_583_, lean_object* v_a_584_, lean_object* v_b_585_, lean_object* v_c_x27_586_, lean_object* v_h_587_, lean_object* v_inst_x27_588_, lean_object* v_fallback_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
lean_object* v___y_600_; uint8_t v___y_601_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_inst_x27_588_, v_a_596_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
if (v___y_601_ == 0)
{
lean_object* v___x_602_; uint8_t v___x_603_; 
v___x_602_ = l_Lean_Expr_cleanupAnnotations(v___y_600_);
lean_dec(v___y_600_);
v___x_603_ = l_Lean_Expr_isApp(v___x_602_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; 
lean_dec_ref(v___x_602_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc(v_a_592_);
lean_inc_ref(v_a_591_);
lean_inc(v_a_590_);
v___x_604_ = lean_apply_10(v_fallback_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_604_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_604_);
lean_dec_ref(v___x_604_);
return _res;
}
else
{
lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_605_ = l_Lean_Expr_appFnCleanup___redArg(v___x_602_);
v___x_606_ = l_Lean_Expr_isApp(v___x_605_);
if (v___x_606_ == 0)
{
lean_object* v___x_607_; 
lean_dec_ref(v___x_605_);
lean_dec_ref(v___x_602_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc(v_a_592_);
lean_inc_ref(v_a_591_);
lean_inc(v_a_590_);
v___x_607_ = lean_apply_10(v_fallback_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_607_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_607_);
lean_dec_ref(v___x_607_);
return _res;
}
else
{
lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_608_ = l_Lean_Expr_appFnCleanup___redArg(v___x_605_);
v___x_609_ = l_Lean_Expr_isApp(v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; 
lean_dec_ref(v___x_608_);
lean_dec_ref(v___x_605_);
lean_dec_ref(v___x_602_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc(v_a_592_);
lean_inc_ref(v_a_591_);
lean_inc(v_a_590_);
v___x_610_ = lean_apply_10(v_fallback_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_610_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_610_);
lean_dec_ref(v___x_610_);
return _res;
}
else
{
lean_object* v___x_611_; lean_object* v___x_612_; uint8_t v___x_613_; 
v___x_611_ = l_Lean_Expr_appFnCleanup___redArg(v___x_608_);
lean_dec_ref(v___x_608_);
v___x_612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_613_ = l_Lean_Expr_isConstOf(v___x_611_, v___x_612_);
lean_dec_ref(v___x_611_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; 
lean_dec_ref(v___x_605_);
lean_dec_ref(v___x_602_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc(v_a_592_);
lean_inc_ref(v_a_591_);
lean_inc(v_a_590_);
v___x_614_ = lean_apply_10(v_fallback_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_614_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_614_);
lean_dec_ref(v___x_614_);
return _res;
}
else
{
lean_object* v_arg_615_; lean_object* v_arg_616_; lean_object* v___y_617_; uint8_t v___y_618_; 
v_arg_615_ = lean_ctor_get(v___x_602_, 1);
lean_inc_ref(v_arg_615_);
lean_dec_ref(v___x_602_);
v_arg_616_ = lean_ctor_get(v___x_605_, 1);
lean_inc_ref(v_arg_616_);
lean_dec_ref(v___x_605_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_616_, v_a_596_);
v___y_617_ = _res.v0;
v___y_618_ = _res.v1;
}
if (v___y_618_ == 0)
{
lean_object* v___x_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v___x_619_ = l_Lean_Expr_cleanupAnnotations(v___y_617_);
lean_dec(v___y_617_);
v___x_620_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_621_ = l_Lean_Expr_isConstOf(v___x_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_622_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_623_ = l_Lean_Expr_isConstOf(v___x_619_, v___x_622_);
lean_dec_ref(v___x_619_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_dec_ref(v_arg_615_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc(v_a_592_);
lean_inc_ref(v_a_591_);
lean_inc(v_a_590_);
v___x_624_ = lean_apply_10(v_fallback_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_624_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_624_);
lean_dec_ref(v___x_624_);
return _res;
}
else
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; uint8_t v_tag_630_; 
lean_dec_ref(v_fallback_589_);
v___x_625_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__1));
v___x_626_ = l_Lean_Expr_constLevels_x21(v_f_580_);
v___x_627_ = l_Lean_mkConst(v___x_625_, v___x_626_);
lean_inc_ref(v_a_584_);
v___x_628_ = l_Lean_mkApp8(v___x_627_, v_00_u03b1_581_, v_c_582_, v_inst_583_, v_a_584_, v_b_585_, v_c_x27_586_, v_h_587_, v_arg_615_);
v___x_629_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_629_, 0, v_a_584_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
lean_ctor_set_uint8(v___x_629_, sizeof(void*)*2, v___x_621_);
lean_ctor_set_uint8(v___x_629_, sizeof(void*)*2 + 1, v___x_621_);
v_tag_630_ = 0;
struct lean_results_1 _res = {v___x_629_, v_tag_630_};
return _res;
}
}
else
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; uint8_t v___x_635_; lean_object* v___x_636_; uint8_t v_tag_637_; 
lean_dec_ref(v___x_619_);
lean_dec_ref(v_fallback_589_);
v___x_631_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___closed__3));
v___x_632_ = l_Lean_Expr_constLevels_x21(v_f_580_);
v___x_633_ = l_Lean_mkConst(v___x_631_, v___x_632_);
lean_inc_ref(v_b_585_);
v___x_634_ = l_Lean_mkApp8(v___x_633_, v_00_u03b1_581_, v_c_582_, v_inst_583_, v_a_584_, v_b_585_, v_c_x27_586_, v_h_587_, v_arg_615_);
v___x_635_ = 0;
v___x_636_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_636_, 0, v_b_585_);
lean_ctor_set(v___x_636_, 1, v___x_634_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2, v___x_635_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2 + 1, v___x_635_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_637_};
return _res;
}
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref(v_arg_615_);
lean_dec_ref(v_fallback_589_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_617_, v_tag_638_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_639_; 
lean_dec_ref(v_fallback_589_);
lean_dec_ref(v_h_587_);
lean_dec_ref(v_c_x27_586_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_c_582_);
lean_dec_ref(v_00_u03b1_581_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_600_, v_tag_639_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr___boxed(lean_object** _args){
lean_object* v_f_640_ = _args[0];
lean_object* v_00_u03b1_641_ = _args[1];
lean_object* v_c_642_ = _args[2];
lean_object* v_inst_643_ = _args[3];
lean_object* v_a_644_ = _args[4];
lean_object* v_b_645_ = _args[5];
lean_object* v_c_x27_646_ = _args[6];
lean_object* v_h_647_ = _args[7];
lean_object* v_inst_x27_648_ = _args[8];
lean_object* v_fallback_649_ = _args[9];
lean_object* v_a_650_ = _args[10];
lean_object* v_a_651_ = _args[11];
lean_object* v_a_652_ = _args[12];
lean_object* v_a_653_ = _args[13];
lean_object* v_a_654_ = _args[14];
lean_object* v_a_655_ = _args[15];
lean_object* v_a_656_ = _args[16];
lean_object* v_a_657_ = _args[17];
lean_object* v_a_658_ = _args[18];
lean_object* v_a_659_ = _args[19];
_start:
{
lean_object* v_res_660_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr(v_f_640_, v_00_u03b1_641_, v_c_642_, v_inst_643_, v_a_644_, v_b_645_, v_c_x27_646_, v_h_647_, v_inst_x27_648_, v_fallback_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_);
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_f_640_);
return v_res_660_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0(uint8_t v___x_661_, lean_object* v_inst_662_, lean_object* v___x_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
lean_object* v___y_670_; lean_object* v___x_675_; uint8_t v_transparency_676_; uint8_t v___x_677_; 
v___x_675_ = l_Lean_Meta_Context_config(v___y_664_);
v_transparency_676_ = lean_ctor_get_uint8(v___x_675_, 9);
lean_dec_ref(v___x_675_);
v___x_677_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_676_, v___x_661_);
if (v___x_677_ == 0)
{
lean_object* v_keyedConfig_678_; uint8_t v_trackZetaDelta_679_; lean_object* v_zetaDeltaSet_680_; lean_object* v_lctx_681_; lean_object* v_localInstances_682_; lean_object* v_defEqCtx_x3f_683_; lean_object* v_synthPendingDepth_684_; lean_object* v_customCanUnfoldPredicate_x3f_685_; uint8_t v_univApprox_686_; uint8_t v_inTypeClassResolution_687_; uint8_t v_cacheInferType_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_697_; 
v_keyedConfig_678_ = lean_ctor_get(v___y_664_, 0);
v_trackZetaDelta_679_ = lean_ctor_get_uint8(v___y_664_, sizeof(void*)*7);
v_zetaDeltaSet_680_ = lean_ctor_get(v___y_664_, 1);
v_lctx_681_ = lean_ctor_get(v___y_664_, 2);
v_localInstances_682_ = lean_ctor_get(v___y_664_, 3);
v_defEqCtx_x3f_683_ = lean_ctor_get(v___y_664_, 4);
v_synthPendingDepth_684_ = lean_ctor_get(v___y_664_, 5);
v_customCanUnfoldPredicate_x3f_685_ = lean_ctor_get(v___y_664_, 6);
v_univApprox_686_ = lean_ctor_get_uint8(v___y_664_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_687_ = lean_ctor_get_uint8(v___y_664_, sizeof(void*)*7 + 2);
v_cacheInferType_688_ = lean_ctor_get_uint8(v___y_664_, sizeof(void*)*7 + 3);
v_isSharedCheck_697_ = !lean_is_exclusive(v___y_664_);
if (v_isSharedCheck_697_ == 0)
{
v___x_690_ = v___y_664_;
v_isShared_691_ = v_isSharedCheck_697_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_685_);
lean_inc(v_synthPendingDepth_684_);
lean_inc(v_defEqCtx_x3f_683_);
lean_inc(v_localInstances_682_);
lean_inc(v_lctx_681_);
lean_inc(v_zetaDeltaSet_680_);
lean_inc(v_keyedConfig_678_);
lean_dec(v___y_664_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_697_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_661_, v_keyedConfig_678_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 0, v___x_692_);
v___x_694_ = v___x_690_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_zetaDeltaSet_680_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v_lctx_681_);
lean_ctor_set(v_reuseFailAlloc_696_, 3, v_localInstances_682_);
lean_ctor_set(v_reuseFailAlloc_696_, 4, v_defEqCtx_x3f_683_);
lean_ctor_set(v_reuseFailAlloc_696_, 5, v_synthPendingDepth_684_);
lean_ctor_set(v_reuseFailAlloc_696_, 6, v_customCanUnfoldPredicate_x3f_685_);
lean_ctor_set_uint8(v_reuseFailAlloc_696_, sizeof(void*)*7, v_trackZetaDelta_679_);
lean_ctor_set_uint8(v_reuseFailAlloc_696_, sizeof(void*)*7 + 1, v_univApprox_686_);
lean_ctor_set_uint8(v_reuseFailAlloc_696_, sizeof(void*)*7 + 2, v_inTypeClassResolution_687_);
lean_ctor_set_uint8(v_reuseFailAlloc_696_, sizeof(void*)*7 + 3, v_cacheInferType_688_);
v___x_694_ = v_reuseFailAlloc_696_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_project_x3f(v_inst_662_, v___x_663_, v___x_694_, v___y_665_, v___y_666_, v___y_667_);
v___x_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_695_, 0, _res.v0);
}
lean_dec_ref(v___x_694_);
v___y_670_ = v___x_695_;
goto v___jp_669_;
}
}
}
else
{
lean_object* v___x_698_; 
{
struct lean_results_1 _res = l_Lean_Meta_project_x3f(v_inst_662_, v___x_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_);
v___x_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_698_, 0, _res.v0);
}
lean_dec_ref(v___y_664_);
v___y_670_ = v___x_698_;
goto v___jp_669_;
}
v___jp_669_:
{
if (lean_ptr_tag(v___y_670_) == 0)
{
lean_object* v_a_671_; uint8_t v_tag_672_; 
v_a_671_ = lean_ctor_get(v___y_670_, 0);
lean_inc(v_a_671_);
lean_dec_ref_known(v___y_670_, 1);
v_tag_672_ = 0;
struct lean_results_1 _res = {v_a_671_, v_tag_672_};
return _res;
}
else
{
lean_object* v_a_673_; uint8_t v_tag_674_; 
v_a_673_ = lean_ctor_get(v___y_670_, 0);
lean_inc(v_a_673_);
lean_dec_ref_known(v___y_670_, 1);
v_tag_674_ = 1;
struct lean_results_1 _res = {v_a_673_, v_tag_674_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0___boxed(lean_object* v___x_699_, lean_object* v_inst_700_, lean_object* v___x_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
uint8_t v___x_14383__boxed_707_; lean_object* v_res_708_; 
v___x_14383__boxed_707_ = lean_unbox(v___x_699_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0(v___x_14383__boxed_707_, v_inst_700_, v___x_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec(v___x_701_);
return v_res_708_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2(void){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_713_ = lean_box(0);
v___x_714_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1));
v___x_715_ = l_Lean_mkConst(v___x_714_, v___x_713_);
return v___x_715_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6(void){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_721_ = lean_unsigned_to_nat(1u);
v___x_722_ = l_Lean_Level_ofNat(v___x_721_);
return v___x_722_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = lean_box(0);
v___x_724_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__6);
v___x_725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
lean_ctor_set(v___x_725_, 1, v___x_723_);
return v___x_725_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_726_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__7);
v___x_727_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__5));
v___x_728_ = l_Lean_Expr_const___override(v___x_727_, v___x_726_);
return v___x_728_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_731_ = lean_box(0);
v___x_732_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__9));
v___x_733_ = l_Lean_mkConst(v___x_732_, v___x_731_);
return v___x_733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable(lean_object* v_f_744_, lean_object* v_00_u03b1_745_, lean_object* v_c_746_, lean_object* v_inst_747_, lean_object* v_a_748_, lean_object* v_b_749_, lean_object* v_fallback_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v___x_761_; uint8_t v___x_762_; lean_object* v___x_763_; lean_object* v___f_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_761_ = lean_unsigned_to_nat(0u);
v___x_762_ = 5;
v___x_763_ = lean_box(v___x_762_);
lean_inc_ref(v_inst_747_);
v___f_764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0___boxed), 8, 3);
lean_closure_set(v___f_764_, 0, v___x_763_);
lean_closure_set(v___f_764_, 1, v_inst_747_);
lean_closure_set(v___f_764_, 2, v___x_761_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_764_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
if (v___y_766_ == 0)
{
if (!lean_is_scalar(v___y_765_))
{
lean_object* v_val_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___y_791_; uint8_t v___y_792_; 
v_val_788_ = lean_ctor_get(v___y_765_, 0);
lean_inc(v_val_788_);
lean_dec_ref_known(v___y_765_, 1);
v___x_789_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2);
lean_inc_ref(v_inst_747_);
lean_inc_ref(v_c_746_);
v___x_790_ = l_Lean_mkAppB(v___x_789_, v_c_746_, v_inst_747_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_788_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
if (v___y_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_793_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_794_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc_n(v___y_791_, 2);
v___x_795_ = l_Lean_mkAppB(v___x_793_, v___x_794_, v___y_791_);
v___x_796_ = lean_sym_simp(v___y_791_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
if (lean_ptr_tag(v___x_796_) == 0)
{
lean_object* v_a_797_; uint8_t v___x_798_; lean_object* v_e_x27_800_; lean_object* v_proof_801_; uint8_t v_contextDependent_802_; 
v_a_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_a_797_);
lean_dec_ref_known(v___x_796_, 1);
v___x_798_ = 0;
if (lean_obj_tag(v_a_797_) == 0)
{
uint8_t v_contextDependent_824_; 
lean_dec_ref(v___x_790_);
v_contextDependent_824_ = lean_ctor_get_uint8(v_a_797_, 1);
lean_dec_ref_known(v_a_797_, 0);
v_e_x27_800_ = v___y_791_;
v_proof_801_ = v___x_795_;
v_contextDependent_802_ = v_contextDependent_824_;
goto v___jp_799_;
}
else
{
lean_object* v_e_x27_825_; lean_object* v_proof_826_; uint8_t v_contextDependent_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v_e_x27_825_ = lean_ctor_get(v_a_797_, 0);
lean_inc_ref_n(v_e_x27_825_, 2);
v_proof_826_ = lean_ctor_get(v_a_797_, 1);
lean_inc_ref(v_proof_826_);
v_contextDependent_827_ = lean_ctor_get_uint8(v_a_797_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_797_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___x_790_, v___y_791_, v___x_795_, v_e_x27_825_, v_proof_826_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
if (v___y_829_ == 0)
{
v_e_x27_800_ = v_e_x27_825_;
v_proof_801_ = v___y_828_;
v_contextDependent_802_ = v_contextDependent_827_;
goto v___jp_799_;
}
else
{
uint8_t v_tag_830_; 
lean_dec_ref(v_e_x27_825_);
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
v_tag_830_ = 1;
struct lean_results_1 _res = {v___y_828_, v_tag_830_};
return _res;
}
}
v___jp_799_:
{
lean_object* v___y_803_; uint8_t v___y_804_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_x27_800_, v_a_757_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_805_ = l_Lean_Expr_cleanupAnnotations(v___y_803_);
lean_dec(v___y_803_);
v___x_806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_807_ = l_Lean_Expr_isConstOf(v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_809_ = l_Lean_Expr_isConstOf(v___x_805_, v___x_808_);
lean_dec_ref(v___x_805_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; 
lean_dec_ref(v_proof_801_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
lean_inc(v_a_759_);
lean_inc_ref(v_a_758_);
lean_inc(v_a_757_);
lean_inc_ref(v_a_756_);
lean_inc(v_a_755_);
lean_inc_ref(v_a_754_);
lean_inc(v_a_753_);
lean_inc_ref(v_a_752_);
lean_inc(v_a_751_);
v___x_810_ = lean_apply_10(v_fallback_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_810_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_810_);
lean_dec_ref(v___x_810_);
return _res;
}
else
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v_tag_816_; 
lean_dec_ref(v_fallback_750_);
v___x_811_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__12));
v___x_812_ = l_Lean_Expr_constLevels_x21(v_f_744_);
v___x_813_ = l_Lean_mkConst(v___x_811_, v___x_812_);
lean_inc_ref(v_a_748_);
v___x_814_ = l_Lean_mkApp6(v___x_813_, v_00_u03b1_745_, v_c_746_, v_inst_747_, v_a_748_, v_b_749_, v_proof_801_);
v___x_815_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_815_, 0, v_a_748_);
lean_ctor_set(v___x_815_, 1, v___x_814_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*2, v___x_798_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*2 + 1, v_contextDependent_802_);
v_tag_816_ = 0;
struct lean_results_1 _res = {v___x_815_, v_tag_816_};
return _res;
}
}
else
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v_tag_822_; 
lean_dec_ref(v___x_805_);
lean_dec_ref(v_fallback_750_);
v___x_817_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__14));
v___x_818_ = l_Lean_Expr_constLevels_x21(v_f_744_);
v___x_819_ = l_Lean_mkConst(v___x_817_, v___x_818_);
lean_inc_ref(v_b_749_);
v___x_820_ = l_Lean_mkApp6(v___x_819_, v_00_u03b1_745_, v_c_746_, v_inst_747_, v_a_748_, v_b_749_, v_proof_801_);
v___x_821_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_821_, 0, v_b_749_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*2, v___x_798_);
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*2 + 1, v_contextDependent_802_);
v_tag_822_ = 0;
struct lean_results_1 _res = {v___x_821_, v_tag_822_};
return _res;
}
}
else
{
uint8_t v_tag_823_; 
lean_dec_ref(v_proof_801_);
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
v_tag_823_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_823_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_795_);
lean_dec(v___y_791_);
lean_dec_ref(v___x_790_);
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_796_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_796_);
lean_dec_ref(v___x_796_);
return _res;
}
}
else
{
uint8_t v_tag_831_; 
lean_dec_ref(v___x_790_);
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
v_tag_831_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_831_};
return _res;
}
}
else
{
lean_object* v___x_767_; 
lean_inc_ref(v_inst_747_);
v___x_767_ = lean_sym_simp(v_inst_747_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
if (lean_ptr_tag(v___x_767_) == 0)
{
lean_object* v_a_768_; 
v_a_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc(v_a_768_);
lean_dec_ref_known(v___x_767_, 1);
if (lean_obj_tag(v_a_768_) == 0)
{
uint8_t v_contextDependent_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v_contextDependent_769_ = lean_ctor_get_uint8(v_a_768_, 1);
lean_dec_ref_known(v_a_768_, 0);
lean_inc_ref(v_inst_747_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable(v_f_744_, v_00_u03b1_745_, v_c_746_, v_inst_747_, v_a_748_, v_b_749_, v_inst_747_, v_fallback_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
uint8_t v___y_773_; 
if (v_contextDependent_769_ == 0)
{
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
else
{
if (lean_obj_tag(v___y_770_) == 0)
{
uint8_t v_contextDependent_776_; 
v_contextDependent_776_ = lean_ctor_get_uint8(v___y_770_, 1);
v___y_773_ = v_contextDependent_776_;
goto v___jp_772_;
}
else
{
uint8_t v_contextDependent_777_; 
v_contextDependent_777_ = lean_ctor_get_uint8(v___y_770_, sizeof(void*)*2 + 1);
v___y_773_ = v_contextDependent_777_;
goto v___jp_772_;
}
}
v___jp_772_:
{
if (v___y_773_ == 0)
{
lean_object* v___x_774_; uint8_t v_tag_775_; 
v___x_774_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_770_);
v_tag_775_ = 0;
struct lean_results_1 _res = {v___x_774_, v_tag_775_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
}
else
{
lean_object* v_e_x27_778_; uint8_t v_contextDependent_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
v_e_x27_778_ = lean_ctor_get(v_a_768_, 0);
lean_inc_ref(v_e_x27_778_);
v_contextDependent_779_ = lean_ctor_get_uint8(v_a_768_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_768_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable(v_f_744_, v_00_u03b1_745_, v_c_746_, v_inst_747_, v_a_748_, v_b_749_, v_e_x27_778_, v_fallback_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
uint8_t v___y_783_; 
if (v_contextDependent_779_ == 0)
{
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
else
{
if (lean_obj_tag(v___y_780_) == 0)
{
uint8_t v_contextDependent_786_; 
v_contextDependent_786_ = lean_ctor_get_uint8(v___y_780_, 1);
v___y_783_ = v_contextDependent_786_;
goto v___jp_782_;
}
else
{
uint8_t v_contextDependent_787_; 
v_contextDependent_787_ = lean_ctor_get_uint8(v___y_780_, sizeof(void*)*2 + 1);
v___y_783_ = v_contextDependent_787_;
goto v___jp_782_;
}
}
v___jp_782_:
{
if (v___y_783_ == 0)
{
lean_object* v___x_784_; uint8_t v_tag_785_; 
v___x_784_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_780_);
v_tag_785_ = 0;
struct lean_results_1 _res = {v___x_784_, v_tag_785_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_767_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_767_);
lean_dec_ref(v___x_767_);
return _res;
}
}
}
else
{
uint8_t v_tag_832_; 
lean_dec_ref(v_fallback_750_);
lean_dec_ref(v_b_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_c_746_);
lean_dec_ref(v_00_u03b1_745_);
v_tag_832_ = 1;
struct lean_results_1 _res = {v___y_765_, v_tag_832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___boxed(lean_object** _args){
lean_object* v_f_833_ = _args[0];
lean_object* v_00_u03b1_834_ = _args[1];
lean_object* v_c_835_ = _args[2];
lean_object* v_inst_836_ = _args[3];
lean_object* v_a_837_ = _args[4];
lean_object* v_b_838_ = _args[5];
lean_object* v_fallback_839_ = _args[6];
lean_object* v_a_840_ = _args[7];
lean_object* v_a_841_ = _args[8];
lean_object* v_a_842_ = _args[9];
lean_object* v_a_843_ = _args[10];
lean_object* v_a_844_ = _args[11];
lean_object* v_a_845_ = _args[12];
lean_object* v_a_846_ = _args[13];
lean_object* v_a_847_ = _args[14];
lean_object* v_a_848_ = _args[15];
lean_object* v_a_849_ = _args[16];
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable(v_f_833_, v_00_u03b1_834_, v_c_835_, v_inst_836_, v_a_837_, v_b_838_, v_fallback_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
lean_dec_ref(v_a_845_);
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
lean_dec(v_a_840_);
lean_dec_ref(v_f_833_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0(uint8_t v___x_851_, lean_object* v_inst_x27_852_, lean_object* v___x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v___y_860_; lean_object* v___x_865_; uint8_t v_transparency_866_; uint8_t v___x_867_; 
v___x_865_ = l_Lean_Meta_Context_config(v___y_854_);
v_transparency_866_ = lean_ctor_get_uint8(v___x_865_, 9);
lean_dec_ref(v___x_865_);
v___x_867_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_866_, v___x_851_);
if (v___x_867_ == 0)
{
lean_object* v_keyedConfig_868_; uint8_t v_trackZetaDelta_869_; lean_object* v_zetaDeltaSet_870_; lean_object* v_lctx_871_; lean_object* v_localInstances_872_; lean_object* v_defEqCtx_x3f_873_; lean_object* v_synthPendingDepth_874_; lean_object* v_customCanUnfoldPredicate_x3f_875_; uint8_t v_univApprox_876_; uint8_t v_inTypeClassResolution_877_; uint8_t v_cacheInferType_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_887_; 
v_keyedConfig_868_ = lean_ctor_get(v___y_854_, 0);
v_trackZetaDelta_869_ = lean_ctor_get_uint8(v___y_854_, sizeof(void*)*7);
v_zetaDeltaSet_870_ = lean_ctor_get(v___y_854_, 1);
v_lctx_871_ = lean_ctor_get(v___y_854_, 2);
v_localInstances_872_ = lean_ctor_get(v___y_854_, 3);
v_defEqCtx_x3f_873_ = lean_ctor_get(v___y_854_, 4);
v_synthPendingDepth_874_ = lean_ctor_get(v___y_854_, 5);
v_customCanUnfoldPredicate_x3f_875_ = lean_ctor_get(v___y_854_, 6);
v_univApprox_876_ = lean_ctor_get_uint8(v___y_854_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_877_ = lean_ctor_get_uint8(v___y_854_, sizeof(void*)*7 + 2);
v_cacheInferType_878_ = lean_ctor_get_uint8(v___y_854_, sizeof(void*)*7 + 3);
v_isSharedCheck_887_ = !lean_is_exclusive(v___y_854_);
if (v_isSharedCheck_887_ == 0)
{
v___x_880_ = v___y_854_;
v_isShared_881_ = v_isSharedCheck_887_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_875_);
lean_inc(v_synthPendingDepth_874_);
lean_inc(v_defEqCtx_x3f_873_);
lean_inc(v_localInstances_872_);
lean_inc(v_lctx_871_);
lean_inc(v_zetaDeltaSet_870_);
lean_inc(v_keyedConfig_868_);
lean_dec(v___y_854_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_887_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v___x_884_; 
v___x_882_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_851_, v_keyedConfig_868_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 0, v___x_882_);
v___x_884_ = v___x_880_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v_zetaDeltaSet_870_);
lean_ctor_set(v_reuseFailAlloc_886_, 2, v_lctx_871_);
lean_ctor_set(v_reuseFailAlloc_886_, 3, v_localInstances_872_);
lean_ctor_set(v_reuseFailAlloc_886_, 4, v_defEqCtx_x3f_873_);
lean_ctor_set(v_reuseFailAlloc_886_, 5, v_synthPendingDepth_874_);
lean_ctor_set(v_reuseFailAlloc_886_, 6, v_customCanUnfoldPredicate_x3f_875_);
lean_ctor_set_uint8(v_reuseFailAlloc_886_, sizeof(void*)*7, v_trackZetaDelta_869_);
lean_ctor_set_uint8(v_reuseFailAlloc_886_, sizeof(void*)*7 + 1, v_univApprox_876_);
lean_ctor_set_uint8(v_reuseFailAlloc_886_, sizeof(void*)*7 + 2, v_inTypeClassResolution_877_);
lean_ctor_set_uint8(v_reuseFailAlloc_886_, sizeof(void*)*7 + 3, v_cacheInferType_878_);
v___x_884_ = v_reuseFailAlloc_886_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_885_; 
{
struct lean_results_1 _res = l_Lean_Meta_project_x3f(v_inst_x27_852_, v___x_853_, v___x_884_, v___y_855_, v___y_856_, v___y_857_);
v___x_885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_885_, 0, _res.v0);
}
lean_dec_ref(v___x_884_);
v___y_860_ = v___x_885_;
goto v___jp_859_;
}
}
}
else
{
lean_object* v___x_888_; 
{
struct lean_results_1 _res = l_Lean_Meta_project_x3f(v_inst_x27_852_, v___x_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v___x_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_888_, 0, _res.v0);
}
lean_dec_ref(v___y_854_);
v___y_860_ = v___x_888_;
goto v___jp_859_;
}
v___jp_859_:
{
if (lean_ptr_tag(v___y_860_) == 0)
{
lean_object* v_a_861_; uint8_t v_tag_862_; 
v_a_861_ = lean_ctor_get(v___y_860_, 0);
lean_inc(v_a_861_);
lean_dec_ref_known(v___y_860_, 1);
v_tag_862_ = 0;
struct lean_results_1 _res = {v_a_861_, v_tag_862_};
return _res;
}
else
{
lean_object* v_a_863_; uint8_t v_tag_864_; 
v_a_863_ = lean_ctor_get(v___y_860_, 0);
lean_inc(v_a_863_);
lean_dec_ref_known(v___y_860_, 1);
v_tag_864_ = 1;
struct lean_results_1 _res = {v_a_863_, v_tag_864_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0___boxed(lean_object* v___x_889_, lean_object* v_inst_x27_890_, lean_object* v___x_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
uint8_t v___x_14383__boxed_897_; lean_object* v_res_898_; 
v___x_14383__boxed_897_ = lean_unbox(v___x_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0(v___x_14383__boxed_897_, v_inst_x27_890_, v___x_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec(v___x_891_);
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr(lean_object* v_f_909_, lean_object* v_00_u03b1_910_, lean_object* v_c_911_, lean_object* v_inst_912_, lean_object* v_a_913_, lean_object* v_b_914_, lean_object* v_c_x27_915_, lean_object* v_h_916_, lean_object* v_inst_x27_917_, lean_object* v_fallback_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_){
_start:
{
lean_object* v___x_929_; uint8_t v___x_930_; lean_object* v___x_931_; lean_object* v___f_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = 5;
v___x_931_ = lean_box(v___x_930_);
lean_inc_ref(v_inst_x27_917_);
v___f_932_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0___boxed), 8, 3);
lean_closure_set(v___f_932_, 0, v___x_931_);
lean_closure_set(v___f_932_, 1, v_inst_x27_917_);
lean_closure_set(v___f_932_, 2, v___x_929_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_932_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
if (!lean_is_scalar(v___y_933_))
{
lean_object* v_val_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___y_959_; uint8_t v___y_960_; 
v_val_956_ = lean_ctor_get(v___y_933_, 0);
lean_inc(v_val_956_);
lean_dec_ref_known(v___y_933_, 1);
v___x_957_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2);
lean_inc_ref(v_inst_x27_917_);
lean_inc_ref(v_c_x27_915_);
v___x_958_ = l_Lean_mkAppB(v___x_957_, v_c_x27_915_, v_inst_x27_917_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_956_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_961_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_962_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc_n(v___y_959_, 2);
v___x_963_ = l_Lean_mkAppB(v___x_961_, v___x_962_, v___y_959_);
v___x_964_ = lean_sym_simp(v___y_959_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
if (lean_ptr_tag(v___x_964_) == 0)
{
lean_object* v_a_965_; uint8_t v___x_966_; lean_object* v_e_x27_968_; lean_object* v_proof_969_; uint8_t v_contextDependent_970_; 
v_a_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_a_965_);
lean_dec_ref_known(v___x_964_, 1);
v___x_966_ = 0;
if (lean_obj_tag(v_a_965_) == 0)
{
uint8_t v_contextDependent_992_; 
lean_dec_ref(v___x_958_);
v_contextDependent_992_ = lean_ctor_get_uint8(v_a_965_, 1);
lean_dec_ref_known(v_a_965_, 0);
v_e_x27_968_ = v___y_959_;
v_proof_969_ = v___x_963_;
v_contextDependent_970_ = v_contextDependent_992_;
goto v___jp_967_;
}
else
{
lean_object* v_e_x27_993_; lean_object* v_proof_994_; uint8_t v_contextDependent_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
v_e_x27_993_ = lean_ctor_get(v_a_965_, 0);
lean_inc_ref_n(v_e_x27_993_, 2);
v_proof_994_ = lean_ctor_get(v_a_965_, 1);
lean_inc_ref(v_proof_994_);
v_contextDependent_995_ = lean_ctor_get_uint8(v_a_965_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_965_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___x_958_, v___y_959_, v___x_963_, v_e_x27_993_, v_proof_994_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
v_e_x27_968_ = v_e_x27_993_;
v_proof_969_ = v___y_996_;
v_contextDependent_970_ = v_contextDependent_995_;
goto v___jp_967_;
}
else
{
uint8_t v_tag_998_; 
lean_dec_ref(v_e_x27_993_);
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_998_};
return _res;
}
}
v___jp_967_:
{
lean_object* v___y_971_; uint8_t v___y_972_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_x27_968_, v_a_925_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
if (v___y_972_ == 0)
{
lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_973_ = l_Lean_Expr_cleanupAnnotations(v___y_971_);
lean_dec(v___y_971_);
v___x_974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_975_ = l_Lean_Expr_isConstOf(v___x_973_, v___x_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_976_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_977_ = l_Lean_Expr_isConstOf(v___x_973_, v___x_976_);
lean_dec_ref(v___x_973_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; 
lean_dec_ref(v_proof_969_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
lean_inc(v_a_927_);
lean_inc_ref(v_a_926_);
lean_inc(v_a_925_);
lean_inc_ref(v_a_924_);
lean_inc(v_a_923_);
lean_inc_ref(v_a_922_);
lean_inc(v_a_921_);
lean_inc_ref(v_a_920_);
lean_inc(v_a_919_);
v___x_978_ = lean_apply_10(v_fallback_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_978_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_978_);
lean_dec_ref(v___x_978_);
return _res;
}
else
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v_tag_984_; 
lean_dec_ref(v_fallback_918_);
v___x_979_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__1));
v___x_980_ = l_Lean_Expr_constLevels_x21(v_f_909_);
v___x_981_ = l_Lean_mkConst(v___x_979_, v___x_980_);
lean_inc_ref(v_a_913_);
v___x_982_ = l_Lean_mkApp9(v___x_981_, v_00_u03b1_910_, v_c_911_, v_inst_912_, v_a_913_, v_b_914_, v_c_x27_915_, v_h_916_, v_inst_x27_917_, v_proof_969_);
v___x_983_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_983_, 0, v_a_913_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
lean_ctor_set_uint8(v___x_983_, sizeof(void*)*2, v___x_966_);
lean_ctor_set_uint8(v___x_983_, sizeof(void*)*2 + 1, v_contextDependent_970_);
v_tag_984_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_984_};
return _res;
}
}
else
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v_tag_990_; 
lean_dec_ref(v___x_973_);
lean_dec_ref(v_fallback_918_);
v___x_985_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___closed__3));
v___x_986_ = l_Lean_Expr_constLevels_x21(v_f_909_);
v___x_987_ = l_Lean_mkConst(v___x_985_, v___x_986_);
lean_inc_ref(v_b_914_);
v___x_988_ = l_Lean_mkApp9(v___x_987_, v_00_u03b1_910_, v_c_911_, v_inst_912_, v_a_913_, v_b_914_, v_c_x27_915_, v_h_916_, v_inst_x27_917_, v_proof_969_);
v___x_989_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_989_, 0, v_b_914_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
lean_ctor_set_uint8(v___x_989_, sizeof(void*)*2, v___x_966_);
lean_ctor_set_uint8(v___x_989_, sizeof(void*)*2 + 1, v_contextDependent_970_);
v_tag_990_ = 0;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
}
else
{
uint8_t v_tag_991_; 
lean_dec_ref(v_proof_969_);
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v___y_971_, v_tag_991_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_963_);
lean_dec(v___y_959_);
lean_dec_ref(v___x_958_);
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_964_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_964_);
lean_dec_ref(v___x_964_);
return _res;
}
}
else
{
uint8_t v_tag_999_; 
lean_dec_ref(v___x_958_);
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v___y_959_, v_tag_999_};
return _res;
}
}
else
{
lean_object* v___x_935_; 
lean_inc_ref(v_inst_x27_917_);
v___x_935_ = lean_sym_simp(v_inst_x27_917_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
if (lean_ptr_tag(v___x_935_) == 0)
{
lean_object* v_a_936_; 
v_a_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_935_, 1);
if (lean_obj_tag(v_a_936_) == 0)
{
uint8_t v_contextDependent_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
v_contextDependent_937_ = lean_ctor_get_uint8(v_a_936_, 1);
lean_dec_ref_known(v_a_936_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr(v_f_909_, v_00_u03b1_910_, v_c_911_, v_inst_912_, v_a_913_, v_b_914_, v_c_x27_915_, v_h_916_, v_inst_x27_917_, v_fallback_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
uint8_t v___y_941_; 
if (v_contextDependent_937_ == 0)
{
struct lean_results_1 _res = {v___y_938_, v___y_939_};
return _res;
}
else
{
if (lean_obj_tag(v___y_938_) == 0)
{
uint8_t v_contextDependent_944_; 
v_contextDependent_944_ = lean_ctor_get_uint8(v___y_938_, 1);
v___y_941_ = v_contextDependent_944_;
goto v___jp_940_;
}
else
{
uint8_t v_contextDependent_945_; 
v_contextDependent_945_ = lean_ctor_get_uint8(v___y_938_, sizeof(void*)*2 + 1);
v___y_941_ = v_contextDependent_945_;
goto v___jp_940_;
}
}
v___jp_940_:
{
if (v___y_941_ == 0)
{
lean_object* v___x_942_; uint8_t v_tag_943_; 
v___x_942_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_938_);
v_tag_943_ = 0;
struct lean_results_1 _res = {v___x_942_, v_tag_943_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_938_, v___y_939_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_938_, v___y_939_};
return _res;
}
}
else
{
lean_object* v_e_x27_946_; uint8_t v_contextDependent_947_; lean_object* v___y_948_; uint8_t v___y_949_; 
lean_dec_ref(v_inst_x27_917_);
v_e_x27_946_ = lean_ctor_get(v_a_936_, 0);
lean_inc_ref(v_e_x27_946_);
v_contextDependent_947_ = lean_ctor_get_uint8(v_a_936_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_936_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidableCongr(v_f_909_, v_00_u03b1_910_, v_c_911_, v_inst_912_, v_a_913_, v_b_914_, v_c_x27_915_, v_h_916_, v_e_x27_946_, v_fallback_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
uint8_t v___y_951_; 
if (v_contextDependent_947_ == 0)
{
struct lean_results_1 _res = {v___y_948_, v___y_949_};
return _res;
}
else
{
if (lean_obj_tag(v___y_948_) == 0)
{
uint8_t v_contextDependent_954_; 
v_contextDependent_954_ = lean_ctor_get_uint8(v___y_948_, 1);
v___y_951_ = v_contextDependent_954_;
goto v___jp_950_;
}
else
{
uint8_t v_contextDependent_955_; 
v_contextDependent_955_ = lean_ctor_get_uint8(v___y_948_, sizeof(void*)*2 + 1);
v___y_951_ = v_contextDependent_955_;
goto v___jp_950_;
}
}
v___jp_950_:
{
if (v___y_951_ == 0)
{
lean_object* v___x_952_; uint8_t v_tag_953_; 
v___x_952_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_948_);
v_tag_953_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_953_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_948_, v___y_949_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_948_, v___y_949_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_935_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_935_);
lean_dec_ref(v___x_935_);
return _res;
}
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec_ref(v_fallback_918_);
lean_dec_ref(v_inst_x27_917_);
lean_dec_ref(v_h_916_);
lean_dec_ref(v_c_x27_915_);
lean_dec_ref(v_b_914_);
lean_dec_ref(v_a_913_);
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_c_911_);
lean_dec_ref(v_00_u03b1_910_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_1000_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___boxed(lean_object** _args){
lean_object* v_f_1001_ = _args[0];
lean_object* v_00_u03b1_1002_ = _args[1];
lean_object* v_c_1003_ = _args[2];
lean_object* v_inst_1004_ = _args[3];
lean_object* v_a_1005_ = _args[4];
lean_object* v_b_1006_ = _args[5];
lean_object* v_c_x27_1007_ = _args[6];
lean_object* v_h_1008_ = _args[7];
lean_object* v_inst_x27_1009_ = _args[8];
lean_object* v_fallback_1010_ = _args[9];
lean_object* v_a_1011_ = _args[10];
lean_object* v_a_1012_ = _args[11];
lean_object* v_a_1013_ = _args[12];
lean_object* v_a_1014_ = _args[13];
lean_object* v_a_1015_ = _args[14];
lean_object* v_a_1016_ = _args[15];
lean_object* v_a_1017_ = _args[16];
lean_object* v_a_1018_ = _args[17];
lean_object* v_a_1019_ = _args[18];
lean_object* v_a_1020_ = _args[19];
_start:
{
lean_object* v_res_1021_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr(v_f_1001_, v_00_u03b1_1002_, v_c_1003_, v_inst_1004_, v_a_1005_, v_b_1006_, v_c_x27_1007_, v_h_1008_, v_inst_x27_1009_, v_fallback_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec(v_a_1019_);
lean_dec_ref(v_a_1018_);
lean_dec(v_a_1017_);
lean_dec_ref(v_a_1016_);
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
lean_dec(v_a_1011_);
lean_dec_ref(v_f_1001_);
return v_res_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0(lean_object* v___x_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
uint8_t v_tag_1033_; 
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___x_1022_, v_tag_1033_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed(lean_object* v___x_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
lean_object* v_res_1045_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0(v___x_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(lean_object* v_f_1046_, lean_object* v_a_u2081_1047_, lean_object* v_a_u2082_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v___y_1056_; uint8_t v___y_1057_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v_f_1046_, v_a_u2081_1047_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v___y_1056_, v_a_u2082_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
}
else
{
lean_dec_ref(v_a_u2082_1048_);
struct lean_results_1 _res = {v___y_1056_, v___y_1057_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_1060_, lean_object* v_a_u2081_1061_, lean_object* v_a_u2082_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(v_f_1060_, v_a_u2081_1061_, v_a_u2082_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0(lean_object* v_f_1071_, lean_object* v_a_u2081_1072_, lean_object* v_a_u2082_1073_, lean_object* v_a_u2083_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v___y_1085_; uint8_t v___y_1086_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(v_f_1071_, v_a_u2081_1072_, v_a_u2082_1073_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v___y_1085_, v_a_u2083_1074_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
}
else
{
lean_dec_ref(v_a_u2083_1074_);
struct lean_results_1 _res = {v___y_1085_, v___y_1086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0___boxed(lean_object* v_f_1089_, lean_object* v_a_u2081_1090_, lean_object* v_a_u2082_1091_, lean_object* v_a_u2083_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0(v_f_1089_, v_a_u2081_1090_, v_a_u2082_1091_, v_a_u2083_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v_res_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1103_, 0, _res.v0);
}
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0(lean_object* v_f_1104_, lean_object* v_a_u2081_1105_, lean_object* v_a_u2082_1106_, lean_object* v_a_u2083_1107_, lean_object* v_a_u2084_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v___y_1119_; uint8_t v___y_1120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0(v_f_1104_, v_a_u2081_1105_, v_a_u2082_1106_, v_a_u2083_1107_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance_spec__1_spec__1_spec__2___redArg(v___y_1119_, v_a_u2084_1108_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
}
else
{
lean_dec_ref(v_a_u2084_1108_);
struct lean_results_1 _res = {v___y_1119_, v___y_1120_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0___boxed(lean_object* v_f_1123_, lean_object* v_a_u2081_1124_, lean_object* v_a_u2082_1125_, lean_object* v_a_u2083_1126_, lean_object* v_a_u2084_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0(v_f_1123_, v_a_u2081_1124_, v_a_u2082_1125_, v_a_u2083_1126_, v_a_u2084_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v___y_1128_);
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2(lean_object* v___x_1144_, lean_object* v_e_x27_1145_, lean_object* v_snd_1146_, lean_object* v_arg_1147_, lean_object* v_arg_1148_, lean_object* v_e_1149_, lean_object* v_proof_1150_, uint8_t v___x_1151_, uint8_t v_contextDependent_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v___y_1163_; uint8_t v___y_1164_; 
lean_inc_ref(v_snd_1146_);
lean_inc_ref(v_e_x27_1145_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0(v___x_1144_, v_e_x27_1145_, v_snd_1146_, v_arg_1147_, v_arg_1148_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_);
v___y_1163_ = _res.v0;
v___y_1164_ = _res.v1;
}
if (v___y_1164_ == 0)
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v_tag_1169_; 
v___x_1165_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___closed__1));
v___x_1166_ = l_Lean_Expr_replaceFn(v_e_1149_, v___x_1165_);
v___x_1167_ = l_Lean_mkApp3(v___x_1166_, v_e_x27_1145_, v_snd_1146_, v_proof_1150_);
v___x_1168_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1168_, 0, v___y_1163_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
lean_ctor_set_uint8(v___x_1168_, sizeof(void*)*2, v___x_1151_);
lean_ctor_set_uint8(v___x_1168_, sizeof(void*)*2 + 1, v_contextDependent_1152_);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
else
{
uint8_t v_tag_1170_; 
lean_dec_ref(v_proof_1150_);
lean_dec_ref(v_e_1149_);
lean_dec_ref(v_snd_1146_);
lean_dec_ref(v_e_x27_1145_);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1163_, v_tag_1170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___boxed(lean_object** _args){
lean_object* v___x_1171_ = _args[0];
lean_object* v_e_x27_1172_ = _args[1];
lean_object* v_snd_1173_ = _args[2];
lean_object* v_arg_1174_ = _args[3];
lean_object* v_arg_1175_ = _args[4];
lean_object* v_e_1176_ = _args[5];
lean_object* v_proof_1177_ = _args[6];
lean_object* v___x_1178_ = _args[7];
lean_object* v_contextDependent_1179_ = _args[8];
lean_object* v___y_1180_ = _args[9];
lean_object* v___y_1181_ = _args[10];
lean_object* v___y_1182_ = _args[11];
lean_object* v___y_1183_ = _args[12];
lean_object* v___y_1184_ = _args[13];
lean_object* v___y_1185_ = _args[14];
lean_object* v___y_1186_ = _args[15];
lean_object* v___y_1187_ = _args[16];
lean_object* v___y_1188_ = _args[17];
lean_object* v___y_1189_ = _args[18];
_start:
{
uint8_t v___x_12839__boxed_1190_; uint8_t v_contextDependent_12840__boxed_1191_; lean_object* v_res_1192_; 
v___x_12839__boxed_1190_ = lean_unbox(v___x_1178_);
v_contextDependent_12840__boxed_1191_ = lean_unbox(v_contextDependent_1179_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2(v___x_1171_, v_e_x27_1172_, v_snd_1173_, v_arg_1174_, v_arg_1175_, v_e_1176_, v_proof_1177_, v___x_12839__boxed_1190_, v_contextDependent_12840__boxed_1191_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1(uint8_t v___x_1206_, lean_object* v_e_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1221_ = l_Lean_Expr_cleanupAnnotations(v_e_1207_);
v___x_1222_ = l_Lean_Expr_isApp(v___x_1221_);
if (v___x_1222_ == 0)
{
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v___x_1223_; uint8_t v___x_1224_; 
v___x_1223_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1221_);
v___x_1224_ = l_Lean_Expr_isApp(v___x_1223_);
if (v___x_1224_ == 0)
{
lean_dec_ref(v___x_1223_);
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1223_);
v___x_1226_ = l_Lean_Expr_isApp(v___x_1225_);
if (v___x_1226_ == 0)
{
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___x_1223_);
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1225_);
v___x_1228_ = l_Lean_Expr_isApp(v___x_1227_);
if (v___x_1228_ == 0)
{
lean_dec_ref(v___x_1227_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___x_1223_);
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v___x_1229_; uint8_t v___x_1230_; 
v___x_1229_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1227_);
v___x_1230_ = l_Lean_Expr_isApp(v___x_1229_);
if (v___x_1230_ == 0)
{
lean_dec_ref(v___x_1229_);
lean_dec_ref(v___x_1227_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___x_1223_);
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1231_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1229_);
v___x_1232_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__1));
v___x_1233_ = l_Lean_Expr_isConstOf(v___x_1231_, v___x_1232_);
if (v___x_1233_ == 0)
{
lean_dec_ref(v___x_1231_);
lean_dec_ref(v___x_1229_);
lean_dec_ref(v___x_1227_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___x_1223_);
lean_dec_ref(v___x_1221_);
lean_dec_ref(v_e_1207_);
goto v___jp_1218_;
}
else
{
lean_object* v_arg_1234_; lean_object* v_arg_1235_; lean_object* v_arg_1236_; lean_object* v_arg_1237_; lean_object* v_arg_1238_; lean_object* v___x_1239_; 
v_arg_1234_ = lean_ctor_get(v___x_1221_, 1);
lean_inc_ref(v_arg_1234_);
lean_dec_ref(v___x_1221_);
v_arg_1235_ = lean_ctor_get(v___x_1223_, 1);
lean_inc_ref(v_arg_1235_);
lean_dec_ref(v___x_1223_);
v_arg_1236_ = lean_ctor_get(v___x_1225_, 1);
lean_inc_ref(v_arg_1236_);
lean_dec_ref(v___x_1225_);
v_arg_1237_ = lean_ctor_get(v___x_1227_, 1);
lean_inc_ref_n(v_arg_1237_, 2);
lean_dec_ref(v___x_1227_);
v_arg_1238_ = lean_ctor_get(v___x_1229_, 1);
lean_inc_ref(v_arg_1238_);
lean_dec_ref(v___x_1229_);
v___x_1239_ = lean_sym_simp(v_arg_1237_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
if (lean_ptr_tag(v___x_1239_) == 0)
{
lean_object* v_a_1240_; 
v_a_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_a_1240_);
lean_dec_ref_known(v___x_1239_, 1);
if (lean_obj_tag(v_a_1240_) == 0)
{
uint8_t v_contextDependent_1241_; lean_object* v___y_1242_; uint8_t v___y_1243_; 
lean_dec_ref(v_e_1207_);
v_contextDependent_1241_ = lean_ctor_get_uint8(v_a_1240_, 1);
lean_dec_ref_known(v_a_1240_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_1237_, v___y_1211_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
if (v___y_1243_ == 0)
{
uint8_t v___x_1244_; 
v___x_1244_ = lean_unbox(v___y_1242_);
if (v___x_1244_ == 0)
{
lean_object* v___y_1245_; uint8_t v___y_1246_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_arg_1237_, v___y_1211_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
if (v___y_1246_ == 0)
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_unbox(v___y_1245_);
lean_dec(v___y_1245_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; lean_object* v___f_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
lean_dec(v___y_1242_);
v___x_1248_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_1233_, v_contextDependent_1241_);
v___f_1249_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_1249_, 0, v___x_1248_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable(v___x_1231_, v_arg_1238_, v_arg_1237_, v_arg_1236_, v_arg_1235_, v_arg_1234_, v___f_1249_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
lean_dec_ref(v___x_1231_);
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
else
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; uint8_t v_tag_1258_; 
lean_dec_ref(v_arg_1237_);
v___x_1252_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__2));
v___x_1253_ = l_Lean_Expr_constLevels_x21(v___x_1231_);
lean_dec_ref(v___x_1231_);
v___x_1254_ = l_Lean_mkConst(v___x_1252_, v___x_1253_);
lean_inc_ref(v_arg_1234_);
v___x_1255_ = l_Lean_mkApp4(v___x_1254_, v_arg_1238_, v_arg_1236_, v_arg_1235_, v_arg_1234_);
v___x_1256_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1256_, 0, v_arg_1234_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v___x_1257_ = lean_unbox(v___y_1242_);
lean_dec(v___y_1242_);
lean_ctor_set_uint8(v___x_1256_, sizeof(void*)*2, v___x_1257_);
lean_ctor_set_uint8(v___x_1256_, sizeof(void*)*2 + 1, v_contextDependent_1241_);
v_tag_1258_ = 0;
struct lean_results_1 _res = {v___x_1256_, v_tag_1258_};
return _res;
}
}
else
{
uint8_t v_tag_1259_; 
lean_dec(v___y_1242_);
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
v_tag_1259_ = 1;
struct lean_results_1 _res = {v___y_1245_, v_tag_1259_};
return _res;
}
}
else
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v_tag_1265_; 
lean_dec(v___y_1242_);
lean_dec_ref(v_arg_1237_);
v___x_1260_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__3));
v___x_1261_ = l_Lean_Expr_constLevels_x21(v___x_1231_);
lean_dec_ref(v___x_1231_);
v___x_1262_ = l_Lean_mkConst(v___x_1260_, v___x_1261_);
lean_inc_ref(v_arg_1235_);
v___x_1263_ = l_Lean_mkApp4(v___x_1262_, v_arg_1238_, v_arg_1236_, v_arg_1235_, v_arg_1234_);
v___x_1264_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1264_, 0, v_arg_1235_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*2, v___x_1206_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*2 + 1, v_contextDependent_1241_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
}
else
{
uint8_t v_tag_1266_; 
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___y_1242_, v_tag_1266_};
return _res;
}
}
else
{
lean_object* v_e_x27_1267_; lean_object* v_proof_1268_; uint8_t v_contextDependent_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1316_; 
v_e_x27_1267_ = lean_ctor_get(v_a_1240_, 0);
v_proof_1268_ = lean_ctor_get(v_a_1240_, 1);
v_contextDependent_1269_ = lean_ctor_get_uint8(v_a_1240_, sizeof(void*)*2 + 1);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_a_1240_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1271_ = v_a_1240_;
v_isShared_1272_ = v_isSharedCheck_1316_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_proof_1268_);
lean_inc(v_e_x27_1267_);
lean_dec(v_a_1240_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1316_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___y_1273_; uint8_t v___y_1274_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_1267_, v___y_1211_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
uint8_t v___x_1275_; 
v___x_1275_ = lean_unbox(v___y_1273_);
if (v___x_1275_ == 0)
{
lean_object* v___y_1276_; uint8_t v___y_1277_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_x27_1267_, v___y_1211_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
lean_dec_ref(v_e_x27_1267_);
if (v___y_1277_ == 0)
{
uint8_t v___x_1278_; 
v___x_1278_ = lean_unbox(v___y_1276_);
lean_dec(v___y_1276_);
if (v___x_1278_ == 0)
{
lean_object* v___y_1279_; uint8_t v___y_1280_; 
lean_dec(v___y_1273_);
lean_del_object(v___x_1271_);
lean_dec_ref(v_proof_1268_);
lean_inc_ref(v_arg_1236_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(v_arg_1236_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1279_ = _res.v0;
v___y_1280_ = _res.v1;
}
if (v___y_1280_ == 0)
{
lean_object* v_fst_1281_; 
v_fst_1281_ = lean_ctor_get(v___y_1279_, 0);
lean_inc(v_fst_1281_);
if (lean_obj_tag(v_fst_1281_) == 0)
{
uint8_t v_contextDependent_1282_; lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
lean_dec(v___y_1279_);
lean_dec_ref(v_e_1207_);
v_contextDependent_1282_ = lean_ctor_get_uint8(v_fst_1281_, 1);
lean_dec_ref_known(v_fst_1281_, 0);
v___x_1283_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_1233_, v_contextDependent_1282_);
v___f_1284_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_1284_, 0, v___x_1283_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable(v___x_1231_, v_arg_1238_, v_arg_1237_, v_arg_1236_, v_arg_1235_, v_arg_1234_, v___f_1284_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
lean_dec_ref(v___x_1231_);
struct lean_results_1 _res = {v___y_1285_, v___y_1286_};
return _res;
}
else
{
lean_object* v_snd_1287_; lean_object* v_e_x27_1288_; lean_object* v_proof_1289_; uint8_t v_contextDependent_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___f_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v_snd_1287_ = lean_ctor_get(v___y_1279_, 1);
lean_inc_n(v_snd_1287_, 2);
lean_dec(v___y_1279_);
v_e_x27_1288_ = lean_ctor_get(v_fst_1281_, 0);
lean_inc_ref_n(v_e_x27_1288_, 2);
v_proof_1289_ = lean_ctor_get(v_fst_1281_, 1);
lean_inc_ref_n(v_proof_1289_, 2);
v_contextDependent_1290_ = lean_ctor_get_uint8(v_fst_1281_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_1281_, 2);
v___x_1291_ = lean_unsigned_to_nat(4u);
v___x_1292_ = l_Lean_Expr_getBoundedAppFn(v___x_1291_, v_e_1207_);
v___x_1293_ = lean_box(v___x_1233_);
v___x_1294_ = lean_box(v_contextDependent_1290_);
lean_inc_ref(v_arg_1234_);
lean_inc_ref(v_arg_1235_);
v___f_1295_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__2___boxed), 19, 9);
lean_closure_set(v___f_1295_, 0, v___x_1292_);
lean_closure_set(v___f_1295_, 1, v_e_x27_1288_);
lean_closure_set(v___f_1295_, 2, v_snd_1287_);
lean_closure_set(v___f_1295_, 3, v_arg_1235_);
lean_closure_set(v___f_1295_, 4, v_arg_1234_);
lean_closure_set(v___f_1295_, 5, v_e_1207_);
lean_closure_set(v___f_1295_, 6, v_proof_1289_);
lean_closure_set(v___f_1295_, 7, v___x_1293_);
lean_closure_set(v___f_1295_, 8, v___x_1294_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr(v___x_1231_, v_arg_1238_, v_arg_1237_, v_arg_1236_, v_arg_1235_, v_arg_1234_, v_e_x27_1288_, v_proof_1289_, v_snd_1287_, v___f_1295_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
lean_dec_ref(v___x_1231_);
struct lean_results_1 _res = {v___y_1296_, v___y_1297_};
return _res;
}
}
else
{
uint8_t v_tag_1298_; 
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
lean_dec_ref(v_e_1207_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1279_, v_tag_1298_};
return _res;
}
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1303_; 
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v___x_1231_);
v___x_1299_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__5));
v___x_1300_ = l_Lean_Expr_replaceFn(v_e_1207_, v___x_1299_);
v___x_1301_ = l_Lean_Expr_app___override(v___x_1300_, v_proof_1268_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 1, v___x_1301_);
lean_ctor_set(v___x_1271_, 0, v_arg_1234_);
v___x_1303_ = v___x_1271_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v_arg_1234_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v___x_1301_);
v___x_1303_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
uint8_t v___x_1304_; uint8_t v_tag_1305_; 
v___x_1304_ = lean_unbox(v___y_1273_);
lean_dec(v___y_1273_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*2, v___x_1304_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*2 + 1, v_contextDependent_1269_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v___x_1303_, v_tag_1305_};
return _res;
}
}
}
else
{
uint8_t v_tag_1307_; 
lean_dec(v___y_1273_);
lean_del_object(v___x_1271_);
lean_dec_ref(v_proof_1268_);
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
lean_dec_ref(v_e_1207_);
v_tag_1307_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1307_};
return _res;
}
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1312_; 
lean_dec(v___y_1273_);
lean_dec_ref(v_e_x27_1267_);
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
v___x_1308_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___closed__7));
v___x_1309_ = l_Lean_Expr_replaceFn(v_e_1207_, v___x_1308_);
v___x_1310_ = l_Lean_Expr_app___override(v___x_1309_, v_proof_1268_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 1, v___x_1310_);
lean_ctor_set(v___x_1271_, 0, v_arg_1235_);
v___x_1312_ = v___x_1271_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_arg_1235_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v___x_1310_);
lean_ctor_set_uint8(v_reuseFailAlloc_1314_, sizeof(void*)*2 + 1, v_contextDependent_1269_);
v___x_1312_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
uint8_t v_tag_1313_; 
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*2, v___x_1206_);
v_tag_1313_ = 0;
struct lean_results_1 _res = {v___x_1312_, v_tag_1313_};
return _res;
}
}
}
else
{
uint8_t v_tag_1315_; 
lean_del_object(v___x_1271_);
lean_dec_ref(v_proof_1268_);
lean_dec_ref(v_e_x27_1267_);
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
lean_dec_ref(v_e_1207_);
v_tag_1315_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1315_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_1238_);
lean_dec_ref(v_arg_1237_);
lean_dec_ref(v_arg_1236_);
lean_dec_ref(v_arg_1235_);
lean_dec_ref(v_arg_1234_);
lean_dec_ref(v___x_1231_);
lean_dec_ref(v_e_1207_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1239_);
lean_dec_ref(v___x_1239_);
return _res;
}
}
}
}
}
}
}
v___jp_1218_:
{
lean_object* v___x_1219_; uint8_t v_tag_1220_; 
v___x_1219_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1219_, 0, v___x_1206_);
lean_ctor_set_uint8(v___x_1219_, 1, v___x_1206_);
v_tag_1220_ = 0;
struct lean_results_1 _res = {v___x_1219_, v_tag_1220_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___boxed(lean_object* v___x_1317_, lean_object* v_e_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
uint8_t v___x_12962__boxed_1329_; lean_object* v_res_1330_; 
v___x_12962__boxed_1329_ = lean_unbox(v___x_1317_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1(v___x_12962__boxed_1329_, v_e_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
v_res_1330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1330_, 0, _res.v0);
}
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
return v_res_1330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv(lean_object* v_e_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_){
_start:
{
lean_object* v_numArgs_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; 
v_numArgs_1342_ = l_Lean_Expr_getAppNumArgs(v_e_1331_);
v___x_1343_ = lean_unsigned_to_nat(5u);
v___x_1344_ = lean_nat_dec_lt(v_numArgs_1342_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___f_1346_; lean_object* v___x_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v___x_1345_ = lean_box(v___x_1344_);
v___f_1346_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__1___boxed), 12, 1);
lean_closure_set(v___f_1346_, 0, v___x_1345_);
v___x_1347_ = lean_nat_sub(v_numArgs_1342_, v___x_1343_);
lean_dec(v_numArgs_1342_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_1331_, v___x_1347_, v___f_1346_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
lean_dec(v___x_1347_);
struct lean_results_1 _res = {v___y_1348_, v___y_1349_};
return _res;
}
else
{
uint8_t v___x_1350_; lean_object* v___x_1351_; uint8_t v_tag_1352_; 
lean_dec(v_numArgs_1342_);
lean_dec_ref(v_e_1331_);
v___x_1350_ = 0;
v___x_1351_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1351_, 0, v___x_1344_);
lean_ctor_set_uint8(v___x_1351_, 1, v___x_1350_);
v_tag_1352_ = 0;
struct lean_results_1 _res = {v___x_1351_, v_tag_1352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___boxed(lean_object* v_e_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v_res_1364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv(v_e_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_);
v_res_1364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1364_, 0, _res.v0);
}
lean_dec(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec(v_a_1360_);
lean_dec_ref(v_a_1359_);
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
lean_dec(v_a_1356_);
lean_dec_ref(v_a_1355_);
lean_dec(v_a_1354_);
return v_res_1364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1(lean_object* v_f_1365_, lean_object* v_a_u2081_1366_, lean_object* v_a_u2082_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(v_f_1365_, v_a_u2081_1366_, v_a_u2082_1367_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___boxed(lean_object* v_f_1380_, lean_object* v_a_u2081_1381_, lean_object* v_a_u2082_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
lean_object* v_res_1393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1(v_f_1380_, v_a_u2081_1381_, v_a_u2082_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
v_res_1393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1393_, 0, _res.v0);
}
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
return v_res_1393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_(){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1451_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__18_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_));
v___x_1452_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__20_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_));
v___x_1453_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(v___x_1451_, v___x_1452_, v___x_1453_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17____boxed(lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_();
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19_(){
_start:
{
lean_object* v___x_1459_; uint8_t v___x_1460_; lean_object* v___x_1461_; 
v___x_1459_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26___closed__18_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17_));
v___x_1460_ = 0;
v___x_1461_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(v___x_1459_, v___x_1460_, v___x_1461_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19____boxed(lean_object* v_a_1464_){
_start:
{
lean_object* v_res_1465_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19_();
v_res_1465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1465_, 0, _res.v0);
}
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable(lean_object* v_f_1476_, lean_object* v_00_u03b1_1477_, lean_object* v_c_1478_, lean_object* v_inst_1479_, lean_object* v_a_1480_, lean_object* v_b_1481_, lean_object* v_instToMatch_1482_, lean_object* v_fallback_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v___y_1494_; uint8_t v___y_1495_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_instToMatch_1482_, v_a_1490_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
if (v___y_1495_ == 0)
{
lean_object* v___x_1496_; uint8_t v___x_1497_; 
v___x_1496_ = l_Lean_Expr_cleanupAnnotations(v___y_1494_);
lean_dec(v___y_1494_);
v___x_1497_ = l_Lean_Expr_isApp(v___x_1496_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1498_; 
lean_dec_ref(v___x_1496_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
lean_inc(v_a_1490_);
lean_inc_ref(v_a_1489_);
lean_inc(v_a_1488_);
lean_inc_ref(v_a_1487_);
lean_inc(v_a_1486_);
lean_inc_ref(v_a_1485_);
lean_inc(v_a_1484_);
v___x_1498_ = lean_apply_10(v_fallback_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1498_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1498_);
lean_dec_ref(v___x_1498_);
return _res;
}
else
{
lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1499_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1496_);
v___x_1500_ = l_Lean_Expr_isApp(v___x_1499_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_dec_ref(v___x_1499_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
lean_inc(v_a_1490_);
lean_inc_ref(v_a_1489_);
lean_inc(v_a_1488_);
lean_inc_ref(v_a_1487_);
lean_inc(v_a_1486_);
lean_inc_ref(v_a_1485_);
lean_inc(v_a_1484_);
v___x_1501_ = lean_apply_10(v_fallback_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1501_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1501_);
lean_dec_ref(v___x_1501_);
return _res;
}
else
{
lean_object* v___x_1502_; uint8_t v___x_1503_; 
v___x_1502_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1499_);
v___x_1503_ = l_Lean_Expr_isApp(v___x_1502_);
if (v___x_1503_ == 0)
{
lean_object* v___x_1504_; 
lean_dec_ref(v___x_1502_);
lean_dec_ref(v___x_1499_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
lean_inc(v_a_1490_);
lean_inc_ref(v_a_1489_);
lean_inc(v_a_1488_);
lean_inc_ref(v_a_1487_);
lean_inc(v_a_1486_);
lean_inc_ref(v_a_1485_);
lean_inc(v_a_1484_);
v___x_1504_ = lean_apply_10(v_fallback_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1504_);
lean_dec_ref(v___x_1504_);
return _res;
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; 
v___x_1505_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1502_);
lean_dec_ref(v___x_1502_);
v___x_1506_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_1507_ = l_Lean_Expr_isConstOf(v___x_1505_, v___x_1506_);
lean_dec_ref(v___x_1505_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
lean_dec_ref(v___x_1499_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
lean_inc(v_a_1490_);
lean_inc_ref(v_a_1489_);
lean_inc(v_a_1488_);
lean_inc_ref(v_a_1487_);
lean_inc(v_a_1486_);
lean_inc_ref(v_a_1485_);
lean_inc(v_a_1484_);
v___x_1508_ = lean_apply_10(v_fallback_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1508_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1508_);
lean_dec_ref(v___x_1508_);
return _res;
}
else
{
lean_object* v_arg_1509_; lean_object* v_arg_1510_; lean_object* v___y_1511_; uint8_t v___y_1512_; 
v_arg_1509_ = lean_ctor_get(v___x_1496_, 1);
lean_inc_ref(v_arg_1509_);
lean_dec_ref(v___x_1496_);
v_arg_1510_ = lean_ctor_get(v___x_1499_, 1);
lean_inc_ref(v_arg_1510_);
lean_dec_ref(v___x_1499_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1510_, v_a_1490_);
v___y_1511_ = _res.v0;
v___y_1512_ = _res.v1;
}
if (v___y_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1514_; uint8_t v___x_1515_; 
v___x_1513_ = l_Lean_Expr_cleanupAnnotations(v___y_1511_);
lean_dec(v___y_1511_);
v___x_1514_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_1515_ = l_Lean_Expr_isConstOf(v___x_1513_, v___x_1514_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1516_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_1517_ = l_Lean_Expr_isConstOf(v___x_1513_, v___x_1516_);
lean_dec_ref(v___x_1513_);
if (v___x_1517_ == 0)
{
lean_object* v___x_1518_; 
lean_dec_ref(v_arg_1509_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
lean_inc(v_a_1490_);
lean_inc_ref(v_a_1489_);
lean_inc(v_a_1488_);
lean_inc_ref(v_a_1487_);
lean_inc(v_a_1486_);
lean_inc_ref(v_a_1485_);
lean_inc(v_a_1484_);
v___x_1518_ = lean_apply_10(v_fallback_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1518_);
lean_dec_ref(v___x_1518_);
return _res;
}
else
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
lean_dec_ref(v_fallback_1483_);
v___x_1519_ = lean_unsigned_to_nat(1u);
v___x_1520_ = lean_mk_empty_array_with_capacity(v___x_1519_);
lean_inc_ref(v_arg_1509_);
v___x_1521_ = lean_array_push(v___x_1520_, v_arg_1509_);
lean_inc_ref(v_a_1480_);
v___x_1522_ = l_Lean_Expr_betaRev(v_a_1480_, v___x_1521_, v___x_1515_, v___x_1515_);
lean_dec_ref(v___x_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1522_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
if (v___y_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v_tag_1530_; 
v___x_1525_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1));
v___x_1526_ = l_Lean_Expr_constLevels_x21(v_f_1476_);
v___x_1527_ = l_Lean_mkConst(v___x_1525_, v___x_1526_);
v___x_1528_ = l_Lean_mkApp6(v___x_1527_, v_00_u03b1_1477_, v_c_1478_, v_inst_1479_, v_a_1480_, v_b_1481_, v_arg_1509_);
v___x_1529_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1529_, 0, v___y_1523_);
lean_ctor_set(v___x_1529_, 1, v___x_1528_);
lean_ctor_set_uint8(v___x_1529_, sizeof(void*)*2, v___x_1515_);
lean_ctor_set_uint8(v___x_1529_, sizeof(void*)*2 + 1, v___x_1515_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v___x_1529_, v_tag_1530_};
return _res;
}
else
{
uint8_t v_tag_1531_; 
lean_dec_ref(v_arg_1509_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
v_tag_1531_ = 1;
struct lean_results_1 _res = {v___y_1523_, v_tag_1531_};
return _res;
}
}
}
else
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; lean_object* v___x_1536_; lean_object* v___y_1537_; uint8_t v___y_1538_; 
lean_dec_ref(v___x_1513_);
lean_dec_ref(v_fallback_1483_);
v___x_1532_ = lean_unsigned_to_nat(1u);
v___x_1533_ = lean_mk_empty_array_with_capacity(v___x_1532_);
lean_inc_ref(v_arg_1509_);
v___x_1534_ = lean_array_push(v___x_1533_, v_arg_1509_);
v___x_1535_ = 0;
lean_inc_ref(v_b_1481_);
v___x_1536_ = l_Lean_Expr_betaRev(v_b_1481_, v___x_1534_, v___x_1535_, v___x_1535_);
lean_dec_ref(v___x_1534_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1536_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v___y_1537_ = _res.v0;
v___y_1538_ = _res.v1;
}
if (v___y_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; uint8_t v_tag_1544_; 
v___x_1539_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3));
v___x_1540_ = l_Lean_Expr_constLevels_x21(v_f_1476_);
v___x_1541_ = l_Lean_mkConst(v___x_1539_, v___x_1540_);
v___x_1542_ = l_Lean_mkApp6(v___x_1541_, v_00_u03b1_1477_, v_c_1478_, v_inst_1479_, v_a_1480_, v_b_1481_, v_arg_1509_);
v___x_1543_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1543_, 0, v___y_1537_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
lean_ctor_set_uint8(v___x_1543_, sizeof(void*)*2, v___x_1535_);
lean_ctor_set_uint8(v___x_1543_, sizeof(void*)*2 + 1, v___x_1535_);
v_tag_1544_ = 0;
struct lean_results_1 _res = {v___x_1543_, v_tag_1544_};
return _res;
}
else
{
uint8_t v_tag_1545_; 
lean_dec_ref(v_arg_1509_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
v_tag_1545_ = 1;
struct lean_results_1 _res = {v___y_1537_, v_tag_1545_};
return _res;
}
}
}
else
{
uint8_t v_tag_1546_; 
lean_dec_ref(v_arg_1509_);
lean_dec_ref(v_fallback_1483_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
v_tag_1546_ = 1;
struct lean_results_1 _res = {v___y_1511_, v_tag_1546_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1547_; 
lean_dec_ref(v_fallback_1483_);
lean_dec_ref(v_b_1481_);
lean_dec_ref(v_a_1480_);
lean_dec_ref(v_inst_1479_);
lean_dec_ref(v_c_1478_);
lean_dec_ref(v_00_u03b1_1477_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1494_, v_tag_1547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___boxed(lean_object** _args){
lean_object* v_f_1548_ = _args[0];
lean_object* v_00_u03b1_1549_ = _args[1];
lean_object* v_c_1550_ = _args[2];
lean_object* v_inst_1551_ = _args[3];
lean_object* v_a_1552_ = _args[4];
lean_object* v_b_1553_ = _args[5];
lean_object* v_instToMatch_1554_ = _args[6];
lean_object* v_fallback_1555_ = _args[7];
lean_object* v_a_1556_ = _args[8];
lean_object* v_a_1557_ = _args[9];
lean_object* v_a_1558_ = _args[10];
lean_object* v_a_1559_ = _args[11];
lean_object* v_a_1560_ = _args[12];
lean_object* v_a_1561_ = _args[13];
lean_object* v_a_1562_ = _args[14];
lean_object* v_a_1563_ = _args[15];
lean_object* v_a_1564_ = _args[16];
lean_object* v_a_1565_ = _args[17];
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable(v_f_1548_, v_00_u03b1_1549_, v_c_1550_, v_inst_1551_, v_a_1552_, v_b_1553_, v_instToMatch_1554_, v_fallback_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v_a_1564_);
lean_dec_ref(v_a_1563_);
lean_dec(v_a_1562_);
lean_dec_ref(v_a_1561_);
lean_dec(v_a_1560_);
lean_dec_ref(v_a_1559_);
lean_dec(v_a_1558_);
lean_dec_ref(v_a_1557_);
lean_dec(v_a_1556_);
lean_dec_ref(v_f_1548_);
return v_res_1566_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1571_ = lean_box(0);
v___x_1572_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__1));
v___x_1573_ = l_Lean_mkConst(v___x_1572_, v___x_1571_);
return v___x_1573_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1583_ = lean_box(0);
v___x_1584_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__6));
v___x_1585_ = l_Lean_mkConst(v___x_1584_, v___x_1583_);
return v___x_1585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr(lean_object* v_f_1591_, lean_object* v_00_u03b1_1592_, lean_object* v_c_1593_, lean_object* v_inst_1594_, lean_object* v_a_1595_, lean_object* v_b_1596_, lean_object* v_c_x27_1597_, lean_object* v_h_1598_, lean_object* v_inst_x27_1599_, lean_object* v_fallback_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
lean_object* v___y_1611_; uint8_t v___y_1612_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_inst_x27_1599_, v_a_1607_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
if (v___y_1612_ == 0)
{
lean_object* v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = l_Lean_Expr_cleanupAnnotations(v___y_1611_);
lean_dec(v___y_1611_);
v___x_1614_ = l_Lean_Expr_isApp(v___x_1613_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1615_; 
lean_dec_ref(v___x_1613_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
lean_inc(v_a_1609_);
lean_inc_ref(v_a_1608_);
lean_inc(v_a_1607_);
lean_inc_ref(v_a_1606_);
lean_inc(v_a_1605_);
lean_inc_ref(v_a_1604_);
lean_inc(v_a_1603_);
lean_inc_ref(v_a_1602_);
lean_inc(v_a_1601_);
v___x_1615_ = lean_apply_10(v_fallback_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1615_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1615_);
lean_dec_ref(v___x_1615_);
return _res;
}
else
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1613_);
v___x_1617_ = l_Lean_Expr_isApp(v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; 
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
lean_inc(v_a_1609_);
lean_inc_ref(v_a_1608_);
lean_inc(v_a_1607_);
lean_inc_ref(v_a_1606_);
lean_inc(v_a_1605_);
lean_inc_ref(v_a_1604_);
lean_inc(v_a_1603_);
lean_inc_ref(v_a_1602_);
lean_inc(v_a_1601_);
v___x_1618_ = lean_apply_10(v_fallback_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1618_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1618_);
lean_dec_ref(v___x_1618_);
return _res;
}
else
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1616_);
v___x_1620_ = l_Lean_Expr_isApp(v___x_1619_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1621_; 
lean_dec_ref(v___x_1619_);
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
lean_inc(v_a_1609_);
lean_inc_ref(v_a_1608_);
lean_inc(v_a_1607_);
lean_inc_ref(v_a_1606_);
lean_inc(v_a_1605_);
lean_inc_ref(v_a_1604_);
lean_inc(v_a_1603_);
lean_inc_ref(v_a_1602_);
lean_inc(v_a_1601_);
v___x_1621_ = lean_apply_10(v_fallback_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1621_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1621_);
lean_dec_ref(v___x_1621_);
return _res;
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; 
v___x_1622_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1619_);
lean_dec_ref(v___x_1619_);
v___x_1623_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_1624_ = l_Lean_Expr_isConstOf(v___x_1622_, v___x_1623_);
lean_dec_ref(v___x_1622_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1625_; 
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
lean_inc(v_a_1609_);
lean_inc_ref(v_a_1608_);
lean_inc(v_a_1607_);
lean_inc_ref(v_a_1606_);
lean_inc(v_a_1605_);
lean_inc_ref(v_a_1604_);
lean_inc(v_a_1603_);
lean_inc_ref(v_a_1602_);
lean_inc(v_a_1601_);
v___x_1625_ = lean_apply_10(v_fallback_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1625_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1625_);
lean_dec_ref(v___x_1625_);
return _res;
}
else
{
lean_object* v_arg_1626_; lean_object* v_arg_1627_; lean_object* v___y_1628_; uint8_t v___y_1629_; 
v_arg_1626_ = lean_ctor_get(v___x_1613_, 1);
lean_inc_ref(v_arg_1626_);
lean_dec_ref(v___x_1613_);
v_arg_1627_ = lean_ctor_get(v___x_1616_, 1);
lean_inc_ref(v_arg_1627_);
lean_dec_ref(v___x_1616_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1627_, v_a_1607_);
v___y_1628_ = _res.v0;
v___y_1629_ = _res.v1;
}
if (v___y_1629_ == 0)
{
lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; 
v___x_1630_ = l_Lean_Expr_cleanupAnnotations(v___y_1628_);
lean_dec(v___y_1628_);
v___x_1631_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_1632_ = l_Lean_Expr_isConstOf(v___x_1630_, v___x_1631_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_1634_ = l_Lean_Expr_isConstOf(v___x_1630_, v___x_1633_);
lean_dec_ref(v___x_1630_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; 
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
lean_inc(v_a_1609_);
lean_inc_ref(v_a_1608_);
lean_inc(v_a_1607_);
lean_inc_ref(v_a_1606_);
lean_inc(v_a_1605_);
lean_inc_ref(v_a_1604_);
lean_inc(v_a_1603_);
lean_inc_ref(v_a_1602_);
lean_inc(v_a_1601_);
v___x_1635_ = lean_apply_10(v_fallback_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1635_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1635_);
lean_dec_ref(v___x_1635_);
return _res;
}
else
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___y_1642_; uint8_t v___y_1643_; 
lean_dec_ref(v_fallback_1600_);
v___x_1636_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2);
lean_inc_ref(v_arg_1626_);
lean_inc_ref(v_h_1598_);
lean_inc_ref(v_c_x27_1597_);
lean_inc_ref(v_c_1593_);
v___x_1637_ = l_Lean_mkApp4(v___x_1636_, v_c_1593_, v_c_x27_1597_, v_h_1598_, v_arg_1626_);
v___x_1638_ = lean_unsigned_to_nat(1u);
v___x_1639_ = lean_mk_empty_array_with_capacity(v___x_1638_);
v___x_1640_ = lean_array_push(v___x_1639_, v___x_1637_);
lean_inc_ref(v_a_1595_);
v___x_1641_ = l_Lean_Expr_betaRev(v_a_1595_, v___x_1640_, v___x_1632_, v___x_1632_);
lean_dec_ref(v___x_1640_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1641_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_);
v___y_1642_ = _res.v0;
v___y_1643_ = _res.v1;
}
if (v___y_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v_tag_1649_; 
v___x_1644_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4));
v___x_1645_ = l_Lean_Expr_constLevels_x21(v_f_1591_);
v___x_1646_ = l_Lean_mkConst(v___x_1644_, v___x_1645_);
v___x_1647_ = l_Lean_mkApp8(v___x_1646_, v_00_u03b1_1592_, v_c_1593_, v_inst_1594_, v_a_1595_, v_b_1596_, v_c_x27_1597_, v_h_1598_, v_arg_1626_);
v___x_1648_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1648_, 0, v___y_1642_);
lean_ctor_set(v___x_1648_, 1, v___x_1647_);
lean_ctor_set_uint8(v___x_1648_, sizeof(void*)*2, v___x_1632_);
lean_ctor_set_uint8(v___x_1648_, sizeof(void*)*2 + 1, v___x_1632_);
v_tag_1649_ = 0;
struct lean_results_1 _res = {v___x_1648_, v_tag_1649_};
return _res;
}
else
{
uint8_t v_tag_1650_; 
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
v_tag_1650_ = 1;
struct lean_results_1 _res = {v___y_1642_, v_tag_1650_};
return _res;
}
}
}
else
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; lean_object* v___x_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; 
lean_dec_ref(v___x_1630_);
lean_dec_ref(v_fallback_1600_);
v___x_1651_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7);
lean_inc_ref(v_arg_1626_);
lean_inc_ref(v_h_1598_);
lean_inc_ref(v_c_x27_1597_);
lean_inc_ref(v_c_1593_);
v___x_1652_ = l_Lean_mkApp4(v___x_1651_, v_c_1593_, v_c_x27_1597_, v_h_1598_, v_arg_1626_);
v___x_1653_ = lean_unsigned_to_nat(1u);
v___x_1654_ = lean_mk_empty_array_with_capacity(v___x_1653_);
v___x_1655_ = lean_array_push(v___x_1654_, v___x_1652_);
v___x_1656_ = 0;
lean_inc_ref(v_b_1596_);
v___x_1657_ = l_Lean_Expr_betaRev(v_b_1596_, v___x_1655_, v___x_1656_, v___x_1656_);
lean_dec_ref(v___x_1655_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1657_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
if (v___y_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; uint8_t v_tag_1665_; 
v___x_1660_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9));
v___x_1661_ = l_Lean_Expr_constLevels_x21(v_f_1591_);
v___x_1662_ = l_Lean_mkConst(v___x_1660_, v___x_1661_);
v___x_1663_ = l_Lean_mkApp8(v___x_1662_, v_00_u03b1_1592_, v_c_1593_, v_inst_1594_, v_a_1595_, v_b_1596_, v_c_x27_1597_, v_h_1598_, v_arg_1626_);
v___x_1664_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1664_, 0, v___y_1658_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
lean_ctor_set_uint8(v___x_1664_, sizeof(void*)*2, v___x_1656_);
lean_ctor_set_uint8(v___x_1664_, sizeof(void*)*2 + 1, v___x_1656_);
v_tag_1665_ = 0;
struct lean_results_1 _res = {v___x_1664_, v_tag_1665_};
return _res;
}
else
{
uint8_t v_tag_1666_; 
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
v_tag_1666_ = 1;
struct lean_results_1 _res = {v___y_1658_, v_tag_1666_};
return _res;
}
}
}
else
{
uint8_t v_tag_1667_; 
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_fallback_1600_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
v_tag_1667_ = 1;
struct lean_results_1 _res = {v___y_1628_, v_tag_1667_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1668_; 
lean_dec_ref(v_fallback_1600_);
lean_dec_ref(v_h_1598_);
lean_dec_ref(v_c_x27_1597_);
lean_dec_ref(v_b_1596_);
lean_dec_ref(v_a_1595_);
lean_dec_ref(v_inst_1594_);
lean_dec_ref(v_c_1593_);
lean_dec_ref(v_00_u03b1_1592_);
v_tag_1668_ = 1;
struct lean_results_1 _res = {v___y_1611_, v_tag_1668_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___boxed(lean_object** _args){
lean_object* v_f_1669_ = _args[0];
lean_object* v_00_u03b1_1670_ = _args[1];
lean_object* v_c_1671_ = _args[2];
lean_object* v_inst_1672_ = _args[3];
lean_object* v_a_1673_ = _args[4];
lean_object* v_b_1674_ = _args[5];
lean_object* v_c_x27_1675_ = _args[6];
lean_object* v_h_1676_ = _args[7];
lean_object* v_inst_x27_1677_ = _args[8];
lean_object* v_fallback_1678_ = _args[9];
lean_object* v_a_1679_ = _args[10];
lean_object* v_a_1680_ = _args[11];
lean_object* v_a_1681_ = _args[12];
lean_object* v_a_1682_ = _args[13];
lean_object* v_a_1683_ = _args[14];
lean_object* v_a_1684_ = _args[15];
lean_object* v_a_1685_ = _args[16];
lean_object* v_a_1686_ = _args[17];
lean_object* v_a_1687_ = _args[18];
lean_object* v_a_1688_ = _args[19];
_start:
{
lean_object* v_res_1689_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr(v_f_1669_, v_00_u03b1_1670_, v_c_1671_, v_inst_1672_, v_a_1673_, v_b_1674_, v_c_x27_1675_, v_h_1676_, v_inst_x27_1677_, v_fallback_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_, v_a_1687_);
v_res_1689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1689_, 0, _res.v0);
}
lean_dec(v_a_1687_);
lean_dec_ref(v_a_1686_);
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
lean_dec(v_a_1683_);
lean_dec_ref(v_a_1682_);
lean_dec(v_a_1681_);
lean_dec_ref(v_a_1680_);
lean_dec(v_a_1679_);
lean_dec_ref(v_f_1669_);
return v_res_1689_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2(void){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1693_ = lean_box(0);
v___x_1694_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__1));
v___x_1695_ = l_Lean_mkConst(v___x_1694_, v___x_1693_);
return v___x_1695_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1699_ = lean_box(0);
v___x_1700_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__4));
v___x_1701_ = l_Lean_mkConst(v___x_1700_, v___x_1699_);
return v___x_1701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable(lean_object* v_f_1702_, lean_object* v_00_u03b1_1703_, lean_object* v_c_1704_, lean_object* v_inst_1705_, lean_object* v_a_1706_, lean_object* v_b_1707_, lean_object* v_fallback_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
lean_object* v___x_1719_; uint8_t v___x_1720_; lean_object* v___x_1721_; lean_object* v___f_1722_; lean_object* v___y_1723_; uint8_t v___y_1724_; 
v___x_1719_ = lean_unsigned_to_nat(0u);
v___x_1720_ = 5;
v___x_1721_ = lean_box(v___x_1720_);
lean_inc_ref(v_inst_1705_);
v___f_1722_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1722_, 0, v___x_1721_);
lean_closure_set(v___f_1722_, 1, v_inst_1705_);
lean_closure_set(v___f_1722_, 2, v___x_1719_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_1722_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1723_ = _res.v0;
v___y_1724_ = _res.v1;
}
if (v___y_1724_ == 0)
{
if (!lean_is_scalar(v___y_1723_))
{
lean_object* v_val_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___y_1749_; uint8_t v___y_1750_; 
v_val_1746_ = lean_ctor_get(v___y_1723_, 0);
lean_inc(v_val_1746_);
lean_dec_ref_known(v___y_1723_, 1);
v___x_1747_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2);
lean_inc_ref(v_inst_1705_);
lean_inc_ref(v_c_1704_);
v___x_1748_ = l_Lean_mkAppB(v___x_1747_, v_c_1704_, v_inst_1705_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_1746_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1749_ = _res.v0;
v___y_1750_ = _res.v1;
}
if (v___y_1750_ == 0)
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1751_ = lean_unsigned_to_nat(1u);
v___x_1752_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_1753_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc_n(v___y_1749_, 2);
v___x_1754_ = l_Lean_mkAppB(v___x_1752_, v___x_1753_, v___y_1749_);
v___x_1755_ = lean_sym_simp(v___y_1749_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
if (lean_ptr_tag(v___x_1755_) == 0)
{
lean_object* v_a_1756_; uint8_t v___x_1757_; lean_object* v_e_x27_1759_; lean_object* v_proof_1760_; uint8_t v_contextDependent_1761_; 
v_a_1756_ = lean_ctor_get(v___x_1755_, 0);
lean_inc(v_a_1756_);
lean_dec_ref_known(v___x_1755_, 1);
v___x_1757_ = 0;
if (lean_obj_tag(v_a_1756_) == 0)
{
uint8_t v_contextDependent_1805_; 
lean_dec_ref(v___x_1748_);
v_contextDependent_1805_ = lean_ctor_get_uint8(v_a_1756_, 1);
lean_dec_ref_known(v_a_1756_, 0);
v_e_x27_1759_ = v___y_1749_;
v_proof_1760_ = v___x_1754_;
v_contextDependent_1761_ = v_contextDependent_1805_;
goto v___jp_1758_;
}
else
{
lean_object* v_e_x27_1806_; lean_object* v_proof_1807_; uint8_t v_contextDependent_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v_e_x27_1806_ = lean_ctor_get(v_a_1756_, 0);
lean_inc_ref_n(v_e_x27_1806_, 2);
v_proof_1807_ = lean_ctor_get(v_a_1756_, 1);
lean_inc_ref(v_proof_1807_);
v_contextDependent_1808_ = lean_ctor_get_uint8(v_a_1756_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1756_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___x_1748_, v___y_1749_, v___x_1754_, v_e_x27_1806_, v_proof_1807_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
v_e_x27_1759_ = v_e_x27_1806_;
v_proof_1760_ = v___y_1809_;
v_contextDependent_1761_ = v_contextDependent_1808_;
goto v___jp_1758_;
}
else
{
uint8_t v_tag_1811_; 
lean_dec_ref(v_e_x27_1806_);
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1811_ = 1;
struct lean_results_1 _res = {v___y_1809_, v_tag_1811_};
return _res;
}
}
v___jp_1758_:
{
lean_object* v___y_1762_; uint8_t v___y_1763_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_x27_1759_, v_a_1715_);
v___y_1762_ = _res.v0;
v___y_1763_ = _res.v1;
}
if (v___y_1763_ == 0)
{
lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1764_ = l_Lean_Expr_cleanupAnnotations(v___y_1762_);
lean_dec(v___y_1762_);
v___x_1765_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_1766_ = l_Lean_Expr_isConstOf(v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_1768_ = l_Lean_Expr_isConstOf(v___x_1764_, v___x_1767_);
lean_dec_ref(v___x_1764_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1769_; 
lean_dec_ref(v_proof_1760_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
lean_inc(v_a_1717_);
lean_inc_ref(v_a_1716_);
lean_inc(v_a_1715_);
lean_inc_ref(v_a_1714_);
lean_inc(v_a_1713_);
lean_inc_ref(v_a_1712_);
lean_inc(v_a_1711_);
lean_inc_ref(v_a_1710_);
lean_inc(v_a_1709_);
v___x_1769_ = lean_apply_10(v_fallback_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1769_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1769_);
lean_dec_ref(v___x_1769_);
return _res;
}
else
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___y_1772_; uint8_t v___y_1773_; 
lean_dec_ref(v_fallback_1708_);
v___x_1770_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2);
lean_inc_ref(v_inst_1705_);
lean_inc_ref(v_c_1704_);
v___x_1771_ = l_Lean_mkApp3(v___x_1770_, v_c_1704_, v_inst_1705_, v_proof_1760_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1771_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1772_ = _res.v0;
v___y_1773_ = _res.v1;
}
if (v___y_1773_ == 0)
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___y_1777_; uint8_t v___y_1778_; 
v___x_1774_ = lean_mk_empty_array_with_capacity(v___x_1751_);
lean_inc(v___y_1772_);
v___x_1775_ = lean_array_push(v___x_1774_, v___y_1772_);
lean_inc_ref(v_a_1706_);
v___x_1776_ = l_Lean_Expr_betaRev(v_a_1706_, v___x_1775_, v___x_1757_, v___x_1757_);
lean_dec_ref(v___x_1775_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1776_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v_tag_1784_; 
v___x_1779_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__1));
v___x_1780_ = l_Lean_Expr_constLevels_x21(v_f_1702_);
v___x_1781_ = l_Lean_mkConst(v___x_1779_, v___x_1780_);
v___x_1782_ = l_Lean_mkApp6(v___x_1781_, v_00_u03b1_1703_, v_c_1704_, v_inst_1705_, v_a_1706_, v_b_1707_, v___y_1772_);
v___x_1783_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1783_, 0, v___y_1777_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
lean_ctor_set_uint8(v___x_1783_, sizeof(void*)*2, v___x_1757_);
lean_ctor_set_uint8(v___x_1783_, sizeof(void*)*2 + 1, v_contextDependent_1761_);
v_tag_1784_ = 0;
struct lean_results_1 _res = {v___x_1783_, v_tag_1784_};
return _res;
}
else
{
uint8_t v_tag_1785_; 
lean_dec(v___y_1772_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1785_ = 1;
struct lean_results_1 _res = {v___y_1777_, v_tag_1785_};
return _res;
}
}
else
{
uint8_t v_tag_1786_; 
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1786_ = 1;
struct lean_results_1 _res = {v___y_1772_, v_tag_1786_};
return _res;
}
}
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___y_1789_; uint8_t v___y_1790_; 
lean_dec_ref(v___x_1764_);
lean_dec_ref(v_fallback_1708_);
v___x_1787_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5);
lean_inc_ref(v_inst_1705_);
lean_inc_ref(v_c_1704_);
v___x_1788_ = l_Lean_mkApp3(v___x_1787_, v_c_1704_, v_inst_1705_, v_proof_1760_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1788_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v___x_1791_ = lean_mk_empty_array_with_capacity(v___x_1751_);
lean_inc(v___y_1789_);
v___x_1792_ = lean_array_push(v___x_1791_, v___y_1789_);
lean_inc_ref(v_b_1707_);
v___x_1793_ = l_Lean_Expr_betaRev(v_b_1707_, v___x_1792_, v___x_1757_, v___x_1757_);
lean_dec_ref(v___x_1792_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1793_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; uint8_t v_tag_1801_; 
v___x_1796_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable___closed__3));
v___x_1797_ = l_Lean_Expr_constLevels_x21(v_f_1702_);
v___x_1798_ = l_Lean_mkConst(v___x_1796_, v___x_1797_);
v___x_1799_ = l_Lean_mkApp6(v___x_1798_, v_00_u03b1_1703_, v_c_1704_, v_inst_1705_, v_a_1706_, v_b_1707_, v___y_1789_);
v___x_1800_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1800_, 0, v___y_1794_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
lean_ctor_set_uint8(v___x_1800_, sizeof(void*)*2, v___x_1757_);
lean_ctor_set_uint8(v___x_1800_, sizeof(void*)*2 + 1, v_contextDependent_1761_);
v_tag_1801_ = 0;
struct lean_results_1 _res = {v___x_1800_, v_tag_1801_};
return _res;
}
else
{
uint8_t v_tag_1802_; 
lean_dec(v___y_1789_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1802_};
return _res;
}
}
else
{
uint8_t v_tag_1803_; 
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v___y_1789_, v_tag_1803_};
return _res;
}
}
}
else
{
uint8_t v_tag_1804_; 
lean_dec_ref(v_proof_1760_);
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1804_ = 1;
struct lean_results_1 _res = {v___y_1762_, v_tag_1804_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec(v___y_1749_);
lean_dec_ref(v___x_1748_);
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1755_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1755_);
lean_dec_ref(v___x_1755_);
return _res;
}
}
else
{
uint8_t v_tag_1812_; 
lean_dec_ref(v___x_1748_);
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1812_ = 1;
struct lean_results_1 _res = {v___y_1749_, v_tag_1812_};
return _res;
}
}
else
{
lean_object* v___x_1725_; 
lean_inc_ref(v_inst_1705_);
v___x_1725_ = lean_sym_simp(v_inst_1705_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
if (lean_ptr_tag(v___x_1725_) == 0)
{
lean_object* v_a_1726_; 
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_a_1726_);
lean_dec_ref_known(v___x_1725_, 1);
if (lean_obj_tag(v_a_1726_) == 0)
{
uint8_t v_contextDependent_1727_; lean_object* v___y_1728_; uint8_t v___y_1729_; 
v_contextDependent_1727_ = lean_ctor_get_uint8(v_a_1726_, 1);
lean_dec_ref_known(v_a_1726_, 0);
lean_inc_ref(v_inst_1705_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable(v_f_1702_, v_00_u03b1_1703_, v_c_1704_, v_inst_1705_, v_a_1706_, v_b_1707_, v_inst_1705_, v_fallback_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
uint8_t v___y_1731_; 
if (v_contextDependent_1727_ == 0)
{
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1728_) == 0)
{
uint8_t v_contextDependent_1734_; 
v_contextDependent_1734_ = lean_ctor_get_uint8(v___y_1728_, 1);
v___y_1731_ = v_contextDependent_1734_;
goto v___jp_1730_;
}
else
{
uint8_t v_contextDependent_1735_; 
v_contextDependent_1735_ = lean_ctor_get_uint8(v___y_1728_, sizeof(void*)*2 + 1);
v___y_1731_ = v_contextDependent_1735_;
goto v___jp_1730_;
}
}
v___jp_1730_:
{
if (v___y_1731_ == 0)
{
lean_object* v___x_1732_; uint8_t v_tag_1733_; 
v___x_1732_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1728_);
v_tag_1733_ = 0;
struct lean_results_1 _res = {v___x_1732_, v_tag_1733_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
}
else
{
lean_object* v_e_x27_1736_; uint8_t v_contextDependent_1737_; lean_object* v___y_1738_; uint8_t v___y_1739_; 
v_e_x27_1736_ = lean_ctor_get(v_a_1726_, 0);
lean_inc_ref(v_e_x27_1736_);
v_contextDependent_1737_ = lean_ctor_get_uint8(v_a_1726_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1726_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidable(v_f_1702_, v_00_u03b1_1703_, v_c_1704_, v_inst_1705_, v_a_1706_, v_b_1707_, v_e_x27_1736_, v_fallback_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
uint8_t v___y_1741_; 
if (v_contextDependent_1737_ == 0)
{
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1738_) == 0)
{
uint8_t v_contextDependent_1744_; 
v_contextDependent_1744_ = lean_ctor_get_uint8(v___y_1738_, 1);
v___y_1741_ = v_contextDependent_1744_;
goto v___jp_1740_;
}
else
{
uint8_t v_contextDependent_1745_; 
v_contextDependent_1745_ = lean_ctor_get_uint8(v___y_1738_, sizeof(void*)*2 + 1);
v___y_1741_ = v_contextDependent_1745_;
goto v___jp_1740_;
}
}
v___jp_1740_:
{
if (v___y_1741_ == 0)
{
lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v___x_1742_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1738_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___x_1742_, v_tag_1743_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1725_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1725_);
lean_dec_ref(v___x_1725_);
return _res;
}
}
}
else
{
uint8_t v_tag_1813_; 
lean_dec_ref(v_fallback_1708_);
lean_dec_ref(v_b_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec_ref(v_c_1704_);
lean_dec_ref(v_00_u03b1_1703_);
v_tag_1813_ = 1;
struct lean_results_1 _res = {v___y_1723_, v_tag_1813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___boxed(lean_object** _args){
lean_object* v_f_1814_ = _args[0];
lean_object* v_00_u03b1_1815_ = _args[1];
lean_object* v_c_1816_ = _args[2];
lean_object* v_inst_1817_ = _args[3];
lean_object* v_a_1818_ = _args[4];
lean_object* v_b_1819_ = _args[5];
lean_object* v_fallback_1820_ = _args[6];
lean_object* v_a_1821_ = _args[7];
lean_object* v_a_1822_ = _args[8];
lean_object* v_a_1823_ = _args[9];
lean_object* v_a_1824_ = _args[10];
lean_object* v_a_1825_ = _args[11];
lean_object* v_a_1826_ = _args[12];
lean_object* v_a_1827_ = _args[13];
lean_object* v_a_1828_ = _args[14];
lean_object* v_a_1829_ = _args[15];
lean_object* v_a_1830_ = _args[16];
_start:
{
lean_object* v_res_1831_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable(v_f_1814_, v_00_u03b1_1815_, v_c_1816_, v_inst_1817_, v_a_1818_, v_b_1819_, v_fallback_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_);
v_res_1831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1831_, 0, _res.v0);
}
lean_dec(v_a_1829_);
lean_dec_ref(v_a_1828_);
lean_dec(v_a_1827_);
lean_dec_ref(v_a_1826_);
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_f_1814_);
return v_res_1831_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr(lean_object* v_f_1832_, lean_object* v_00_u03b1_1833_, lean_object* v_c_1834_, lean_object* v_inst_1835_, lean_object* v_a_1836_, lean_object* v_b_1837_, lean_object* v_c_x27_1838_, lean_object* v_h_1839_, lean_object* v_inst_x27_1840_, lean_object* v_fallback_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_){
_start:
{
lean_object* v___x_1852_; uint8_t v___x_1853_; lean_object* v___x_1854_; lean_object* v___f_1855_; lean_object* v___y_1856_; uint8_t v___y_1857_; 
v___x_1852_ = lean_unsigned_to_nat(0u);
v___x_1853_ = 5;
v___x_1854_ = lean_box(v___x_1853_);
lean_inc_ref(v_inst_x27_1840_);
v___f_1855_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1855_, 0, v___x_1854_);
lean_closure_set(v___f_1855_, 1, v_inst_x27_1840_);
lean_closure_set(v___f_1855_, 2, v___x_1852_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_1855_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1856_ = _res.v0;
v___y_1857_ = _res.v1;
}
if (v___y_1857_ == 0)
{
if (!lean_is_scalar(v___y_1856_))
{
lean_object* v_val_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___y_1882_; uint8_t v___y_1883_; 
v_val_1879_ = lean_ctor_get(v___y_1856_, 0);
lean_inc(v_val_1879_);
lean_dec_ref_known(v___y_1856_, 1);
v___x_1880_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2);
lean_inc_ref(v_inst_x27_1840_);
lean_inc_ref(v_c_x27_1838_);
v___x_1881_ = l_Lean_mkAppB(v___x_1880_, v_c_x27_1838_, v_inst_x27_1840_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_1879_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1882_ = _res.v0;
v___y_1883_ = _res.v1;
}
if (v___y_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1884_ = lean_unsigned_to_nat(1u);
v___x_1885_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_1886_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc_n(v___y_1882_, 2);
v___x_1887_ = l_Lean_mkAppB(v___x_1885_, v___x_1886_, v___y_1882_);
v___x_1888_ = lean_sym_simp(v___y_1882_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_ptr_tag(v___x_1888_) == 0)
{
lean_object* v_a_1889_; uint8_t v___x_1890_; lean_object* v_e_x27_1892_; lean_object* v_proof_1893_; uint8_t v_contextDependent_1894_; 
v_a_1889_ = lean_ctor_get(v___x_1888_, 0);
lean_inc(v_a_1889_);
lean_dec_ref_known(v___x_1888_, 1);
v___x_1890_ = 0;
if (lean_obj_tag(v_a_1889_) == 0)
{
uint8_t v_contextDependent_1942_; 
lean_dec_ref(v___x_1881_);
v_contextDependent_1942_ = lean_ctor_get_uint8(v_a_1889_, 1);
lean_dec_ref_known(v_a_1889_, 0);
v_e_x27_1892_ = v___y_1882_;
v_proof_1893_ = v___x_1887_;
v_contextDependent_1894_ = v_contextDependent_1942_;
goto v___jp_1891_;
}
else
{
lean_object* v_e_x27_1943_; lean_object* v_proof_1944_; uint8_t v_contextDependent_1945_; lean_object* v___y_1946_; uint8_t v___y_1947_; 
v_e_x27_1943_ = lean_ctor_get(v_a_1889_, 0);
lean_inc_ref_n(v_e_x27_1943_, 2);
v_proof_1944_ = lean_ctor_get(v_a_1889_, 1);
lean_inc_ref(v_proof_1944_);
v_contextDependent_1945_ = lean_ctor_get_uint8(v_a_1889_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1889_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___x_1881_, v___y_1882_, v___x_1887_, v_e_x27_1943_, v_proof_1944_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
if (v___y_1947_ == 0)
{
v_e_x27_1892_ = v_e_x27_1943_;
v_proof_1893_ = v___y_1946_;
v_contextDependent_1894_ = v_contextDependent_1945_;
goto v___jp_1891_;
}
else
{
uint8_t v_tag_1948_; 
lean_dec_ref(v_e_x27_1943_);
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1946_, v_tag_1948_};
return _res;
}
}
v___jp_1891_:
{
lean_object* v___y_1895_; uint8_t v___y_1896_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_x27_1892_, v_a_1848_);
v___y_1895_ = _res.v0;
v___y_1896_ = _res.v1;
}
if (v___y_1896_ == 0)
{
lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; 
v___x_1897_ = l_Lean_Expr_cleanupAnnotations(v___y_1895_);
lean_dec(v___y_1895_);
v___x_1898_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_1899_ = l_Lean_Expr_isConstOf(v___x_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
lean_object* v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_1901_ = l_Lean_Expr_isConstOf(v___x_1897_, v___x_1900_);
lean_dec_ref(v___x_1897_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1902_; 
lean_dec_ref(v_proof_1893_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
lean_inc(v_a_1850_);
lean_inc_ref(v_a_1849_);
lean_inc(v_a_1848_);
lean_inc_ref(v_a_1847_);
lean_inc(v_a_1846_);
lean_inc_ref(v_a_1845_);
lean_inc(v_a_1844_);
lean_inc_ref(v_a_1843_);
lean_inc(v_a_1842_);
v___x_1902_ = lean_apply_10(v_fallback_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1902_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1902_);
lean_dec_ref(v___x_1902_);
return _res;
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
lean_dec_ref(v_fallback_1841_);
v___x_1903_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__2);
lean_inc_ref(v_c_x27_1838_);
v___x_1904_ = l_Lean_mkApp3(v___x_1903_, v_c_x27_1838_, v_inst_x27_1840_, v_proof_1893_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1904_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v___x_1907_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2);
lean_inc(v___y_1905_);
lean_inc_ref(v_h_1839_);
lean_inc_ref(v_c_x27_1838_);
lean_inc_ref(v_c_1834_);
v___x_1908_ = l_Lean_mkApp4(v___x_1907_, v_c_1834_, v_c_x27_1838_, v_h_1839_, v___y_1905_);
v___x_1909_ = lean_mk_empty_array_with_capacity(v___x_1884_);
v___x_1910_ = lean_array_push(v___x_1909_, v___x_1908_);
lean_inc_ref(v_a_1836_);
v___x_1911_ = l_Lean_Expr_betaRev(v_a_1836_, v___x_1910_, v___x_1890_, v___x_1890_);
lean_dec_ref(v___x_1910_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1911_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
if (v___y_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; uint8_t v_tag_1919_; 
v___x_1914_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__4));
v___x_1915_ = l_Lean_Expr_constLevels_x21(v_f_1832_);
v___x_1916_ = l_Lean_mkConst(v___x_1914_, v___x_1915_);
v___x_1917_ = l_Lean_mkApp8(v___x_1916_, v_00_u03b1_1833_, v_c_1834_, v_inst_1835_, v_a_1836_, v_b_1837_, v_c_x27_1838_, v_h_1839_, v___y_1905_);
v___x_1918_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1918_, 0, v___y_1912_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
lean_ctor_set_uint8(v___x_1918_, sizeof(void*)*2, v___x_1890_);
lean_ctor_set_uint8(v___x_1918_, sizeof(void*)*2 + 1, v_contextDependent_1894_);
v_tag_1919_ = 0;
struct lean_results_1 _res = {v___x_1918_, v_tag_1919_};
return _res;
}
else
{
uint8_t v_tag_1920_; 
lean_dec(v___y_1905_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1920_ = 1;
struct lean_results_1 _res = {v___y_1912_, v_tag_1920_};
return _res;
}
}
else
{
uint8_t v_tag_1921_; 
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1921_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1921_};
return _res;
}
}
}
else
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
lean_dec_ref(v___x_1897_);
lean_dec_ref(v_fallback_1841_);
v___x_1922_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable___closed__5);
lean_inc_ref(v_c_x27_1838_);
v___x_1923_ = l_Lean_mkApp3(v___x_1922_, v_c_x27_1838_, v_inst_x27_1840_, v_proof_1893_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1923_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___y_1931_; uint8_t v___y_1932_; 
v___x_1926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7);
lean_inc(v___y_1924_);
lean_inc_ref(v_h_1839_);
lean_inc_ref(v_c_x27_1838_);
lean_inc_ref(v_c_1834_);
v___x_1927_ = l_Lean_mkApp4(v___x_1926_, v_c_1834_, v_c_x27_1838_, v_h_1839_, v___y_1924_);
v___x_1928_ = lean_mk_empty_array_with_capacity(v___x_1884_);
v___x_1929_ = lean_array_push(v___x_1928_, v___x_1927_);
lean_inc_ref(v_b_1837_);
v___x_1930_ = l_Lean_Expr_betaRev(v_b_1837_, v___x_1929_, v___x_1890_, v___x_1890_);
lean_dec_ref(v___x_1929_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1930_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1931_ = _res.v0;
v___y_1932_ = _res.v1;
}
if (v___y_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; uint8_t v_tag_1938_; 
v___x_1933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__9));
v___x_1934_ = l_Lean_Expr_constLevels_x21(v_f_1832_);
v___x_1935_ = l_Lean_mkConst(v___x_1933_, v___x_1934_);
v___x_1936_ = l_Lean_mkApp8(v___x_1935_, v_00_u03b1_1833_, v_c_1834_, v_inst_1835_, v_a_1836_, v_b_1837_, v_c_x27_1838_, v_h_1839_, v___y_1924_);
v___x_1937_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1937_, 0, v___y_1931_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
lean_ctor_set_uint8(v___x_1937_, sizeof(void*)*2, v___x_1890_);
lean_ctor_set_uint8(v___x_1937_, sizeof(void*)*2 + 1, v_contextDependent_1894_);
v_tag_1938_ = 0;
struct lean_results_1 _res = {v___x_1937_, v_tag_1938_};
return _res;
}
else
{
uint8_t v_tag_1939_; 
lean_dec(v___y_1924_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1939_ = 1;
struct lean_results_1 _res = {v___y_1931_, v_tag_1939_};
return _res;
}
}
else
{
uint8_t v_tag_1940_; 
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1940_ = 1;
struct lean_results_1 _res = {v___y_1924_, v_tag_1940_};
return _res;
}
}
}
else
{
uint8_t v_tag_1941_; 
lean_dec_ref(v_proof_1893_);
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1895_, v_tag_1941_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1887_);
lean_dec(v___y_1882_);
lean_dec_ref(v___x_1881_);
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1888_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1888_);
lean_dec_ref(v___x_1888_);
return _res;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec_ref(v___x_1881_);
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1882_, v_tag_1949_};
return _res;
}
}
else
{
lean_object* v___x_1858_; 
lean_inc_ref(v_inst_x27_1840_);
v___x_1858_ = lean_sym_simp(v_inst_x27_1840_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_ptr_tag(v___x_1858_) == 0)
{
lean_object* v_a_1859_; 
v_a_1859_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1858_, 1);
if (lean_obj_tag(v_a_1859_) == 0)
{
uint8_t v_contextDependent_1860_; lean_object* v___y_1861_; uint8_t v___y_1862_; 
v_contextDependent_1860_ = lean_ctor_get_uint8(v_a_1859_, 1);
lean_dec_ref_known(v_a_1859_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr(v_f_1832_, v_00_u03b1_1833_, v_c_1834_, v_inst_1835_, v_a_1836_, v_b_1837_, v_c_x27_1838_, v_h_1839_, v_inst_x27_1840_, v_fallback_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1861_ = _res.v0;
v___y_1862_ = _res.v1;
}
if (v___y_1862_ == 0)
{
uint8_t v___y_1864_; 
if (v_contextDependent_1860_ == 0)
{
struct lean_results_1 _res = {v___y_1861_, v___y_1862_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1861_) == 0)
{
uint8_t v_contextDependent_1867_; 
v_contextDependent_1867_ = lean_ctor_get_uint8(v___y_1861_, 1);
v___y_1864_ = v_contextDependent_1867_;
goto v___jp_1863_;
}
else
{
uint8_t v_contextDependent_1868_; 
v_contextDependent_1868_ = lean_ctor_get_uint8(v___y_1861_, sizeof(void*)*2 + 1);
v___y_1864_ = v_contextDependent_1868_;
goto v___jp_1863_;
}
}
v___jp_1863_:
{
if (v___y_1864_ == 0)
{
lean_object* v___x_1865_; uint8_t v_tag_1866_; 
v___x_1865_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1861_);
v_tag_1866_ = 0;
struct lean_results_1 _res = {v___x_1865_, v_tag_1866_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1861_, v___y_1862_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1861_, v___y_1862_};
return _res;
}
}
else
{
lean_object* v_e_x27_1869_; uint8_t v_contextDependent_1870_; lean_object* v___y_1871_; uint8_t v___y_1872_; 
lean_dec_ref(v_inst_x27_1840_);
v_e_x27_1869_ = lean_ctor_get(v_a_1859_, 0);
lean_inc_ref(v_e_x27_1869_);
v_contextDependent_1870_ = lean_ctor_get_uint8(v_a_1859_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1859_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr(v_f_1832_, v_00_u03b1_1833_, v_c_1834_, v_inst_1835_, v_a_1836_, v_b_1837_, v_c_x27_1838_, v_h_1839_, v_e_x27_1869_, v_fallback_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
v___y_1871_ = _res.v0;
v___y_1872_ = _res.v1;
}
if (v___y_1872_ == 0)
{
uint8_t v___y_1874_; 
if (v_contextDependent_1870_ == 0)
{
struct lean_results_1 _res = {v___y_1871_, v___y_1872_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1871_) == 0)
{
uint8_t v_contextDependent_1877_; 
v_contextDependent_1877_ = lean_ctor_get_uint8(v___y_1871_, 1);
v___y_1874_ = v_contextDependent_1877_;
goto v___jp_1873_;
}
else
{
uint8_t v_contextDependent_1878_; 
v_contextDependent_1878_ = lean_ctor_get_uint8(v___y_1871_, sizeof(void*)*2 + 1);
v___y_1874_ = v_contextDependent_1878_;
goto v___jp_1873_;
}
}
v___jp_1873_:
{
if (v___y_1874_ == 0)
{
lean_object* v___x_1875_; uint8_t v_tag_1876_; 
v___x_1875_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1871_);
v_tag_1876_ = 0;
struct lean_results_1 _res = {v___x_1875_, v_tag_1876_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1871_, v___y_1872_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1871_, v___y_1872_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1858_);
lean_dec_ref(v___x_1858_);
return _res;
}
}
}
else
{
uint8_t v_tag_1950_; 
lean_dec_ref(v_fallback_1841_);
lean_dec_ref(v_inst_x27_1840_);
lean_dec_ref(v_h_1839_);
lean_dec_ref(v_c_x27_1838_);
lean_dec_ref(v_b_1837_);
lean_dec_ref(v_a_1836_);
lean_dec_ref(v_inst_1835_);
lean_dec_ref(v_c_1834_);
lean_dec_ref(v_00_u03b1_1833_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1856_, v_tag_1950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr___boxed(lean_object** _args){
lean_object* v_f_1951_ = _args[0];
lean_object* v_00_u03b1_1952_ = _args[1];
lean_object* v_c_1953_ = _args[2];
lean_object* v_inst_1954_ = _args[3];
lean_object* v_a_1955_ = _args[4];
lean_object* v_b_1956_ = _args[5];
lean_object* v_c_x27_1957_ = _args[6];
lean_object* v_h_1958_ = _args[7];
lean_object* v_inst_x27_1959_ = _args[8];
lean_object* v_fallback_1960_ = _args[9];
lean_object* v_a_1961_ = _args[10];
lean_object* v_a_1962_ = _args[11];
lean_object* v_a_1963_ = _args[12];
lean_object* v_a_1964_ = _args[13];
lean_object* v_a_1965_ = _args[14];
lean_object* v_a_1966_ = _args[15];
lean_object* v_a_1967_ = _args[16];
lean_object* v_a_1968_ = _args[17];
lean_object* v_a_1969_ = _args[18];
lean_object* v_a_1970_ = _args[19];
_start:
{
lean_object* v_res_1971_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr(v_f_1951_, v_00_u03b1_1952_, v_c_1953_, v_inst_1954_, v_a_1955_, v_b_1956_, v_c_x27_1957_, v_h_1958_, v_inst_x27_1959_, v_fallback_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_);
v_res_1971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1971_, 0, _res.v0);
}
lean_dec(v_a_1969_);
lean_dec_ref(v_a_1968_);
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec_ref(v_a_1962_);
lean_dec(v_a_1961_);
lean_dec_ref(v_f_1951_);
return v_res_1971_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2(void){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1975_ = lean_unsigned_to_nat(0u);
v___x_1976_ = l_Lean_mkBVar(v___x_1975_);
return v___x_1976_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2(lean_object* v_proof_1982_, lean_object* v_arg_1983_, lean_object* v_e_x27_1984_, lean_object* v_arg_1985_, uint8_t v_a_1986_, lean_object* v_arg_1987_, lean_object* v___x_1988_, lean_object* v_snd_1989_, lean_object* v_e_1990_, uint8_t v___x_1991_, uint8_t v_contextDependent_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v___y_2003_; uint8_t v___y_2004_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_proof_1982_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2003_ = _res.v0;
v___y_2004_ = _res.v1;
}
if (v___y_2004_ == 0)
{
lean_object* v___x_2005_; uint8_t v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
v___x_2005_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__1));
v___x_2006_ = 0;
v___x_2007_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__2);
v___x_2008_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__2);
lean_inc(v___y_2003_);
lean_inc_ref_n(v_e_x27_1984_, 2);
lean_inc_ref(v_arg_1983_);
v___x_2009_ = l_Lean_mkApp4(v___x_2007_, v_arg_1983_, v_e_x27_1984_, v___y_2003_, v___x_2008_);
v___x_2010_ = lean_unsigned_to_nat(1u);
v___x_2011_ = lean_mk_empty_array_with_capacity(v___x_2010_);
lean_inc_ref(v___x_2011_);
v___x_2012_ = lean_array_push(v___x_2011_, v___x_2009_);
v___x_2013_ = l_Lean_Expr_betaRev(v_arg_1985_, v___x_2012_, v_a_1986_, v_a_1986_);
lean_dec_ref(v___x_2012_);
v___x_2014_ = l_Lean_mkLambda(v___x_2005_, v___x_2006_, v_e_x27_1984_, v___x_2013_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2014_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___y_2023_; uint8_t v___y_2024_; 
lean_inc_ref_n(v_e_x27_1984_, 2);
v___x_2017_ = l_Lean_mkNot(v_e_x27_1984_);
v___x_2018_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDIteDecidableCongr___closed__7);
lean_inc(v___y_2003_);
v___x_2019_ = l_Lean_mkApp4(v___x_2018_, v_arg_1983_, v_e_x27_1984_, v___y_2003_, v___x_2008_);
v___x_2020_ = lean_array_push(v___x_2011_, v___x_2019_);
v___x_2021_ = l_Lean_Expr_betaRev(v_arg_1987_, v___x_2020_, v_a_1986_, v_a_1986_);
lean_dec_ref(v___x_2020_);
v___x_2022_ = l_Lean_mkLambda(v___x_2005_, v___x_2006_, v___x_2017_, v___x_2021_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2022_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
lean_inc_ref(v_snd_1989_);
lean_inc_ref(v_e_x27_1984_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0(v___x_1988_, v_e_x27_1984_, v_snd_1989_, v___y_2015_, v___y_2023_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; uint8_t v_tag_2031_; 
v___x_2027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___closed__4));
v___x_2028_ = l_Lean_Expr_replaceFn(v_e_1990_, v___x_2027_);
v___x_2029_ = l_Lean_mkApp3(v___x_2028_, v_e_x27_1984_, v_snd_1989_, v___y_2003_);
v___x_2030_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2030_, 0, v___y_2025_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
lean_ctor_set_uint8(v___x_2030_, sizeof(void*)*2, v___x_1991_);
lean_ctor_set_uint8(v___x_2030_, sizeof(void*)*2 + 1, v_contextDependent_1992_);
v_tag_2031_ = 0;
struct lean_results_1 _res = {v___x_2030_, v_tag_2031_};
return _res;
}
else
{
uint8_t v_tag_2032_; 
lean_dec(v___y_2003_);
lean_dec_ref(v_e_1990_);
lean_dec_ref(v_snd_1989_);
lean_dec_ref(v_e_x27_1984_);
v_tag_2032_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2032_};
return _res;
}
}
else
{
uint8_t v_tag_2033_; 
lean_dec(v___y_2015_);
lean_dec(v___y_2003_);
lean_dec_ref(v_e_1990_);
lean_dec_ref(v_snd_1989_);
lean_dec_ref(v___x_1988_);
lean_dec_ref(v_e_x27_1984_);
v_tag_2033_ = 1;
struct lean_results_1 _res = {v___y_2023_, v_tag_2033_};
return _res;
}
}
else
{
uint8_t v_tag_2034_; 
lean_dec_ref(v___x_2011_);
lean_dec(v___y_2003_);
lean_dec_ref(v_e_1990_);
lean_dec_ref(v_snd_1989_);
lean_dec_ref(v___x_1988_);
lean_dec_ref(v_arg_1987_);
lean_dec_ref(v_e_x27_1984_);
lean_dec_ref(v_arg_1983_);
v_tag_2034_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2034_};
return _res;
}
}
else
{
uint8_t v_tag_2035_; 
lean_dec_ref(v_e_1990_);
lean_dec_ref(v_snd_1989_);
lean_dec_ref(v___x_1988_);
lean_dec_ref(v_arg_1987_);
lean_dec_ref(v_arg_1985_);
lean_dec_ref(v_e_x27_1984_);
lean_dec_ref(v_arg_1983_);
v_tag_2035_ = 1;
struct lean_results_1 _res = {v___y_2003_, v_tag_2035_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___boxed(lean_object** _args){
lean_object* v_proof_2036_ = _args[0];
lean_object* v_arg_2037_ = _args[1];
lean_object* v_e_x27_2038_ = _args[2];
lean_object* v_arg_2039_ = _args[3];
lean_object* v_a_2040_ = _args[4];
lean_object* v_arg_2041_ = _args[5];
lean_object* v___x_2042_ = _args[6];
lean_object* v_snd_2043_ = _args[7];
lean_object* v_e_2044_ = _args[8];
lean_object* v___x_2045_ = _args[9];
lean_object* v_contextDependent_2046_ = _args[10];
lean_object* v___y_2047_ = _args[11];
lean_object* v___y_2048_ = _args[12];
lean_object* v___y_2049_ = _args[13];
lean_object* v___y_2050_ = _args[14];
lean_object* v___y_2051_ = _args[15];
lean_object* v___y_2052_ = _args[16];
lean_object* v___y_2053_ = _args[17];
lean_object* v___y_2054_ = _args[18];
lean_object* v___y_2055_ = _args[19];
lean_object* v___y_2056_ = _args[20];
_start:
{
uint8_t v_a_28325__boxed_2057_; uint8_t v___x_28329__boxed_2058_; uint8_t v_contextDependent_28330__boxed_2059_; lean_object* v_res_2060_; 
v_a_28325__boxed_2057_ = lean_unbox(v_a_2040_);
v___x_28329__boxed_2058_ = lean_unbox(v___x_2045_);
v_contextDependent_28330__boxed_2059_ = lean_unbox(v_contextDependent_2046_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2(v_proof_2036_, v_arg_2037_, v_e_x27_2038_, v_arg_2039_, v_a_28325__boxed_2057_, v_arg_2041_, v___x_2042_, v_snd_2043_, v_e_2044_, v___x_28329__boxed_2058_, v_contextDependent_28330__boxed_2059_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
v_res_2060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2060_, 0, _res.v0);
}
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
return v_res_2060_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2067_ = lean_box(0);
v___x_2068_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__3));
v___x_2069_ = l_Lean_mkConst(v___x_2068_, v___x_2067_);
return v___x_2069_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2070_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__4);
v___x_2071_ = lean_unsigned_to_nat(1u);
v___x_2072_ = lean_mk_empty_array_with_capacity(v___x_2071_);
v___x_2073_ = lean_array_push(v___x_2072_, v___x_2070_);
return v___x_2073_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2080_ = lean_box(0);
v___x_2081_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__8));
v___x_2082_ = l_Lean_mkConst(v___x_2081_, v___x_2080_);
return v___x_2082_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10(void){
_start:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2083_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__9);
v___x_2084_ = lean_unsigned_to_nat(1u);
v___x_2085_ = lean_mk_empty_array_with_capacity(v___x_2084_);
v___x_2086_ = lean_array_push(v___x_2085_, v___x_2083_);
return v___x_2086_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0(uint8_t v___x_2095_, lean_object* v_e_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = l_Lean_Expr_cleanupAnnotations(v_e_2096_);
v___x_2111_ = l_Lean_Expr_isApp(v___x_2110_);
if (v___x_2111_ == 0)
{
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v___x_2112_; uint8_t v___x_2113_; 
v___x_2112_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2110_);
v___x_2113_ = l_Lean_Expr_isApp(v___x_2112_);
if (v___x_2113_ == 0)
{
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v___x_2114_; uint8_t v___x_2115_; 
v___x_2114_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2112_);
v___x_2115_ = l_Lean_Expr_isApp(v___x_2114_);
if (v___x_2115_ == 0)
{
lean_dec_ref(v___x_2114_);
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2114_);
v___x_2117_ = l_Lean_Expr_isApp(v___x_2116_);
if (v___x_2117_ == 0)
{
lean_dec_ref(v___x_2116_);
lean_dec_ref(v___x_2114_);
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2116_);
v___x_2119_ = l_Lean_Expr_isApp(v___x_2118_);
if (v___x_2119_ == 0)
{
lean_dec_ref(v___x_2118_);
lean_dec_ref(v___x_2116_);
lean_dec_ref(v___x_2114_);
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v___x_2120_; lean_object* v___x_2121_; uint8_t v___x_2122_; 
v___x_2120_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2118_);
v___x_2121_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__1));
v___x_2122_ = l_Lean_Expr_isConstOf(v___x_2120_, v___x_2121_);
if (v___x_2122_ == 0)
{
lean_dec_ref(v___x_2120_);
lean_dec_ref(v___x_2118_);
lean_dec_ref(v___x_2116_);
lean_dec_ref(v___x_2114_);
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2110_);
lean_dec_ref(v_e_2096_);
goto v___jp_2107_;
}
else
{
lean_object* v_arg_2123_; lean_object* v_arg_2124_; lean_object* v_arg_2125_; lean_object* v_arg_2126_; lean_object* v_arg_2127_; lean_object* v___x_2128_; 
v_arg_2123_ = lean_ctor_get(v___x_2110_, 1);
lean_inc_ref(v_arg_2123_);
lean_dec_ref(v___x_2110_);
v_arg_2124_ = lean_ctor_get(v___x_2112_, 1);
lean_inc_ref(v_arg_2124_);
lean_dec_ref(v___x_2112_);
v_arg_2125_ = lean_ctor_get(v___x_2114_, 1);
lean_inc_ref(v_arg_2125_);
lean_dec_ref(v___x_2114_);
v_arg_2126_ = lean_ctor_get(v___x_2116_, 1);
lean_inc_ref_n(v_arg_2126_, 2);
lean_dec_ref(v___x_2116_);
v_arg_2127_ = lean_ctor_get(v___x_2118_, 1);
lean_inc_ref(v_arg_2127_);
lean_dec_ref(v___x_2118_);
v___x_2128_ = lean_sym_simp(v_arg_2126_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
if (lean_ptr_tag(v___x_2128_) == 0)
{
lean_object* v_a_2129_; 
v_a_2129_ = lean_ctor_get(v___x_2128_, 0);
lean_inc(v_a_2129_);
lean_dec_ref_known(v___x_2128_, 1);
if (lean_obj_tag(v_a_2129_) == 0)
{
uint8_t v_contextDependent_2130_; lean_object* v___y_2131_; uint8_t v___y_2132_; 
lean_dec_ref(v_e_2096_);
v_contextDependent_2130_ = lean_ctor_get_uint8(v_a_2129_, 1);
lean_dec_ref_known(v_a_2129_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_2126_, v___y_2100_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
uint8_t v___x_2133_; 
v___x_2133_ = lean_unbox(v___y_2131_);
if (v___x_2133_ == 0)
{
lean_object* v___y_2134_; uint8_t v___y_2135_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_arg_2126_, v___y_2100_);
v___y_2134_ = _res.v0;
v___y_2135_ = _res.v1;
}
if (v___y_2135_ == 0)
{
uint8_t v___x_2136_; 
v___x_2136_ = lean_unbox(v___y_2134_);
lean_dec(v___y_2134_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; lean_object* v___f_2138_; lean_object* v___y_2139_; uint8_t v___y_2140_; 
lean_dec(v___y_2131_);
v___x_2137_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_2122_, v_contextDependent_2130_);
v___f_2138_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2138_, 0, v___x_2137_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable(v___x_2120_, v_arg_2127_, v_arg_2126_, v_arg_2125_, v_arg_2124_, v_arg_2123_, v___f_2138_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2139_ = _res.v0;
v___y_2140_ = _res.v1;
}
lean_dec_ref(v___x_2120_);
struct lean_results_1 _res = {v___y_2139_, v___y_2140_};
return _res;
}
else
{
lean_object* v___x_2141_; uint8_t v___x_2142_; uint8_t v___x_2143_; lean_object* v___x_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; 
lean_dec_ref(v_arg_2126_);
v___x_2141_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__5);
v___x_2142_ = lean_unbox(v___y_2131_);
v___x_2143_ = lean_unbox(v___y_2131_);
lean_inc_ref(v_arg_2123_);
v___x_2144_ = l_Lean_Expr_betaRev(v_arg_2123_, v___x_2141_, v___x_2142_, v___x_2143_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2144_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
if (v___y_2146_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; uint8_t v_tag_2153_; 
v___x_2147_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__6));
v___x_2148_ = l_Lean_Expr_constLevels_x21(v___x_2120_);
lean_dec_ref(v___x_2120_);
v___x_2149_ = l_Lean_mkConst(v___x_2147_, v___x_2148_);
v___x_2150_ = l_Lean_mkApp4(v___x_2149_, v_arg_2127_, v_arg_2125_, v_arg_2124_, v_arg_2123_);
v___x_2151_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2151_, 0, v___y_2145_);
lean_ctor_set(v___x_2151_, 1, v___x_2150_);
v___x_2152_ = lean_unbox(v___y_2131_);
lean_dec(v___y_2131_);
lean_ctor_set_uint8(v___x_2151_, sizeof(void*)*2, v___x_2152_);
lean_ctor_set_uint8(v___x_2151_, sizeof(void*)*2 + 1, v_contextDependent_2130_);
v_tag_2153_ = 0;
struct lean_results_1 _res = {v___x_2151_, v_tag_2153_};
return _res;
}
else
{
uint8_t v_tag_2154_; 
lean_dec(v___y_2131_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
v_tag_2154_ = 1;
struct lean_results_1 _res = {v___y_2145_, v_tag_2154_};
return _res;
}
}
}
else
{
uint8_t v_tag_2155_; 
lean_dec(v___y_2131_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
v_tag_2155_ = 1;
struct lean_results_1 _res = {v___y_2134_, v_tag_2155_};
return _res;
}
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___y_2158_; uint8_t v___y_2159_; 
lean_dec(v___y_2131_);
lean_dec_ref(v_arg_2126_);
v___x_2156_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__10);
lean_inc_ref(v_arg_2124_);
v___x_2157_ = l_Lean_Expr_betaRev(v_arg_2124_, v___x_2156_, v___x_2095_, v___x_2095_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2157_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2158_ = _res.v0;
v___y_2159_ = _res.v1;
}
if (v___y_2159_ == 0)
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; uint8_t v_tag_2165_; 
v___x_2160_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__11));
v___x_2161_ = l_Lean_Expr_constLevels_x21(v___x_2120_);
lean_dec_ref(v___x_2120_);
v___x_2162_ = l_Lean_mkConst(v___x_2160_, v___x_2161_);
v___x_2163_ = l_Lean_mkApp4(v___x_2162_, v_arg_2127_, v_arg_2125_, v_arg_2124_, v_arg_2123_);
v___x_2164_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2164_, 0, v___y_2158_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
lean_ctor_set_uint8(v___x_2164_, sizeof(void*)*2, v___x_2095_);
lean_ctor_set_uint8(v___x_2164_, sizeof(void*)*2 + 1, v_contextDependent_2130_);
v_tag_2165_ = 0;
struct lean_results_1 _res = {v___x_2164_, v_tag_2165_};
return _res;
}
else
{
uint8_t v_tag_2166_; 
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
v_tag_2166_ = 1;
struct lean_results_1 _res = {v___y_2158_, v_tag_2166_};
return _res;
}
}
}
else
{
uint8_t v_tag_2167_; 
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
v_tag_2167_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2167_};
return _res;
}
}
else
{
lean_object* v_e_x27_2168_; lean_object* v_proof_2169_; uint8_t v_contextDependent_2170_; lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2241_; 
v_e_x27_2168_ = lean_ctor_get(v_a_2129_, 0);
v_proof_2169_ = lean_ctor_get(v_a_2129_, 1);
v_contextDependent_2170_ = lean_ctor_get_uint8(v_a_2129_, sizeof(void*)*2 + 1);
v_isSharedCheck_2241_ = !lean_is_exclusive(v_a_2129_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2172_ = v_a_2129_;
v_isShared_2173_ = v_isSharedCheck_2241_;
goto v_resetjp_2171_;
}
else
{
lean_inc(v_proof_2169_);
lean_inc(v_e_x27_2168_);
lean_dec(v_a_2129_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2241_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
lean_object* v___y_2174_; uint8_t v___y_2175_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_2168_, v___y_2100_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
uint8_t v___x_2176_; 
v___x_2176_ = lean_unbox(v___y_2174_);
if (v___x_2176_ == 0)
{
lean_object* v___y_2177_; uint8_t v___y_2178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_x27_2168_, v___y_2100_);
v___y_2177_ = _res.v0;
v___y_2178_ = _res.v1;
}
lean_dec_ref(v_e_x27_2168_);
if (v___y_2178_ == 0)
{
uint8_t v___x_2179_; 
v___x_2179_ = lean_unbox(v___y_2177_);
if (v___x_2179_ == 0)
{
lean_object* v___y_2180_; uint8_t v___y_2181_; 
lean_dec(v___y_2174_);
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_inc_ref(v_arg_2125_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(v_arg_2125_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2180_ = _res.v0;
v___y_2181_ = _res.v1;
}
if (v___y_2181_ == 0)
{
lean_object* v_fst_2182_; 
v_fst_2182_ = lean_ctor_get(v___y_2180_, 0);
lean_inc(v_fst_2182_);
if (lean_obj_tag(v_fst_2182_) == 0)
{
uint8_t v_contextDependent_2183_; lean_object* v___x_2184_; lean_object* v___f_2185_; lean_object* v___y_2186_; uint8_t v___y_2187_; 
lean_dec(v___y_2180_);
lean_dec(v___y_2177_);
lean_dec_ref(v_e_2096_);
v_contextDependent_2183_ = lean_ctor_get_uint8(v_fst_2182_, 1);
lean_dec_ref_known(v_fst_2182_, 0);
v___x_2184_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_2122_, v_contextDependent_2183_);
v___f_2185_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2185_, 0, v___x_2184_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidable(v___x_2120_, v_arg_2127_, v_arg_2126_, v_arg_2125_, v_arg_2124_, v_arg_2123_, v___f_2185_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2186_ = _res.v0;
v___y_2187_ = _res.v1;
}
lean_dec_ref(v___x_2120_);
struct lean_results_1 _res = {v___y_2186_, v___y_2187_};
return _res;
}
else
{
lean_object* v_snd_2188_; lean_object* v_e_x27_2189_; lean_object* v_proof_2190_; uint8_t v_contextDependent_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___f_2196_; lean_object* v___y_2197_; uint8_t v___y_2198_; 
v_snd_2188_ = lean_ctor_get(v___y_2180_, 1);
lean_inc_n(v_snd_2188_, 2);
lean_dec(v___y_2180_);
v_e_x27_2189_ = lean_ctor_get(v_fst_2182_, 0);
lean_inc_ref_n(v_e_x27_2189_, 2);
v_proof_2190_ = lean_ctor_get(v_fst_2182_, 1);
lean_inc_ref_n(v_proof_2190_, 2);
v_contextDependent_2191_ = lean_ctor_get_uint8(v_fst_2182_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_2182_, 2);
v___x_2192_ = lean_unsigned_to_nat(4u);
v___x_2193_ = l_Lean_Expr_getBoundedAppFn(v___x_2192_, v_e_2096_);
v___x_2194_ = lean_box(v___x_2122_);
v___x_2195_ = lean_box(v_contextDependent_2191_);
lean_inc_ref(v_arg_2123_);
lean_inc_ref(v_arg_2124_);
lean_inc_ref(v_arg_2126_);
v___f_2196_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__2___boxed), 21, 11);
lean_closure_set(v___f_2196_, 0, v_proof_2190_);
lean_closure_set(v___f_2196_, 1, v_arg_2126_);
lean_closure_set(v___f_2196_, 2, v_e_x27_2189_);
lean_closure_set(v___f_2196_, 3, v_arg_2124_);
lean_closure_set(v___f_2196_, 4, v___y_2177_);
lean_closure_set(v___f_2196_, 5, v_arg_2123_);
lean_closure_set(v___f_2196_, 6, v___x_2193_);
lean_closure_set(v___f_2196_, 7, v_snd_2188_);
lean_closure_set(v___f_2196_, 8, v_e_2096_);
lean_closure_set(v___f_2196_, 9, v___x_2194_);
lean_closure_set(v___f_2196_, 10, v___x_2195_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDIteDecidableCongr(v___x_2120_, v_arg_2127_, v_arg_2126_, v_arg_2125_, v_arg_2124_, v_arg_2123_, v_e_x27_2189_, v_proof_2190_, v_snd_2188_, v___f_2196_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
lean_dec_ref(v___x_2120_);
struct lean_results_1 _res = {v___y_2197_, v___y_2198_};
return _res;
}
}
else
{
uint8_t v_tag_2199_; 
lean_dec(v___y_2177_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
lean_dec_ref(v_e_2096_);
v_tag_2199_ = 1;
struct lean_results_1 _res = {v___y_2180_, v_tag_2199_};
return _res;
}
}
else
{
lean_object* v___x_2200_; lean_object* v___y_2201_; uint8_t v___y_2202_; 
lean_dec(v___y_2177_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v___x_2120_);
lean_inc_ref(v_proof_2169_);
v___x_2200_ = l_Lean_Meta_mkOfEqFalseCore(v_arg_2126_, v_proof_2169_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_2200_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2201_ = _res.v0;
v___y_2202_ = _res.v1;
}
if (v___y_2202_ == 0)
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; uint8_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; 
v___x_2203_ = lean_unsigned_to_nat(1u);
v___x_2204_ = lean_mk_empty_array_with_capacity(v___x_2203_);
v___x_2205_ = lean_array_push(v___x_2204_, v___y_2201_);
v___x_2206_ = lean_unbox(v___y_2174_);
v___x_2207_ = lean_unbox(v___y_2174_);
v___x_2208_ = l_Lean_Expr_betaRev(v_arg_2123_, v___x_2205_, v___x_2206_, v___x_2207_);
lean_dec_ref(v___x_2205_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2208_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
if (v___y_2210_ == 0)
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2215_; 
v___x_2211_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__13));
v___x_2212_ = l_Lean_Expr_replaceFn(v_e_2096_, v___x_2211_);
v___x_2213_ = l_Lean_Expr_app___override(v___x_2212_, v_proof_2169_);
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 1, v___x_2213_);
lean_ctor_set(v___x_2172_, 0, v___y_2209_);
v___x_2215_ = v___x_2172_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___y_2209_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v___x_2213_);
v___x_2215_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
uint8_t v___x_2216_; uint8_t v_tag_2217_; 
v___x_2216_ = lean_unbox(v___y_2174_);
lean_dec(v___y_2174_);
lean_ctor_set_uint8(v___x_2215_, sizeof(void*)*2, v___x_2216_);
lean_ctor_set_uint8(v___x_2215_, sizeof(void*)*2 + 1, v_contextDependent_2170_);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v___x_2215_, v_tag_2217_};
return _res;
}
}
else
{
uint8_t v_tag_2219_; 
lean_dec(v___y_2174_);
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_e_2096_);
v_tag_2219_ = 1;
struct lean_results_1 _res = {v___y_2209_, v_tag_2219_};
return _res;
}
}
else
{
uint8_t v_tag_2220_; 
lean_dec(v___y_2174_);
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v_e_2096_);
v_tag_2220_ = 1;
struct lean_results_1 _res = {v___y_2201_, v_tag_2220_};
return _res;
}
}
}
else
{
uint8_t v_tag_2221_; 
lean_dec(v___y_2174_);
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
lean_dec_ref(v_e_2096_);
v_tag_2221_ = 1;
struct lean_results_1 _res = {v___y_2177_, v_tag_2221_};
return _res;
}
}
else
{
lean_object* v___x_2222_; lean_object* v___y_2223_; uint8_t v___y_2224_; 
lean_dec(v___y_2174_);
lean_dec_ref(v_e_x27_2168_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
lean_inc_ref(v_proof_2169_);
v___x_2222_ = l_Lean_Meta_mkOfEqTrueCore(v_arg_2126_, v_proof_2169_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_2222_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
if (v___y_2224_ == 0)
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___y_2229_; uint8_t v___y_2230_; 
v___x_2225_ = lean_unsigned_to_nat(1u);
v___x_2226_ = lean_mk_empty_array_with_capacity(v___x_2225_);
v___x_2227_ = lean_array_push(v___x_2226_, v___y_2223_);
v___x_2228_ = l_Lean_Expr_betaRev(v_arg_2124_, v___x_2227_, v___x_2095_, v___x_2095_);
lean_dec_ref(v___x_2227_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_2228_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
if (v___y_2230_ == 0)
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2235_; 
v___x_2231_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___closed__15));
v___x_2232_ = l_Lean_Expr_replaceFn(v_e_2096_, v___x_2231_);
v___x_2233_ = l_Lean_Expr_app___override(v___x_2232_, v_proof_2169_);
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 1, v___x_2233_);
lean_ctor_set(v___x_2172_, 0, v___y_2229_);
v___x_2235_ = v___x_2172_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v___y_2229_);
lean_ctor_set(v_reuseFailAlloc_2237_, 1, v___x_2233_);
lean_ctor_set_uint8(v_reuseFailAlloc_2237_, sizeof(void*)*2 + 1, v_contextDependent_2170_);
v___x_2235_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
uint8_t v_tag_2236_; 
lean_ctor_set_uint8(v___x_2235_, sizeof(void*)*2, v___x_2095_);
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___x_2235_, v_tag_2236_};
return _res;
}
}
else
{
uint8_t v_tag_2238_; 
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_e_2096_);
v_tag_2238_ = 1;
struct lean_results_1 _res = {v___y_2229_, v_tag_2238_};
return _res;
}
}
else
{
uint8_t v_tag_2239_; 
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_e_2096_);
v_tag_2239_ = 1;
struct lean_results_1 _res = {v___y_2223_, v_tag_2239_};
return _res;
}
}
}
else
{
uint8_t v_tag_2240_; 
lean_del_object(v___x_2172_);
lean_dec_ref(v_proof_2169_);
lean_dec_ref(v_e_x27_2168_);
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
lean_dec_ref(v_e_2096_);
v_tag_2240_ = 1;
struct lean_results_1 _res = {v___y_2174_, v_tag_2240_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_2127_);
lean_dec_ref(v_arg_2126_);
lean_dec_ref(v_arg_2125_);
lean_dec_ref(v_arg_2124_);
lean_dec_ref(v_arg_2123_);
lean_dec_ref(v___x_2120_);
lean_dec_ref(v_e_2096_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2128_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2128_);
lean_dec_ref(v___x_2128_);
return _res;
}
}
}
}
}
}
}
v___jp_2107_:
{
lean_object* v___x_2108_; uint8_t v_tag_2109_; 
v___x_2108_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2108_, 0, v___x_2095_);
lean_ctor_set_uint8(v___x_2108_, 1, v___x_2095_);
v_tag_2109_ = 0;
struct lean_results_1 _res = {v___x_2108_, v_tag_2109_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___boxed(lean_object* v___x_2242_, lean_object* v_e_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
uint8_t v___x_28572__boxed_2254_; lean_object* v_res_2255_; 
v___x_28572__boxed_2254_ = lean_unbox(v___x_2242_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0(v___x_28572__boxed_2254_, v_e_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
v_res_2255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2255_, 0, _res.v0);
}
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
return v_res_2255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv(lean_object* v_e_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v_numArgs_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v_numArgs_2267_ = l_Lean_Expr_getAppNumArgs(v_e_2256_);
v___x_2268_ = lean_unsigned_to_nat(5u);
v___x_2269_ = lean_nat_dec_lt(v_numArgs_2267_, v___x_2268_);
if (v___x_2269_ == 0)
{
lean_object* v___x_2270_; lean_object* v___f_2271_; lean_object* v___x_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
v___x_2270_ = lean_box(v___x_2269_);
v___f_2271_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2271_, 0, v___x_2270_);
v___x_2272_ = lean_nat_sub(v_numArgs_2267_, v___x_2268_);
lean_dec(v_numArgs_2267_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_2256_, v___x_2272_, v___f_2271_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
lean_dec(v___x_2272_);
struct lean_results_1 _res = {v___y_2273_, v___y_2274_};
return _res;
}
else
{
uint8_t v___x_2275_; lean_object* v___x_2276_; uint8_t v_tag_2277_; 
lean_dec(v_numArgs_2267_);
lean_dec_ref(v_e_2256_);
v___x_2275_ = 0;
v___x_2276_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2276_, 0, v___x_2269_);
lean_ctor_set_uint8(v___x_2276_, 1, v___x_2275_);
v_tag_2277_ = 0;
struct lean_results_1 _res = {v___x_2276_, v_tag_2277_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___boxed(lean_object* v_e_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_){
_start:
{
lean_object* v_res_2289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv(v_e_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_);
v_res_2289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2289_, 0, _res.v0);
}
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
lean_dec(v_a_2281_);
lean_dec_ref(v_a_2280_);
lean_dec(v_a_2279_);
return v_res_2289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_(){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2308_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_));
v___x_2309_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_));
v___x_2310_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(v___x_2308_, v___x_2309_, v___x_2310_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17____boxed(lean_object* v_a_2313_){
_start:
{
lean_object* v_res_2314_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_();
v_res_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2314_, 0, _res.v0);
}
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19_(){
_start:
{
lean_object* v___x_2316_; uint8_t v___x_2317_; lean_object* v___x_2318_; 
v___x_2316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17_));
v___x_2317_ = 0;
v___x_2318_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(v___x_2316_, v___x_2317_, v___x_2318_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19____boxed(lean_object* v_a_2321_){
_start:
{
lean_object* v_res_2322_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19_();
v_res_2322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2322_, 0, _res.v0);
}
return v_res_2322_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2(void){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2328_ = lean_box(0);
v___x_2329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__1));
v___x_2330_ = l_Lean_mkConst(v___x_2329_, v___x_2328_);
return v___x_2330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5(void){
_start:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2336_ = lean_box(0);
v___x_2337_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__4));
v___x_2338_ = l_Lean_mkConst(v___x_2337_, v___x_2336_);
return v___x_2338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable(lean_object* v_p_2339_, lean_object* v_inst_2340_, lean_object* v_instToMatch_2341_, lean_object* v_fallback_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v___y_2353_; uint8_t v___y_2354_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_instToMatch_2341_, v_a_2349_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
lean_object* v___x_2355_; uint8_t v___x_2356_; 
v___x_2355_ = l_Lean_Expr_cleanupAnnotations(v___y_2353_);
lean_dec(v___y_2353_);
v___x_2356_ = l_Lean_Expr_isApp(v___x_2355_);
if (v___x_2356_ == 0)
{
lean_object* v___x_2357_; 
lean_dec_ref(v___x_2355_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
lean_inc(v_a_2351_);
lean_inc_ref(v_a_2350_);
lean_inc(v_a_2349_);
lean_inc_ref(v_a_2348_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
lean_inc(v_a_2343_);
v___x_2357_ = lean_apply_10(v_fallback_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2357_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2357_);
lean_dec_ref(v___x_2357_);
return _res;
}
else
{
lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2358_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2355_);
v___x_2359_ = l_Lean_Expr_isApp(v___x_2358_);
if (v___x_2359_ == 0)
{
lean_object* v___x_2360_; 
lean_dec_ref(v___x_2358_);
lean_dec_ref(v___x_2355_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
lean_inc(v_a_2351_);
lean_inc_ref(v_a_2350_);
lean_inc(v_a_2349_);
lean_inc_ref(v_a_2348_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
lean_inc(v_a_2343_);
v___x_2360_ = lean_apply_10(v_fallback_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2360_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2360_);
lean_dec_ref(v___x_2360_);
return _res;
}
else
{
lean_object* v___x_2361_; uint8_t v___x_2362_; 
v___x_2361_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2358_);
v___x_2362_ = l_Lean_Expr_isApp(v___x_2361_);
if (v___x_2362_ == 0)
{
lean_object* v___x_2363_; 
lean_dec_ref(v___x_2361_);
lean_dec_ref(v___x_2358_);
lean_dec_ref(v___x_2355_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
lean_inc(v_a_2351_);
lean_inc_ref(v_a_2350_);
lean_inc(v_a_2349_);
lean_inc_ref(v_a_2348_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
lean_inc(v_a_2343_);
v___x_2363_ = lean_apply_10(v_fallback_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2363_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2363_);
lean_dec_ref(v___x_2363_);
return _res;
}
else
{
lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v___x_2364_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2361_);
lean_dec_ref(v___x_2361_);
v___x_2365_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_2366_ = l_Lean_Expr_isConstOf(v___x_2364_, v___x_2365_);
lean_dec_ref(v___x_2364_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; 
lean_dec_ref(v___x_2358_);
lean_dec_ref(v___x_2355_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
lean_inc(v_a_2351_);
lean_inc_ref(v_a_2350_);
lean_inc(v_a_2349_);
lean_inc_ref(v_a_2348_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
lean_inc(v_a_2343_);
v___x_2367_ = lean_apply_10(v_fallback_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2367_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2367_);
lean_dec_ref(v___x_2367_);
return _res;
}
else
{
lean_object* v_arg_2368_; lean_object* v_arg_2369_; lean_object* v___y_2370_; uint8_t v___y_2371_; 
v_arg_2368_ = lean_ctor_get(v___x_2355_, 1);
lean_inc_ref(v_arg_2368_);
lean_dec_ref(v___x_2355_);
v_arg_2369_ = lean_ctor_get(v___x_2358_, 1);
lean_inc_ref(v_arg_2369_);
lean_dec_ref(v___x_2358_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_2369_, v_a_2349_);
v___y_2370_ = _res.v0;
v___y_2371_ = _res.v1;
}
if (v___y_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2372_ = l_Lean_Expr_cleanupAnnotations(v___y_2370_);
lean_dec(v___y_2370_);
v___x_2373_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_2374_ = l_Lean_Expr_isConstOf(v___x_2372_, v___x_2373_);
if (v___x_2374_ == 0)
{
lean_object* v___x_2375_; uint8_t v___x_2376_; 
v___x_2375_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_2376_ = l_Lean_Expr_isConstOf(v___x_2372_, v___x_2375_);
lean_dec_ref(v___x_2372_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
lean_dec_ref(v_arg_2368_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
lean_inc(v_a_2351_);
lean_inc_ref(v_a_2350_);
lean_inc(v_a_2349_);
lean_inc_ref(v_a_2348_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
lean_inc(v_a_2343_);
v___x_2377_ = lean_apply_10(v_fallback_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2377_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2377_);
lean_dec_ref(v___x_2377_);
return _res;
}
else
{
lean_object* v___y_2378_; uint8_t v___y_2379_; 
lean_dec_ref(v_fallback_2342_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2346_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; uint8_t v_tag_2383_; 
v___x_2380_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__2);
v___x_2381_ = l_Lean_mkApp3(v___x_2380_, v_p_2339_, v_inst_2340_, v_arg_2368_);
v___x_2382_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2382_, 0, v___y_2378_);
lean_ctor_set(v___x_2382_, 1, v___x_2381_);
lean_ctor_set_uint8(v___x_2382_, sizeof(void*)*2, v___x_2374_);
lean_ctor_set_uint8(v___x_2382_, sizeof(void*)*2 + 1, v___x_2374_);
v_tag_2383_ = 0;
struct lean_results_1 _res = {v___x_2382_, v_tag_2383_};
return _res;
}
else
{
uint8_t v_tag_2384_; 
lean_dec_ref(v_arg_2368_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
v_tag_2384_ = 1;
struct lean_results_1 _res = {v___y_2378_, v_tag_2384_};
return _res;
}
}
}
else
{
lean_object* v___y_2385_; uint8_t v___y_2386_; 
lean_dec_ref(v___x_2372_);
lean_dec_ref(v_fallback_2342_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2346_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; uint8_t v___x_2389_; lean_object* v___x_2390_; uint8_t v_tag_2391_; 
v___x_2387_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___closed__5);
v___x_2388_ = l_Lean_mkApp3(v___x_2387_, v_p_2339_, v_inst_2340_, v_arg_2368_);
v___x_2389_ = 0;
v___x_2390_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2390_, 0, v___y_2385_);
lean_ctor_set(v___x_2390_, 1, v___x_2388_);
lean_ctor_set_uint8(v___x_2390_, sizeof(void*)*2, v___x_2389_);
lean_ctor_set_uint8(v___x_2390_, sizeof(void*)*2 + 1, v___x_2389_);
v_tag_2391_ = 0;
struct lean_results_1 _res = {v___x_2390_, v_tag_2391_};
return _res;
}
else
{
uint8_t v_tag_2392_; 
lean_dec_ref(v_arg_2368_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
v_tag_2392_ = 1;
struct lean_results_1 _res = {v___y_2385_, v_tag_2392_};
return _res;
}
}
}
else
{
uint8_t v_tag_2393_; 
lean_dec_ref(v_arg_2368_);
lean_dec_ref(v_fallback_2342_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
v_tag_2393_ = 1;
struct lean_results_1 _res = {v___y_2370_, v_tag_2393_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2394_; 
lean_dec_ref(v_fallback_2342_);
lean_dec_ref(v_inst_2340_);
lean_dec_ref(v_p_2339_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2353_, v_tag_2394_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable___boxed(lean_object* v_p_2395_, lean_object* v_inst_2396_, lean_object* v_instToMatch_2397_, lean_object* v_fallback_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_){
_start:
{
lean_object* v_res_2409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable(v_p_2395_, v_inst_2396_, v_instToMatch_2397_, v_fallback_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_);
v_res_2409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2409_, 0, _res.v0);
}
lean_dec(v_a_2407_);
lean_dec_ref(v_a_2406_);
lean_dec(v_a_2405_);
lean_dec_ref(v_a_2404_);
lean_dec(v_a_2403_);
lean_dec_ref(v_a_2402_);
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_a_2399_);
return v_res_2409_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2(void){
_start:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2415_ = lean_box(0);
v___x_2416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__1));
v___x_2417_ = l_Lean_mkConst(v___x_2416_, v___x_2415_);
return v___x_2417_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v___x_2423_ = lean_box(0);
v___x_2424_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__4));
v___x_2425_ = l_Lean_mkConst(v___x_2424_, v___x_2423_);
return v___x_2425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr(lean_object* v_p_2426_, lean_object* v_p_x27_2427_, lean_object* v_h_2428_, lean_object* v_inst_2429_, lean_object* v_inst_x27_2430_, lean_object* v_fallback_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v___y_2442_; uint8_t v___y_2443_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_inst_x27_2430_, v_a_2438_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
if (v___y_2443_ == 0)
{
lean_object* v___x_2444_; uint8_t v___x_2445_; 
v___x_2444_ = l_Lean_Expr_cleanupAnnotations(v___y_2442_);
lean_dec(v___y_2442_);
v___x_2445_ = l_Lean_Expr_isApp(v___x_2444_);
if (v___x_2445_ == 0)
{
lean_object* v___x_2446_; 
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
lean_inc(v_a_2440_);
lean_inc_ref(v_a_2439_);
lean_inc(v_a_2438_);
lean_inc_ref(v_a_2437_);
lean_inc(v_a_2436_);
lean_inc_ref(v_a_2435_);
lean_inc(v_a_2434_);
lean_inc_ref(v_a_2433_);
lean_inc(v_a_2432_);
v___x_2446_ = lean_apply_10(v_fallback_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2446_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2446_);
lean_dec_ref(v___x_2446_);
return _res;
}
else
{
lean_object* v___x_2447_; uint8_t v___x_2448_; 
v___x_2447_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2444_);
v___x_2448_ = l_Lean_Expr_isApp(v___x_2447_);
if (v___x_2448_ == 0)
{
lean_object* v___x_2449_; 
lean_dec_ref(v___x_2447_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
lean_inc(v_a_2440_);
lean_inc_ref(v_a_2439_);
lean_inc(v_a_2438_);
lean_inc_ref(v_a_2437_);
lean_inc(v_a_2436_);
lean_inc_ref(v_a_2435_);
lean_inc(v_a_2434_);
lean_inc_ref(v_a_2433_);
lean_inc(v_a_2432_);
v___x_2449_ = lean_apply_10(v_fallback_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2449_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2449_);
lean_dec_ref(v___x_2449_);
return _res;
}
else
{
lean_object* v___x_2450_; uint8_t v___x_2451_; 
v___x_2450_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2447_);
v___x_2451_ = l_Lean_Expr_isApp(v___x_2450_);
if (v___x_2451_ == 0)
{
lean_object* v___x_2452_; 
lean_dec_ref(v___x_2450_);
lean_dec_ref(v___x_2447_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
lean_inc(v_a_2440_);
lean_inc_ref(v_a_2439_);
lean_inc(v_a_2438_);
lean_inc_ref(v_a_2437_);
lean_inc(v_a_2436_);
lean_inc_ref(v_a_2435_);
lean_inc(v_a_2434_);
lean_inc_ref(v_a_2433_);
lean_inc(v_a_2432_);
v___x_2452_ = lean_apply_10(v_fallback_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2452_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2452_);
lean_dec_ref(v___x_2452_);
return _res;
}
else
{
lean_object* v___x_2453_; lean_object* v___x_2454_; uint8_t v___x_2455_; 
v___x_2453_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2450_);
lean_dec_ref(v___x_2450_);
v___x_2454_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__1));
v___x_2455_ = l_Lean_Expr_isConstOf(v___x_2453_, v___x_2454_);
lean_dec_ref(v___x_2453_);
if (v___x_2455_ == 0)
{
lean_object* v___x_2456_; 
lean_dec_ref(v___x_2447_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
lean_inc(v_a_2440_);
lean_inc_ref(v_a_2439_);
lean_inc(v_a_2438_);
lean_inc_ref(v_a_2437_);
lean_inc(v_a_2436_);
lean_inc_ref(v_a_2435_);
lean_inc(v_a_2434_);
lean_inc_ref(v_a_2433_);
lean_inc(v_a_2432_);
v___x_2456_ = lean_apply_10(v_fallback_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2456_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2456_);
lean_dec_ref(v___x_2456_);
return _res;
}
else
{
lean_object* v_arg_2457_; lean_object* v_arg_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; 
v_arg_2457_ = lean_ctor_get(v___x_2444_, 1);
lean_inc_ref(v_arg_2457_);
lean_dec_ref(v___x_2444_);
v_arg_2458_ = lean_ctor_get(v___x_2447_, 1);
lean_inc_ref(v_arg_2458_);
lean_dec_ref(v___x_2447_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_2458_, v_a_2438_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
if (v___y_2460_ == 0)
{
lean_object* v___x_2461_; lean_object* v___x_2462_; uint8_t v___x_2463_; 
v___x_2461_ = l_Lean_Expr_cleanupAnnotations(v___y_2459_);
lean_dec(v___y_2459_);
v___x_2462_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__4));
v___x_2463_ = l_Lean_Expr_isConstOf(v___x_2461_, v___x_2462_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; uint8_t v___x_2465_; 
v___x_2464_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchIteDecidable___closed__6));
v___x_2465_ = l_Lean_Expr_isConstOf(v___x_2461_, v___x_2464_);
lean_dec_ref(v___x_2461_);
if (v___x_2465_ == 0)
{
lean_object* v___x_2466_; 
lean_dec_ref(v_arg_2457_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
lean_inc(v_a_2440_);
lean_inc_ref(v_a_2439_);
lean_inc(v_a_2438_);
lean_inc_ref(v_a_2437_);
lean_inc(v_a_2436_);
lean_inc_ref(v_a_2435_);
lean_inc(v_a_2434_);
lean_inc_ref(v_a_2433_);
lean_inc(v_a_2432_);
v___x_2466_ = lean_apply_10(v_fallback_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2466_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2466_);
lean_dec_ref(v___x_2466_);
return _res;
}
else
{
lean_object* v___y_2467_; uint8_t v___y_2468_; 
lean_dec_ref(v_fallback_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2435_);
v___y_2467_ = _res.v0;
v___y_2468_ = _res.v1;
}
if (v___y_2468_ == 0)
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; uint8_t v_tag_2472_; 
v___x_2469_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__2);
v___x_2470_ = l_Lean_mkApp5(v___x_2469_, v_p_2426_, v_p_x27_2427_, v_h_2428_, v_inst_2429_, v_arg_2457_);
v___x_2471_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2471_, 0, v___y_2467_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
lean_ctor_set_uint8(v___x_2471_, sizeof(void*)*2, v___x_2463_);
lean_ctor_set_uint8(v___x_2471_, sizeof(void*)*2 + 1, v___x_2463_);
v_tag_2472_ = 0;
struct lean_results_1 _res = {v___x_2471_, v_tag_2472_};
return _res;
}
else
{
uint8_t v_tag_2473_; 
lean_dec_ref(v_arg_2457_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
v_tag_2473_ = 1;
struct lean_results_1 _res = {v___y_2467_, v_tag_2473_};
return _res;
}
}
}
else
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
lean_dec_ref(v___x_2461_);
lean_dec_ref(v_fallback_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2435_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
lean_object* v___x_2476_; lean_object* v___x_2477_; uint8_t v___x_2478_; lean_object* v___x_2479_; uint8_t v_tag_2480_; 
v___x_2476_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___closed__5);
v___x_2477_ = l_Lean_mkApp5(v___x_2476_, v_p_2426_, v_p_x27_2427_, v_h_2428_, v_inst_2429_, v_arg_2457_);
v___x_2478_ = 0;
v___x_2479_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2479_, 0, v___y_2474_);
lean_ctor_set(v___x_2479_, 1, v___x_2477_);
lean_ctor_set_uint8(v___x_2479_, sizeof(void*)*2, v___x_2478_);
lean_ctor_set_uint8(v___x_2479_, sizeof(void*)*2 + 1, v___x_2478_);
v_tag_2480_ = 0;
struct lean_results_1 _res = {v___x_2479_, v_tag_2480_};
return _res;
}
else
{
uint8_t v_tag_2481_; 
lean_dec_ref(v_arg_2457_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2481_};
return _res;
}
}
}
else
{
uint8_t v_tag_2482_; 
lean_dec_ref(v_arg_2457_);
lean_dec_ref(v_fallback_2431_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
v_tag_2482_ = 1;
struct lean_results_1 _res = {v___y_2459_, v_tag_2482_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2483_; 
lean_dec_ref(v_fallback_2431_);
lean_dec_ref(v_inst_2429_);
lean_dec_ref(v_h_2428_);
lean_dec_ref(v_p_x27_2427_);
lean_dec_ref(v_p_2426_);
v_tag_2483_ = 1;
struct lean_results_1 _res = {v___y_2442_, v_tag_2483_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr___boxed(lean_object* v_p_2484_, lean_object* v_p_x27_2485_, lean_object* v_h_2486_, lean_object* v_inst_2487_, lean_object* v_inst_x27_2488_, lean_object* v_fallback_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v_res_2500_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr(v_p_2484_, v_p_x27_2485_, v_h_2486_, v_inst_2487_, v_inst_x27_2488_, v_fallback_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_, v_a_2497_, v_a_2498_);
v_res_2500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2500_, 0, _res.v0);
}
lean_dec(v_a_2498_);
lean_dec_ref(v_a_2497_);
lean_dec(v_a_2496_);
lean_dec_ref(v_a_2495_);
lean_dec(v_a_2494_);
lean_dec_ref(v_a_2493_);
lean_dec(v_a_2492_);
lean_dec_ref(v_a_2491_);
lean_dec(v_a_2490_);
return v_res_2500_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable(lean_object* v_p_2501_, lean_object* v_inst_2502_, lean_object* v_fallback_2503_, lean_object* v_a_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_){
_start:
{
lean_object* v___x_2514_; uint8_t v___x_2515_; lean_object* v___x_2516_; lean_object* v___f_2517_; lean_object* v___y_2518_; uint8_t v___y_2519_; 
v___x_2514_ = lean_unsigned_to_nat(0u);
v___x_2515_ = 5;
v___x_2516_ = lean_box(v___x_2515_);
lean_inc_ref(v_inst_2502_);
v___f_2517_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2517_, 0, v___x_2516_);
lean_closure_set(v___f_2517_, 1, v_inst_2502_);
lean_closure_set(v___f_2517_, 2, v___x_2514_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2517_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
if (v___y_2519_ == 0)
{
if (!lean_is_scalar(v___y_2518_))
{
lean_object* v_val_2541_; lean_object* v___y_2542_; uint8_t v___y_2543_; 
lean_dec_ref(v_fallback_2503_);
lean_dec_ref(v_inst_2502_);
lean_dec_ref(v_p_2501_);
v_val_2541_ = lean_ctor_get(v___y_2518_, 0);
lean_inc(v_val_2541_);
lean_dec_ref_known(v___y_2518_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2541_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; lean_object* v___x_2548_; uint8_t v_tag_2549_; 
v___x_2544_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_2545_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc(v___y_2542_);
v___x_2546_ = l_Lean_mkAppB(v___x_2544_, v___x_2545_, v___y_2542_);
v___x_2547_ = 0;
v___x_2548_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2548_, 0, v___y_2542_);
lean_ctor_set(v___x_2548_, 1, v___x_2546_);
lean_ctor_set_uint8(v___x_2548_, sizeof(void*)*2, v___x_2547_);
lean_ctor_set_uint8(v___x_2548_, sizeof(void*)*2 + 1, v___x_2547_);
v_tag_2549_ = 0;
struct lean_results_1 _res = {v___x_2548_, v_tag_2549_};
return _res;
}
else
{
uint8_t v_tag_2550_; 
v_tag_2550_ = 1;
struct lean_results_1 _res = {v___y_2542_, v_tag_2550_};
return _res;
}
}
else
{
lean_object* v___x_2520_; 
lean_inc_ref(v_inst_2502_);
v___x_2520_ = lean_sym_simp(v_inst_2502_, v_a_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
if (lean_ptr_tag(v___x_2520_) == 0)
{
lean_object* v_a_2521_; 
v_a_2521_ = lean_ctor_get(v___x_2520_, 0);
lean_inc(v_a_2521_);
lean_dec_ref_known(v___x_2520_, 1);
if (lean_obj_tag(v_a_2521_) == 0)
{
uint8_t v_contextDependent_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; 
v_contextDependent_2522_ = lean_ctor_get_uint8(v_a_2521_, 1);
lean_dec_ref_known(v_a_2521_, 0);
lean_inc_ref(v_inst_2502_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable(v_p_2501_, v_inst_2502_, v_inst_2502_, v_fallback_2503_, v_a_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
if (v___y_2524_ == 0)
{
uint8_t v___y_2526_; 
if (v_contextDependent_2522_ == 0)
{
struct lean_results_1 _res = {v___y_2523_, v___y_2524_};
return _res;
}
else
{
if (lean_obj_tag(v___y_2523_) == 0)
{
uint8_t v_contextDependent_2529_; 
v_contextDependent_2529_ = lean_ctor_get_uint8(v___y_2523_, 1);
v___y_2526_ = v_contextDependent_2529_;
goto v___jp_2525_;
}
else
{
uint8_t v_contextDependent_2530_; 
v_contextDependent_2530_ = lean_ctor_get_uint8(v___y_2523_, sizeof(void*)*2 + 1);
v___y_2526_ = v_contextDependent_2530_;
goto v___jp_2525_;
}
}
v___jp_2525_:
{
if (v___y_2526_ == 0)
{
lean_object* v___x_2527_; uint8_t v_tag_2528_; 
v___x_2527_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_2523_);
v_tag_2528_ = 0;
struct lean_results_1 _res = {v___x_2527_, v_tag_2528_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2523_, v___y_2524_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2523_, v___y_2524_};
return _res;
}
}
else
{
lean_object* v_e_x27_2531_; uint8_t v_contextDependent_2532_; lean_object* v___y_2533_; uint8_t v___y_2534_; 
v_e_x27_2531_ = lean_ctor_get(v_a_2521_, 0);
lean_inc_ref(v_e_x27_2531_);
v_contextDependent_2532_ = lean_ctor_get_uint8(v_a_2521_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_2521_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidable(v_p_2501_, v_inst_2502_, v_e_x27_2531_, v_fallback_2503_, v_a_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
if (v___y_2534_ == 0)
{
uint8_t v___y_2536_; 
if (v_contextDependent_2532_ == 0)
{
struct lean_results_1 _res = {v___y_2533_, v___y_2534_};
return _res;
}
else
{
if (lean_obj_tag(v___y_2533_) == 0)
{
uint8_t v_contextDependent_2539_; 
v_contextDependent_2539_ = lean_ctor_get_uint8(v___y_2533_, 1);
v___y_2536_ = v_contextDependent_2539_;
goto v___jp_2535_;
}
else
{
uint8_t v_contextDependent_2540_; 
v_contextDependent_2540_ = lean_ctor_get_uint8(v___y_2533_, sizeof(void*)*2 + 1);
v___y_2536_ = v_contextDependent_2540_;
goto v___jp_2535_;
}
}
v___jp_2535_:
{
if (v___y_2536_ == 0)
{
lean_object* v___x_2537_; uint8_t v_tag_2538_; 
v___x_2537_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_2533_);
v_tag_2538_ = 0;
struct lean_results_1 _res = {v___x_2537_, v_tag_2538_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2533_, v___y_2534_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2533_, v___y_2534_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_2503_);
lean_dec_ref(v_inst_2502_);
lean_dec_ref(v_p_2501_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2520_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2520_);
lean_dec_ref(v___x_2520_);
return _res;
}
}
}
else
{
uint8_t v_tag_2551_; 
lean_dec_ref(v_fallback_2503_);
lean_dec_ref(v_inst_2502_);
lean_dec_ref(v_p_2501_);
v_tag_2551_ = 1;
struct lean_results_1 _res = {v___y_2518_, v_tag_2551_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable___boxed(lean_object* v_p_2552_, lean_object* v_inst_2553_, lean_object* v_fallback_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_){
_start:
{
lean_object* v_res_2565_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable(v_p_2552_, v_inst_2553_, v_fallback_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_);
v_res_2565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2565_, 0, _res.v0);
}
lean_dec(v_a_2563_);
lean_dec_ref(v_a_2562_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
lean_dec(v_a_2555_);
return v_res_2565_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2(void){
_start:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
v___x_2571_ = lean_box(0);
v___x_2572_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__1));
v___x_2573_ = l_Lean_mkConst(v___x_2572_, v___x_2571_);
return v___x_2573_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr(lean_object* v_p_2574_, lean_object* v_p_x27_2575_, lean_object* v_h_2576_, lean_object* v_inst_2577_, lean_object* v_inst_x27_2578_, lean_object* v_fallback_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v___x_2590_; uint8_t v___x_2591_; lean_object* v___x_2592_; lean_object* v___f_2593_; lean_object* v___y_2594_; uint8_t v___y_2595_; 
v___x_2590_ = lean_unsigned_to_nat(0u);
v___x_2591_ = 5;
v___x_2592_ = lean_box(v___x_2591_);
lean_inc_ref(v_inst_x27_2578_);
v___f_2593_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidableCongr___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2593_, 0, v___x_2592_);
lean_closure_set(v___f_2593_, 1, v_inst_x27_2578_);
lean_closure_set(v___f_2593_, 2, v___x_2590_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2593_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2594_ = _res.v0;
v___y_2595_ = _res.v1;
}
if (v___y_2595_ == 0)
{
if (!lean_is_scalar(v___y_2594_))
{
lean_object* v_val_2617_; lean_object* v___y_2618_; uint8_t v___y_2619_; 
lean_dec_ref(v_fallback_2579_);
v_val_2617_ = lean_ctor_get(v___y_2594_, 0);
lean_inc(v_val_2617_);
lean_dec_ref_known(v___y_2594_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2617_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
if (v___y_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; lean_object* v___x_2626_; uint8_t v_tag_2627_; 
v___x_2620_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__8);
v___x_2621_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__10);
lean_inc_n(v___y_2618_, 2);
v___x_2622_ = l_Lean_mkAppB(v___x_2620_, v___x_2621_, v___y_2618_);
v___x_2623_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___closed__2);
v___x_2624_ = l_Lean_mkApp7(v___x_2623_, v_p_2574_, v_p_x27_2575_, v_h_2576_, v_inst_2577_, v_inst_x27_2578_, v___y_2618_, v___x_2622_);
v___x_2625_ = 0;
v___x_2626_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2626_, 0, v___y_2618_);
lean_ctor_set(v___x_2626_, 1, v___x_2624_);
lean_ctor_set_uint8(v___x_2626_, sizeof(void*)*2, v___x_2625_);
lean_ctor_set_uint8(v___x_2626_, sizeof(void*)*2 + 1, v___x_2625_);
v_tag_2627_ = 0;
struct lean_results_1 _res = {v___x_2626_, v_tag_2627_};
return _res;
}
else
{
uint8_t v_tag_2628_; 
lean_dec_ref(v_inst_x27_2578_);
lean_dec_ref(v_inst_2577_);
lean_dec_ref(v_h_2576_);
lean_dec_ref(v_p_x27_2575_);
lean_dec_ref(v_p_2574_);
v_tag_2628_ = 1;
struct lean_results_1 _res = {v___y_2618_, v_tag_2628_};
return _res;
}
}
else
{
lean_object* v___x_2596_; 
lean_inc_ref(v_inst_x27_2578_);
v___x_2596_ = lean_sym_simp(v_inst_x27_2578_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
if (lean_ptr_tag(v___x_2596_) == 0)
{
lean_object* v_a_2597_; 
v_a_2597_ = lean_ctor_get(v___x_2596_, 0);
lean_inc(v_a_2597_);
lean_dec_ref_known(v___x_2596_, 1);
if (lean_obj_tag(v_a_2597_) == 0)
{
uint8_t v_contextDependent_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v_contextDependent_2598_ = lean_ctor_get_uint8(v_a_2597_, 1);
lean_dec_ref_known(v_a_2597_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr(v_p_2574_, v_p_x27_2575_, v_h_2576_, v_inst_2577_, v_inst_x27_2578_, v_fallback_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
uint8_t v___y_2602_; 
if (v_contextDependent_2598_ == 0)
{
struct lean_results_1 _res = {v___y_2599_, v___y_2600_};
return _res;
}
else
{
if (lean_obj_tag(v___y_2599_) == 0)
{
uint8_t v_contextDependent_2605_; 
v_contextDependent_2605_ = lean_ctor_get_uint8(v___y_2599_, 1);
v___y_2602_ = v_contextDependent_2605_;
goto v___jp_2601_;
}
else
{
uint8_t v_contextDependent_2606_; 
v_contextDependent_2606_ = lean_ctor_get_uint8(v___y_2599_, sizeof(void*)*2 + 1);
v___y_2602_ = v_contextDependent_2606_;
goto v___jp_2601_;
}
}
v___jp_2601_:
{
if (v___y_2602_ == 0)
{
lean_object* v___x_2603_; uint8_t v_tag_2604_; 
v___x_2603_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_2599_);
v_tag_2604_ = 0;
struct lean_results_1 _res = {v___x_2603_, v_tag_2604_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2599_, v___y_2600_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2599_, v___y_2600_};
return _res;
}
}
else
{
lean_object* v_e_x27_2607_; uint8_t v_contextDependent_2608_; lean_object* v___y_2609_; uint8_t v___y_2610_; 
lean_dec_ref(v_inst_x27_2578_);
v_e_x27_2607_ = lean_ctor_get(v_a_2597_, 0);
lean_inc_ref(v_e_x27_2607_);
v_contextDependent_2608_ = lean_ctor_get_uint8(v_a_2597_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_2597_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_matchDecideDecidableCongr(v_p_2574_, v_p_x27_2575_, v_h_2576_, v_inst_2577_, v_e_x27_2607_, v_fallback_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
if (v___y_2610_ == 0)
{
uint8_t v___y_2612_; 
if (v_contextDependent_2608_ == 0)
{
struct lean_results_1 _res = {v___y_2609_, v___y_2610_};
return _res;
}
else
{
if (lean_obj_tag(v___y_2609_) == 0)
{
uint8_t v_contextDependent_2615_; 
v_contextDependent_2615_ = lean_ctor_get_uint8(v___y_2609_, 1);
v___y_2612_ = v_contextDependent_2615_;
goto v___jp_2611_;
}
else
{
uint8_t v_contextDependent_2616_; 
v_contextDependent_2616_ = lean_ctor_get_uint8(v___y_2609_, sizeof(void*)*2 + 1);
v___y_2612_ = v_contextDependent_2616_;
goto v___jp_2611_;
}
}
v___jp_2611_:
{
if (v___y_2612_ == 0)
{
lean_object* v___x_2613_; uint8_t v_tag_2614_; 
v___x_2613_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_2609_);
v_tag_2614_ = 0;
struct lean_results_1 _res = {v___x_2613_, v_tag_2614_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2609_, v___y_2610_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2609_, v___y_2610_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fallback_2579_);
lean_dec_ref(v_inst_x27_2578_);
lean_dec_ref(v_inst_2577_);
lean_dec_ref(v_h_2576_);
lean_dec_ref(v_p_x27_2575_);
lean_dec_ref(v_p_2574_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2596_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2596_);
lean_dec_ref(v___x_2596_);
return _res;
}
}
}
else
{
uint8_t v_tag_2629_; 
lean_dec_ref(v_fallback_2579_);
lean_dec_ref(v_inst_x27_2578_);
lean_dec_ref(v_inst_2577_);
lean_dec_ref(v_h_2576_);
lean_dec_ref(v_p_x27_2575_);
lean_dec_ref(v_p_2574_);
v_tag_2629_ = 1;
struct lean_results_1 _res = {v___y_2594_, v_tag_2629_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr___boxed(lean_object* v_p_2630_, lean_object* v_p_x27_2631_, lean_object* v_h_2632_, lean_object* v_inst_2633_, lean_object* v_inst_x27_2634_, lean_object* v_fallback_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v_res_2646_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr(v_p_2630_, v_p_x27_2631_, v_h_2632_, v_inst_2633_, v_inst_x27_2634_, v_fallback_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
v_res_2646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2646_, 0, _res.v0);
}
lean_dec(v_a_2644_);
lean_dec_ref(v_a_2643_);
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec(v_a_2640_);
lean_dec_ref(v_a_2639_);
lean_dec(v_a_2638_);
lean_dec_ref(v_a_2637_);
lean_dec(v_a_2636_);
return v_res_2646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2(lean_object* v___x_2648_, lean_object* v_e_x27_2649_, lean_object* v_snd_2650_, lean_object* v___x_2651_, lean_object* v___x_2652_, lean_object* v___x_2653_, lean_object* v_arg_2654_, lean_object* v_proof_2655_, lean_object* v_arg_2656_, uint8_t v___x_2657_, uint8_t v_contextDependent_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_2648_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_object* v___y_2671_; uint8_t v___y_2672_; 
lean_inc_ref(v_snd_2650_);
lean_inc_ref(v_e_x27_2649_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_spec__0_spec__0_spec__1___redArg(v___y_2669_, v_e_x27_2649_, v_snd_2650_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2671_ = _res.v0;
v___y_2672_ = _res.v1;
}
if (v___y_2672_ == 0)
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; uint8_t v_tag_2678_; 
v___x_2673_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___closed__0));
v___x_2674_ = l_Lean_Name_mkStr3(v___x_2651_, v___x_2652_, v___x_2673_);
v___x_2675_ = l_Lean_mkConst(v___x_2674_, v___x_2653_);
v___x_2676_ = l_Lean_mkApp5(v___x_2675_, v_arg_2654_, v_e_x27_2649_, v_proof_2655_, v_arg_2656_, v_snd_2650_);
v___x_2677_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2677_, 0, v___y_2671_);
lean_ctor_set(v___x_2677_, 1, v___x_2676_);
lean_ctor_set_uint8(v___x_2677_, sizeof(void*)*2, v___x_2657_);
lean_ctor_set_uint8(v___x_2677_, sizeof(void*)*2 + 1, v_contextDependent_2658_);
v_tag_2678_ = 0;
struct lean_results_1 _res = {v___x_2677_, v_tag_2678_};
return _res;
}
else
{
uint8_t v_tag_2679_; 
lean_dec_ref(v_arg_2656_);
lean_dec_ref(v_proof_2655_);
lean_dec_ref(v_arg_2654_);
lean_dec(v___x_2653_);
lean_dec_ref(v___x_2652_);
lean_dec_ref(v___x_2651_);
lean_dec_ref(v_snd_2650_);
lean_dec_ref(v_e_x27_2649_);
v_tag_2679_ = 1;
struct lean_results_1 _res = {v___y_2671_, v_tag_2679_};
return _res;
}
}
else
{
uint8_t v_tag_2680_; 
lean_dec_ref(v_arg_2656_);
lean_dec_ref(v_proof_2655_);
lean_dec_ref(v_arg_2654_);
lean_dec(v___x_2653_);
lean_dec_ref(v___x_2652_);
lean_dec_ref(v___x_2651_);
lean_dec_ref(v_snd_2650_);
lean_dec_ref(v_e_x27_2649_);
v_tag_2680_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2680_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___boxed(lean_object** _args){
lean_object* v___x_2681_ = _args[0];
lean_object* v_e_x27_2682_ = _args[1];
lean_object* v_snd_2683_ = _args[2];
lean_object* v___x_2684_ = _args[3];
lean_object* v___x_2685_ = _args[4];
lean_object* v___x_2686_ = _args[5];
lean_object* v_arg_2687_ = _args[6];
lean_object* v_proof_2688_ = _args[7];
lean_object* v_arg_2689_ = _args[8];
lean_object* v___x_2690_ = _args[9];
lean_object* v_contextDependent_2691_ = _args[10];
lean_object* v___y_2692_ = _args[11];
lean_object* v___y_2693_ = _args[12];
lean_object* v___y_2694_ = _args[13];
lean_object* v___y_2695_ = _args[14];
lean_object* v___y_2696_ = _args[15];
lean_object* v___y_2697_ = _args[16];
lean_object* v___y_2698_ = _args[17];
lean_object* v___y_2699_ = _args[18];
lean_object* v___y_2700_ = _args[19];
lean_object* v___y_2701_ = _args[20];
_start:
{
uint8_t v___x_18250__boxed_2702_; uint8_t v_contextDependent_18251__boxed_2703_; lean_object* v_res_2704_; 
v___x_18250__boxed_2702_ = lean_unbox(v___x_2690_);
v_contextDependent_18251__boxed_2703_ = lean_unbox(v_contextDependent_2691_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2(v___x_2681_, v_e_x27_2682_, v_snd_2683_, v___x_2684_, v___x_2685_, v___x_2686_, v_arg_2687_, v_proof_2688_, v_arg_2689_, v___x_18250__boxed_2702_, v_contextDependent_18251__boxed_2703_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_);
v_res_2704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2704_, 0, _res.v0);
}
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
return v_res_2704_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2708_ = lean_box(0);
v___x_2709_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__1));
v___x_2710_ = l_Lean_mkConst(v___x_2709_, v___x_2708_);
return v___x_2710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2714_ = lean_box(0);
v___x_2715_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__4));
v___x_2716_ = l_Lean_mkConst(v___x_2715_, v___x_2714_);
return v___x_2716_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8(void){
_start:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; 
v___x_2722_ = lean_box(0);
v___x_2723_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__7));
v___x_2724_ = l_Lean_mkConst(v___x_2723_, v___x_2722_);
return v___x_2724_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11(void){
_start:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2730_ = lean_box(0);
v___x_2731_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__10));
v___x_2732_ = l_Lean_mkConst(v___x_2731_, v___x_2730_);
return v___x_2732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0(uint8_t v___x_2733_, lean_object* v_e_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
lean_object* v___x_2748_; uint8_t v___x_2749_; 
v___x_2748_ = l_Lean_Expr_cleanupAnnotations(v_e_2734_);
v___x_2749_ = l_Lean_Expr_isApp(v___x_2748_);
if (v___x_2749_ == 0)
{
lean_dec_ref(v___x_2748_);
goto v___jp_2745_;
}
else
{
lean_object* v___x_2750_; uint8_t v___x_2751_; 
v___x_2750_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2748_);
v___x_2751_ = l_Lean_Expr_isApp(v___x_2750_);
if (v___x_2751_ == 0)
{
lean_dec_ref(v___x_2750_);
lean_dec_ref(v___x_2748_);
goto v___jp_2745_;
}
else
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; uint8_t v___x_2756_; 
v___x_2752_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2750_);
v___x_2753_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___lam__0___closed__0));
v___x_2754_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__0));
v___x_2755_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__1));
v___x_2756_ = l_Lean_Expr_isConstOf(v___x_2752_, v___x_2755_);
lean_dec_ref(v___x_2752_);
if (v___x_2756_ == 0)
{
lean_dec_ref(v___x_2750_);
lean_dec_ref(v___x_2748_);
goto v___jp_2745_;
}
else
{
lean_object* v_arg_2757_; lean_object* v_arg_2758_; lean_object* v___x_2759_; 
v_arg_2757_ = lean_ctor_get(v___x_2748_, 1);
lean_inc_ref(v_arg_2757_);
lean_dec_ref(v___x_2748_);
v_arg_2758_ = lean_ctor_get(v___x_2750_, 1);
lean_inc_ref_n(v_arg_2758_, 2);
lean_dec_ref(v___x_2750_);
v___x_2759_ = lean_sym_simp(v_arg_2758_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
if (lean_ptr_tag(v___x_2759_) == 0)
{
lean_object* v_a_2760_; 
v_a_2760_ = lean_ctor_get(v___x_2759_, 0);
lean_inc(v_a_2760_);
lean_dec_ref_known(v___x_2759_, 1);
if (lean_obj_tag(v_a_2760_) == 0)
{
uint8_t v_contextDependent_2761_; lean_object* v___y_2762_; uint8_t v___y_2763_; 
v_contextDependent_2761_ = lean_ctor_get_uint8(v_a_2760_, 1);
lean_dec_ref_known(v_a_2760_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_2758_, v___y_2738_);
v___y_2762_ = _res.v0;
v___y_2763_ = _res.v1;
}
if (v___y_2763_ == 0)
{
uint8_t v___x_2764_; 
v___x_2764_ = lean_unbox(v___y_2762_);
if (v___x_2764_ == 0)
{
lean_object* v___y_2765_; uint8_t v___y_2766_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_arg_2758_, v___y_2738_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
if (v___y_2766_ == 0)
{
uint8_t v___x_2767_; 
v___x_2767_ = lean_unbox(v___y_2765_);
lean_dec(v___y_2765_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; lean_object* v___f_2769_; 
lean_dec(v___y_2762_);
v___x_2768_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_2756_, v_contextDependent_2761_);
v___f_2769_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2769_, 0, v___x_2768_);
return l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable(v_arg_2758_, v_arg_2757_, v___f_2769_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
}
else
{
lean_object* v___y_2772_; uint8_t v___y_2773_; 
lean_dec_ref(v_arg_2758_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v___y_2738_);
v___y_2772_ = _res.v0;
v___y_2773_ = _res.v1;
}
if (v___y_2773_ == 0)
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; uint8_t v___x_2777_; uint8_t v_tag_2778_; 
v___x_2774_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__2);
v___x_2775_ = l_Lean_Expr_app___override(v___x_2774_, v_arg_2757_);
v___x_2776_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2776_, 0, v___y_2772_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
v___x_2777_ = lean_unbox(v___y_2762_);
lean_dec(v___y_2762_);
lean_ctor_set_uint8(v___x_2776_, sizeof(void*)*2, v___x_2777_);
lean_ctor_set_uint8(v___x_2776_, sizeof(void*)*2 + 1, v_contextDependent_2761_);
v_tag_2778_ = 0;
struct lean_results_1 _res = {v___x_2776_, v_tag_2778_};
return _res;
}
else
{
uint8_t v_tag_2779_; 
lean_dec(v___y_2762_);
lean_dec_ref(v_arg_2757_);
v_tag_2779_ = 1;
struct lean_results_1 _res = {v___y_2772_, v_tag_2779_};
return _res;
}
}
}
else
{
uint8_t v_tag_2780_; 
lean_dec(v___y_2762_);
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2780_ = 1;
struct lean_results_1 _res = {v___y_2765_, v_tag_2780_};
return _res;
}
}
else
{
lean_object* v___y_2781_; uint8_t v___y_2782_; 
lean_dec(v___y_2762_);
lean_dec_ref(v_arg_2758_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v___y_2738_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
if (v___y_2782_ == 0)
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; uint8_t v_tag_2786_; 
v___x_2783_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__5);
v___x_2784_ = l_Lean_Expr_app___override(v___x_2783_, v_arg_2757_);
v___x_2785_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2785_, 0, v___y_2781_);
lean_ctor_set(v___x_2785_, 1, v___x_2784_);
lean_ctor_set_uint8(v___x_2785_, sizeof(void*)*2, v___x_2733_);
lean_ctor_set_uint8(v___x_2785_, sizeof(void*)*2 + 1, v_contextDependent_2761_);
v_tag_2786_ = 0;
struct lean_results_1 _res = {v___x_2785_, v_tag_2786_};
return _res;
}
else
{
uint8_t v_tag_2787_; 
lean_dec_ref(v_arg_2757_);
v_tag_2787_ = 1;
struct lean_results_1 _res = {v___y_2781_, v_tag_2787_};
return _res;
}
}
}
else
{
uint8_t v_tag_2788_; 
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2788_ = 1;
struct lean_results_1 _res = {v___y_2762_, v_tag_2788_};
return _res;
}
}
else
{
lean_object* v_e_x27_2789_; lean_object* v_proof_2790_; uint8_t v_contextDependent_2791_; lean_object* v___x_2793_; uint8_t v_isShared_2794_; uint8_t v_isSharedCheck_2842_; 
v_e_x27_2789_ = lean_ctor_get(v_a_2760_, 0);
v_proof_2790_ = lean_ctor_get(v_a_2760_, 1);
v_contextDependent_2791_ = lean_ctor_get_uint8(v_a_2760_, sizeof(void*)*2 + 1);
v_isSharedCheck_2842_ = !lean_is_exclusive(v_a_2760_);
if (v_isSharedCheck_2842_ == 0)
{
v___x_2793_ = v_a_2760_;
v_isShared_2794_ = v_isSharedCheck_2842_;
goto v_resetjp_2792_;
}
else
{
lean_inc(v_proof_2790_);
lean_inc(v_e_x27_2789_);
lean_dec(v_a_2760_);
v___x_2793_ = lean_box(0);
v_isShared_2794_ = v_isSharedCheck_2842_;
goto v_resetjp_2792_;
}
v_resetjp_2792_:
{
lean_object* v___y_2795_; uint8_t v___y_2796_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_2789_, v___y_2738_);
v___y_2795_ = _res.v0;
v___y_2796_ = _res.v1;
}
if (v___y_2796_ == 0)
{
uint8_t v___x_2797_; 
v___x_2797_ = lean_unbox(v___y_2795_);
if (v___x_2797_ == 0)
{
lean_object* v___y_2798_; uint8_t v___y_2799_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_x27_2789_, v___y_2738_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
lean_dec_ref(v_e_x27_2789_);
if (v___y_2799_ == 0)
{
uint8_t v___x_2800_; 
v___x_2800_ = lean_unbox(v___y_2798_);
lean_dec(v___y_2798_);
if (v___x_2800_ == 0)
{
lean_object* v___y_2801_; uint8_t v___y_2802_; 
lean_dec(v___y_2795_);
lean_del_object(v___x_2793_);
lean_dec_ref(v_proof_2790_);
lean_inc_ref(v_arg_2757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance(v_arg_2757_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
v___y_2801_ = _res.v0;
v___y_2802_ = _res.v1;
}
if (v___y_2802_ == 0)
{
lean_object* v_fst_2803_; 
v_fst_2803_ = lean_ctor_get(v___y_2801_, 0);
lean_inc(v_fst_2803_);
if (lean_obj_tag(v_fst_2803_) == 0)
{
uint8_t v_contextDependent_2804_; lean_object* v___x_2805_; lean_object* v___f_2806_; 
lean_dec(v___y_2801_);
v_contextDependent_2804_ = lean_ctor_get_uint8(v_fst_2803_, 1);
lean_dec_ref_known(v_fst_2803_, 0);
v___x_2805_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_2756_, v_contextDependent_2804_);
v___f_2806_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2806_, 0, v___x_2805_);
return l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidable(v_arg_2758_, v_arg_2757_, v___f_2806_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
}
else
{
lean_object* v_snd_2809_; lean_object* v_e_x27_2810_; lean_object* v_proof_2811_; uint8_t v_contextDependent_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___f_2817_; 
v_snd_2809_ = lean_ctor_get(v___y_2801_, 1);
lean_inc_n(v_snd_2809_, 2);
lean_dec(v___y_2801_);
v_e_x27_2810_ = lean_ctor_get(v_fst_2803_, 0);
lean_inc_ref_n(v_e_x27_2810_, 2);
v_proof_2811_ = lean_ctor_get(v_fst_2803_, 1);
lean_inc_ref_n(v_proof_2811_, 2);
v_contextDependent_2812_ = lean_ctor_get_uint8(v_fst_2803_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_2803_, 2);
v___x_2813_ = lean_box(0);
v___x_2814_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchIteDecidable___closed__2);
v___x_2815_ = lean_box(v___x_2756_);
v___x_2816_ = lean_box(v_contextDependent_2812_);
lean_inc_ref(v_arg_2757_);
lean_inc_ref(v_arg_2758_);
v___f_2817_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__2___boxed), 21, 11);
lean_closure_set(v___f_2817_, 0, v___x_2814_);
lean_closure_set(v___f_2817_, 1, v_e_x27_2810_);
lean_closure_set(v___f_2817_, 2, v_snd_2809_);
lean_closure_set(v___f_2817_, 3, v___x_2753_);
lean_closure_set(v___f_2817_, 4, v___x_2754_);
lean_closure_set(v___f_2817_, 5, v___x_2813_);
lean_closure_set(v___f_2817_, 6, v_arg_2758_);
lean_closure_set(v___f_2817_, 7, v_proof_2811_);
lean_closure_set(v___f_2817_, 8, v_arg_2757_);
lean_closure_set(v___f_2817_, 9, v___x_2815_);
lean_closure_set(v___f_2817_, 10, v___x_2816_);
return l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpAndMatchDecideDecidableCongr(v_arg_2758_, v_e_x27_2810_, v_proof_2811_, v_arg_2757_, v_snd_2809_, v___f_2817_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
}
}
else
{
uint8_t v_tag_2820_; 
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2820_ = 1;
struct lean_results_1 _res = {v___y_2801_, v_tag_2820_};
return _res;
}
}
else
{
lean_object* v___y_2821_; uint8_t v___y_2822_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v___y_2738_);
v___y_2821_ = _res.v0;
v___y_2822_ = _res.v1;
}
if (v___y_2822_ == 0)
{
lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2826_; 
v___x_2823_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__8);
v___x_2824_ = l_Lean_mkApp3(v___x_2823_, v_arg_2758_, v_arg_2757_, v_proof_2790_);
if (v_isShared_2794_ == 0)
{
lean_ctor_set(v___x_2793_, 1, v___x_2824_);
lean_ctor_set(v___x_2793_, 0, v___y_2821_);
v___x_2826_ = v___x_2793_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___y_2821_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
uint8_t v___x_2827_; uint8_t v_tag_2828_; 
v___x_2827_ = lean_unbox(v___y_2795_);
lean_dec(v___y_2795_);
lean_ctor_set_uint8(v___x_2826_, sizeof(void*)*2, v___x_2827_);
lean_ctor_set_uint8(v___x_2826_, sizeof(void*)*2 + 1, v_contextDependent_2791_);
v_tag_2828_ = 0;
struct lean_results_1 _res = {v___x_2826_, v_tag_2828_};
return _res;
}
}
else
{
uint8_t v_tag_2830_; 
lean_dec(v___y_2795_);
lean_del_object(v___x_2793_);
lean_dec_ref(v_proof_2790_);
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2830_ = 1;
struct lean_results_1 _res = {v___y_2821_, v_tag_2830_};
return _res;
}
}
}
else
{
uint8_t v_tag_2831_; 
lean_dec(v___y_2795_);
lean_del_object(v___x_2793_);
lean_dec_ref(v_proof_2790_);
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2831_ = 1;
struct lean_results_1 _res = {v___y_2798_, v_tag_2831_};
return _res;
}
}
else
{
lean_object* v___y_2832_; uint8_t v___y_2833_; 
lean_dec(v___y_2795_);
lean_dec_ref(v_e_x27_2789_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v___y_2738_);
v___y_2832_ = _res.v0;
v___y_2833_ = _res.v1;
}
if (v___y_2833_ == 0)
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2837_; 
v___x_2834_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11, &l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___closed__11);
v___x_2835_ = l_Lean_mkApp3(v___x_2834_, v_arg_2758_, v_arg_2757_, v_proof_2790_);
if (v_isShared_2794_ == 0)
{
lean_ctor_set(v___x_2793_, 1, v___x_2835_);
lean_ctor_set(v___x_2793_, 0, v___y_2832_);
v___x_2837_ = v___x_2793_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v___y_2832_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v___x_2835_);
lean_ctor_set_uint8(v_reuseFailAlloc_2839_, sizeof(void*)*2 + 1, v_contextDependent_2791_);
v___x_2837_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
uint8_t v_tag_2838_; 
lean_ctor_set_uint8(v___x_2837_, sizeof(void*)*2, v___x_2733_);
v_tag_2838_ = 0;
struct lean_results_1 _res = {v___x_2837_, v_tag_2838_};
return _res;
}
}
else
{
uint8_t v_tag_2840_; 
lean_del_object(v___x_2793_);
lean_dec_ref(v_proof_2790_);
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2840_ = 1;
struct lean_results_1 _res = {v___y_2832_, v_tag_2840_};
return _res;
}
}
}
else
{
uint8_t v_tag_2841_; 
lean_del_object(v___x_2793_);
lean_dec_ref(v_proof_2790_);
lean_dec_ref(v_e_x27_2789_);
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
v_tag_2841_ = 1;
struct lean_results_1 _res = {v___y_2795_, v_tag_2841_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_2758_);
lean_dec_ref(v_arg_2757_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2759_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2759_);
lean_dec_ref(v___x_2759_);
return _res;
}
}
}
}
v___jp_2745_:
{
lean_object* v___x_2746_; uint8_t v_tag_2747_; 
v___x_2746_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2746_, 0, v___x_2733_);
lean_ctor_set_uint8(v___x_2746_, 1, v___x_2733_);
v_tag_2747_ = 0;
struct lean_results_1 _res = {v___x_2746_, v_tag_2747_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___boxed(lean_object* v___x_2843_, lean_object* v_e_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_){
_start:
{
uint8_t v___x_18435__boxed_2855_; lean_object* v_res_2856_; 
v___x_18435__boxed_2855_ = lean_unbox(v___x_2843_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0(v___x_18435__boxed_2855_, v_e_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_);
v_res_2856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2856_, 0, _res.v0);
}
lean_dec(v___y_2853_);
lean_dec_ref(v___y_2852_);
lean_dec(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec_ref(v_e_2844_);
return v_res_2856_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv(lean_object* v_e_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_){
_start:
{
lean_object* v_numArgs_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; 
v_numArgs_2868_ = l_Lean_Expr_getAppNumArgs(v_e_2857_);
v___x_2869_ = lean_unsigned_to_nat(2u);
v___x_2870_ = lean_nat_dec_lt(v_numArgs_2868_, v___x_2869_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2871_; lean_object* v___f_2872_; lean_object* v___x_2873_; lean_object* v___y_2874_; uint8_t v___y_2875_; 
v___x_2871_ = lean_box(v___x_2870_);
v___f_2872_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2872_, 0, v___x_2871_);
v___x_2873_ = lean_nat_sub(v_numArgs_2868_, v___x_2869_);
lean_dec(v_numArgs_2868_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_2857_, v___x_2873_, v___f_2872_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
lean_dec(v___x_2873_);
struct lean_results_1 _res = {v___y_2874_, v___y_2875_};
return _res;
}
else
{
uint8_t v___x_2876_; lean_object* v___x_2877_; uint8_t v_tag_2878_; 
lean_dec(v_numArgs_2868_);
lean_dec_ref(v_e_2857_);
v___x_2876_ = 0;
v___x_2877_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2877_, 0, v___x_2870_);
lean_ctor_set_uint8(v___x_2877_, 1, v___x_2876_);
v_tag_2878_ = 0;
struct lean_results_1 _res = {v___x_2877_, v_tag_2878_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___boxed(lean_object* v_e_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_){
_start:
{
lean_object* v_res_2890_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv(v_e_2879_, v_a_2880_, v_a_2881_, v_a_2882_, v_a_2883_, v_a_2884_, v_a_2885_, v_a_2886_, v_a_2887_, v_a_2888_);
v_res_2890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2890_, 0, _res.v0);
}
lean_dec(v_a_2888_);
lean_dec_ref(v_a_2887_);
lean_dec(v_a_2886_);
lean_dec_ref(v_a_2885_);
lean_dec(v_a_2884_);
lean_dec_ref(v_a_2883_);
lean_dec(v_a_2882_);
lean_dec_ref(v_a_2881_);
lean_dec(v_a_2880_);
return v_res_2890_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_(){
_start:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; 
v___x_2906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_));
v___x_2907_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__3_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_));
v___x_2908_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(v___x_2906_, v___x_2907_, v___x_2908_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14____boxed(lean_object* v_a_2911_){
_start:
{
lean_object* v_res_2912_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_();
v_res_2912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2912_, 0, _res.v0);
}
return v_res_2912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16_(){
_start:
{
lean_object* v___x_2914_; uint8_t v___x_2915_; lean_object* v___x_2916_; 
v___x_2914_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14_));
v___x_2915_ = 0;
v___x_2916_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(v___x_2914_, v___x_2915_, v___x_2916_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16____boxed(lean_object* v_a_2919_){
_start:
{
lean_object* v_res_2920_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16_();
v_res_2920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2920_, 0, _res.v0);
}
return v_res_2920_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond(lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_){
_start:
{
return l_Lean_Meta_Sym_Simp_simpCond(v_a_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___boxed(lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_, lean_object* v_a_2943_, lean_object* v_a_2944_){
_start:
{
lean_object* v_res_2945_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond(v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, v_a_2942_, v_a_2943_);
v_res_2945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2945_, 0, _res.v0);
}
lean_dec(v_a_2943_);
lean_dec_ref(v_a_2942_);
lean_dec(v_a_2941_);
lean_dec_ref(v_a_2940_);
lean_dec(v_a_2939_);
lean_dec_ref(v_a_2938_);
lean_dec(v_a_2937_);
lean_dec_ref(v_a_2936_);
lean_dec(v_a_2935_);
return v_res_2945_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_(){
_start:
{
lean_object* v___f_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; 
v___f_2973_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_));
v___x_2974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_));
v___x_2975_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__8_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_));
return l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(v___x_2974_, v___x_2975_, v___f_2973_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17____boxed(lean_object* v_a_2978_){
_start:
{
lean_object* v_res_2979_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_();
v_res_2979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2979_, 0, _res.v0);
}
return v_res_2979_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19_(){
_start:
{
lean_object* v___f_2981_; lean_object* v___x_2982_; uint8_t v___x_2983_; 
v___f_2981_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__0_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_));
v___x_2982_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68___closed__4_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17_));
v___x_2983_ = 0;
return l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(v___x_2982_, v___x_2983_, v___f_2981_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19____boxed(lean_object* v_a_2986_){
_start:
{
lean_object* v_res_2987_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19_();
v_res_2987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2987_, 0, _res.v0);
}
return v_res_2987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0(lean_object* v_msgData_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_){
_start:
{
lean_object* v___x_2994_; lean_object* v_env_2995_; uint8_t v___x_2996_; lean_object* v_env_2997_; lean_object* v___x_2998_; lean_object* v_toCold_2999_; lean_object* v_mctx_3000_; lean_object* v_lctx_3001_; lean_object* v_options_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; uint8_t v_tag_3005_; 
v___x_2994_ = lean_st_ref_get(v___y_2992_);
v_env_2995_ = lean_ctor_get(v___x_2994_, 0);
lean_inc_ref(v_env_2995_);
lean_dec(v___x_2994_);
v___x_2996_ = 0;
v_env_2997_ = l_Lean_Environment_setRecordingDeps(v_env_2995_, v___x_2996_);
v___x_2998_ = lean_st_ref_get(v___y_2990_);
v_toCold_2999_ = lean_ctor_get(v___y_2991_, 0);
v_mctx_3000_ = lean_ctor_get(v___x_2998_, 0);
lean_inc_ref(v_mctx_3000_);
lean_dec(v___x_2998_);
v_lctx_3001_ = lean_ctor_get(v___y_2989_, 2);
v_options_3002_ = lean_ctor_get(v_toCold_2999_, 2);
lean_inc_ref(v_options_3002_);
lean_inc_ref(v_lctx_3001_);
v___x_3003_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3003_, 0, v_env_2997_);
lean_ctor_set(v___x_3003_, 1, v_mctx_3000_);
lean_ctor_set(v___x_3003_, 2, v_lctx_3001_);
lean_ctor_set(v___x_3003_, 3, v_options_3002_);
v___x_3004_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3003_);
lean_ctor_set(v___x_3004_, 1, v_msgData_2988_);
v_tag_3005_ = 0;
struct lean_results_1 _res = {v___x_3004_, v_tag_3005_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0___boxed(lean_object* v_msgData_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_){
_start:
{
lean_object* v_res_3012_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0(v_msgData_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
v_res_3012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3012_, 0, _res.v0);
}
lean_dec(v___y_3010_);
lean_dec_ref(v___y_3009_);
lean_dec(v___y_3008_);
lean_dec_ref(v___y_3007_);
return v_res_3012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(lean_object* v_cls_3016_, lean_object* v_msg_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_){
_start:
{
lean_object* v_ref_3023_; lean_object* v___y_3024_; uint8_t v___y_3025_; lean_object* v___x_3026_; lean_object* v_traceState_3027_; lean_object* v_env_3028_; lean_object* v_nextMacroScope_3029_; lean_object* v_ngen_3030_; lean_object* v_auxDeclNGen_3031_; lean_object* v_cache_3032_; lean_object* v_recordedDeps_3033_; lean_object* v_messages_3034_; lean_object* v_infoState_3035_; lean_object* v_snapshotTasks_3036_; lean_object* v___x_3038_; uint8_t v_isShared_3039_; uint8_t v_isSharedCheck_3064_; 
v_ref_3023_ = lean_ctor_get(v___y_3020_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0_spec__0(v_msg_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v___y_3024_ = _res.v0;
v___y_3025_ = _res.v1;
}
v___x_3026_ = lean_st_ref_take(v___y_3021_);
v_traceState_3027_ = lean_ctor_get(v___x_3026_, 4);
v_env_3028_ = lean_ctor_get(v___x_3026_, 0);
v_nextMacroScope_3029_ = lean_ctor_get(v___x_3026_, 1);
v_ngen_3030_ = lean_ctor_get(v___x_3026_, 2);
v_auxDeclNGen_3031_ = lean_ctor_get(v___x_3026_, 3);
v_cache_3032_ = lean_ctor_get(v___x_3026_, 5);
v_recordedDeps_3033_ = lean_ctor_get(v___x_3026_, 6);
v_messages_3034_ = lean_ctor_get(v___x_3026_, 7);
v_infoState_3035_ = lean_ctor_get(v___x_3026_, 8);
v_snapshotTasks_3036_ = lean_ctor_get(v___x_3026_, 9);
v_isSharedCheck_3064_ = !lean_is_exclusive(v___x_3026_);
if (v_isSharedCheck_3064_ == 0)
{
v___x_3038_ = v___x_3026_;
v_isShared_3039_ = v_isSharedCheck_3064_;
goto v_resetjp_3037_;
}
else
{
lean_inc(v_snapshotTasks_3036_);
lean_inc(v_infoState_3035_);
lean_inc(v_messages_3034_);
lean_inc(v_recordedDeps_3033_);
lean_inc(v_cache_3032_);
lean_inc(v_traceState_3027_);
lean_inc(v_auxDeclNGen_3031_);
lean_inc(v_ngen_3030_);
lean_inc(v_nextMacroScope_3029_);
lean_inc(v_env_3028_);
lean_dec(v___x_3026_);
v___x_3038_ = lean_box(0);
v_isShared_3039_ = v_isSharedCheck_3064_;
goto v_resetjp_3037_;
}
v_resetjp_3037_:
{
uint64_t v_tid_3040_; lean_object* v_traces_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3063_; 
v_tid_3040_ = lean_ctor_get_uint64(v_traceState_3027_, sizeof(void*)*1);
v_traces_3041_ = lean_ctor_get(v_traceState_3027_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v_traceState_3027_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3043_ = v_traceState_3027_;
v_isShared_3044_ = v_isSharedCheck_3063_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_traces_3041_);
lean_dec(v_traceState_3027_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3063_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; double v___x_3047_; uint8_t v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3056_; 
v___x_3045_ = lean_box(0);
v___x_3046_ = lean_box(0);
v___x_3047_ = lean_float_of_bits(0ULL);
v___x_3048_ = 0;
v___x_3049_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__0));
v___x_3050_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3050_, 0, v_cls_3016_);
lean_ctor_set(v___x_3050_, 1, v___x_3046_);
lean_ctor_set(v___x_3050_, 2, v___x_3049_);
lean_ctor_set_float(v___x_3050_, sizeof(void*)*3, v___x_3047_);
lean_ctor_set_float(v___x_3050_, sizeof(void*)*3 + 8, v___x_3047_);
lean_ctor_set_uint8(v___x_3050_, sizeof(void*)*3 + 16, v___x_3048_);
v___x_3051_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___closed__1));
v___x_3052_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3050_);
lean_ctor_set(v___x_3052_, 1, v___y_3024_);
lean_ctor_set(v___x_3052_, 2, v___x_3051_);
lean_inc(v_ref_3023_);
v___x_3053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3053_, 0, v_ref_3023_);
lean_ctor_set(v___x_3053_, 1, v___x_3052_);
v___x_3054_ = l_Lean_PersistentArray_push___redArg(v_traces_3041_, v___x_3053_);
if (v_isShared_3044_ == 0)
{
lean_ctor_set(v___x_3043_, 0, v___x_3054_);
v___x_3056_ = v___x_3043_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v___x_3054_);
lean_ctor_set_uint64(v_reuseFailAlloc_3062_, sizeof(void*)*1, v_tid_3040_);
v___x_3056_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
lean_object* v___x_3058_; 
if (v_isShared_3039_ == 0)
{
lean_ctor_set(v___x_3038_, 4, v___x_3056_);
v___x_3058_ = v___x_3038_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3061_; 
v_reuseFailAlloc_3061_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3061_, 0, v_env_3028_);
lean_ctor_set(v_reuseFailAlloc_3061_, 1, v_nextMacroScope_3029_);
lean_ctor_set(v_reuseFailAlloc_3061_, 2, v_ngen_3030_);
lean_ctor_set(v_reuseFailAlloc_3061_, 3, v_auxDeclNGen_3031_);
lean_ctor_set(v_reuseFailAlloc_3061_, 4, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3061_, 5, v_cache_3032_);
lean_ctor_set(v_reuseFailAlloc_3061_, 6, v_recordedDeps_3033_);
lean_ctor_set(v_reuseFailAlloc_3061_, 7, v_messages_3034_);
lean_ctor_set(v_reuseFailAlloc_3061_, 8, v_infoState_3035_);
lean_ctor_set(v_reuseFailAlloc_3061_, 9, v_snapshotTasks_3036_);
v___x_3058_ = v_reuseFailAlloc_3061_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3059_; uint8_t v_tag_3060_; 
v___x_3059_ = lean_st_ref_put(v___y_3021_, v___x_3058_);
v_tag_3060_ = 0;
struct lean_results_1 _res = {v___x_3045_, v_tag_3060_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg___boxed(lean_object* v_cls_3065_, lean_object* v_msg_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_){
_start:
{
lean_object* v_res_3072_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(v_cls_3065_, v_msg_3066_, v___y_3067_, v___y_3068_, v___y_3069_, v___y_3070_);
v_res_3072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3072_, 0, _res.v0);
}
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3069_);
lean_dec(v___y_3068_);
lean_dec_ref(v___y_3067_);
return v_res_3072_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5(void){
_start:
{
lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; 
v___x_3083_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2));
v___x_3084_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__4));
v___x_3085_ = l_Lean_Name_append(v___x_3084_, v___x_3083_);
return v___x_3085_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7(void){
_start:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3087_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__6));
v___x_3088_ = l_Lean_stringToMessageData(v___x_3087_);
return v___x_3088_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9(void){
_start:
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3090_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__8));
v___x_3091_ = l_Lean_stringToMessageData(v___x_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(lean_object* v_e_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_){
_start:
{
lean_object* v___x_3103_; lean_object* v___y_3104_; uint8_t v___y_3105_; 
lean_inc_ref(v_e_3092_);
v___x_3103_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceRecMatcher_x3f___boxed), 6, 1);
lean_closure_set(v___x_3103_, 0, v_e_3092_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___x_3103_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_);
v___y_3104_ = _res.v0;
v___y_3105_ = _res.v1;
}
if (v___y_3105_ == 0)
{
if (lean_obj_tag(v___y_3104_) == 1)
{
lean_object* v_val_3106_; lean_object* v___y_3107_; uint8_t v___y_3108_; 
v_val_3106_ = lean_ctor_get(v___y_3104_, 0);
lean_inc(v_val_3106_);
lean_dec_ref_known(v___y_3104_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_3106_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_);
v___y_3107_ = _res.v0;
v___y_3108_ = _res.v1;
}
if (v___y_3108_ == 0)
{
lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v_toCold_3122_; lean_object* v_options_3123_; uint8_t v_hasTrace_3124_; 
v_toCold_3122_ = lean_ctor_get(v_a_3100_, 0);
v_options_3123_ = lean_ctor_get(v_toCold_3122_, 2);
v_hasTrace_3124_ = lean_ctor_get_uint8(v_options_3123_, sizeof(void*)*1);
if (v_hasTrace_3124_ == 0)
{
lean_dec_ref(v_e_3092_);
v___y_3110_ = v_a_3096_;
v___y_3111_ = v_a_3097_;
v___y_3112_ = v_a_3098_;
v___y_3113_ = v_a_3099_;
v___y_3114_ = v_a_3100_;
v___y_3115_ = v_a_3101_;
goto v___jp_3109_;
}
else
{
lean_object* v_inheritedTraceOptions_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; uint8_t v___x_3128_; 
v_inheritedTraceOptions_3125_ = lean_ctor_get(v_toCold_3122_, 11);
v___x_3126_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__2));
v___x_3127_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5, &l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5_once, _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__5);
v___x_3128_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3125_, v_options_3123_, v___x_3127_);
if (v___x_3128_ == 0)
{
lean_dec_ref(v_e_3092_);
v___y_3110_ = v_a_3096_;
v___y_3111_ = v_a_3097_;
v___y_3112_ = v_a_3098_;
v___y_3113_ = v_a_3099_;
v___y_3114_ = v_a_3100_;
v___y_3115_ = v_a_3101_;
goto v___jp_3109_;
}
else
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___y_3136_; uint8_t v___y_3137_; 
v___x_3129_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7, &l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7_once, _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__7);
v___x_3130_ = l_Lean_indentExpr(v_e_3092_);
v___x_3131_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3129_);
lean_ctor_set(v___x_3131_, 1, v___x_3130_);
v___x_3132_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9, &l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9_once, _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9);
v___x_3133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3131_);
lean_ctor_set(v___x_3133_, 1, v___x_3132_);
lean_inc(v___y_3107_);
v___x_3134_ = l_Lean_indentExpr(v___y_3107_);
v___x_3135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___x_3133_);
lean_ctor_set(v___x_3135_, 1, v___x_3134_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(v___x_3126_, v___x_3135_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_);
v___y_3136_ = _res.v0;
v___y_3137_ = _res.v1;
}
if (v___y_3137_ == 0)
{
lean_dec(v___y_3136_);
v___y_3110_ = v_a_3096_;
v___y_3111_ = v_a_3097_;
v___y_3112_ = v_a_3098_;
v___y_3113_ = v_a_3099_;
v___y_3114_ = v_a_3100_;
v___y_3115_ = v_a_3101_;
goto v___jp_3109_;
}
else
{
uint8_t v_tag_3138_; 
lean_dec(v___y_3107_);
v_tag_3138_ = 1;
struct lean_results_1 _res = {v___y_3136_, v_tag_3138_};
return _res;
}
}
}
v___jp_3109_:
{
lean_object* v___y_3116_; uint8_t v___y_3117_; 
lean_inc(v___y_3107_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_3107_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_);
v___y_3116_ = _res.v0;
v___y_3117_ = _res.v1;
}
if (v___y_3117_ == 0)
{
uint8_t v___x_3118_; lean_object* v___x_3119_; uint8_t v_tag_3120_; 
v___x_3118_ = 0;
v___x_3119_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3119_, 0, v___y_3107_);
lean_ctor_set(v___x_3119_, 1, v___y_3116_);
lean_ctor_set_uint8(v___x_3119_, sizeof(void*)*2, v___x_3118_);
lean_ctor_set_uint8(v___x_3119_, sizeof(void*)*2 + 1, v___x_3118_);
v_tag_3120_ = 0;
struct lean_results_1 _res = {v___x_3119_, v_tag_3120_};
return _res;
}
else
{
uint8_t v_tag_3121_; 
lean_dec(v___y_3107_);
v_tag_3121_ = 1;
struct lean_results_1 _res = {v___y_3116_, v_tag_3121_};
return _res;
}
}
}
else
{
uint8_t v_tag_3139_; 
lean_dec_ref(v_e_3092_);
v_tag_3139_ = 1;
struct lean_results_1 _res = {v___y_3107_, v_tag_3139_};
return _res;
}
}
else
{
lean_object* v___x_3140_; uint8_t v_tag_3141_; 
lean_dec(v___y_3104_);
lean_dec_ref(v_e_3092_);
v___x_3140_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1));
v_tag_3141_ = 0;
struct lean_results_1 _res = {v___x_3140_, v_tag_3141_};
return _res;
}
}
else
{
uint8_t v_tag_3142_; 
lean_dec_ref(v_e_3092_);
v_tag_3142_ = 1;
struct lean_results_1 _res = {v___y_3104_, v_tag_3142_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___boxed(lean_object* v_e_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_){
_start:
{
lean_object* v_res_3154_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(v_e_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
v_res_3154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3154_, 0, _res.v0);
}
lean_dec(v_a_3152_);
lean_dec_ref(v_a_3151_);
lean_dec(v_a_3150_);
lean_dec_ref(v_a_3149_);
lean_dec(v_a_3148_);
lean_dec_ref(v_a_3147_);
lean_dec(v_a_3146_);
lean_dec_ref(v_a_3145_);
lean_dec(v_a_3144_);
return v_res_3154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0(lean_object* v_cls_3155_, lean_object* v_msg_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(v_cls_3155_, v_msg_3156_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___boxed(lean_object* v_cls_3169_, lean_object* v_msg_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v_res_3181_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0(v_cls_3169_, v_msg_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_);
v_res_3181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3181_, 0, _res.v0);
}
lean_dec(v___y_3179_);
lean_dec_ref(v___y_3178_);
lean_dec(v___y_3177_);
lean_dec_ref(v___y_3176_);
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec(v___y_3171_);
return v_res_3181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec(lean_object* v_x_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_){
_start:
{
uint8_t v___x_3205_; lean_object* v___x_3206_; lean_object* v___y_3207_; uint8_t v___y_3208_; 
v___x_3205_ = 0;
v___x_3206_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___closed__0));
lean_inc_ref(v_x_3194_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpInterlaced(v_x_3194_, v___x_3206_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_);
v___y_3207_ = _res.v0;
v___y_3208_ = _res.v1;
}
if (v___y_3208_ == 0)
{
if (lean_obj_tag(v___y_3207_) == 0)
{
uint8_t v_done_3209_; 
v_done_3209_ = lean_ctor_get_uint8(v___y_3207_, 0);
if (v_done_3209_ == 0)
{
uint8_t v_contextDependent_3210_; lean_object* v___y_3211_; uint8_t v___y_3212_; 
v_contextDependent_3210_ = lean_ctor_get_uint8(v___y_3207_, 1);
lean_dec_ref_known(v___y_3207_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(v_x_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_);
v___y_3211_ = _res.v0;
v___y_3212_ = _res.v1;
}
if (v___y_3212_ == 0)
{
uint8_t v___y_3214_; 
if (v_contextDependent_3210_ == 0)
{
struct lean_results_1 _res = {v___y_3211_, v___y_3212_};
return _res;
}
else
{
v___y_3214_ = v___x_3205_;
goto v___jp_3213_;
}
v___jp_3213_:
{
lean_object* v___x_3215_; uint8_t v_tag_3216_; 
v___x_3215_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3211_);
v_tag_3216_ = 0;
struct lean_results_1 _res = {v___x_3215_, v_tag_3216_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3211_, v___y_3212_};
return _res;
}
}
else
{
lean_dec_ref(v_x_3194_);
struct lean_results_1 _res = {v___y_3207_, v___y_3208_};
return _res;
}
}
else
{
uint8_t v_done_3217_; 
v_done_3217_ = lean_ctor_get_uint8(v___y_3207_, sizeof(void*)*2);
if (v_done_3217_ == 0)
{
lean_object* v_e_x27_3218_; lean_object* v_proof_3219_; uint8_t v_contextDependent_3220_; lean_object* v___x_3222_; uint8_t v_isShared_3223_; uint8_t v_isSharedCheck_3247_; 
v_e_x27_3218_ = lean_ctor_get(v___y_3207_, 0);
v_proof_3219_ = lean_ctor_get(v___y_3207_, 1);
v_contextDependent_3220_ = lean_ctor_get_uint8(v___y_3207_, sizeof(void*)*2 + 1);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___y_3207_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3222_ = v___y_3207_;
v_isShared_3223_ = v_isSharedCheck_3247_;
goto v_resetjp_3221_;
}
else
{
lean_inc(v_proof_3219_);
lean_inc(v_e_x27_3218_);
lean_dec(v___y_3207_);
v___x_3222_ = lean_box(0);
v_isShared_3223_ = v_isSharedCheck_3247_;
goto v_resetjp_3221_;
}
v_resetjp_3221_:
{
lean_object* v___y_3224_; uint8_t v___y_3225_; 
lean_inc_ref(v_e_x27_3218_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(v_e_x27_3218_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_);
v___y_3224_ = _res.v0;
v___y_3225_ = _res.v1;
}
if (v___y_3225_ == 0)
{
if (lean_obj_tag(v___y_3224_) == 0)
{
uint8_t v___y_3227_; 
lean_dec_ref_known(v___y_3224_, 0);
lean_dec_ref(v_x_3194_);
if (v_contextDependent_3220_ == 0)
{
v___y_3227_ = v___x_3205_;
goto v___jp_3226_;
}
else
{
v___y_3227_ = v_contextDependent_3220_;
goto v___jp_3226_;
}
v___jp_3226_:
{
lean_object* v___x_3229_; 
if (v_isShared_3223_ == 0)
{
v___x_3229_ = v___x_3222_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v_e_x27_3218_);
lean_ctor_set(v_reuseFailAlloc_3231_, 1, v_proof_3219_);
v___x_3229_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
uint8_t v_tag_3230_; 
lean_ctor_set_uint8(v___x_3229_, sizeof(void*)*2, v___x_3205_);
lean_ctor_set_uint8(v___x_3229_, sizeof(void*)*2 + 1, v___y_3227_);
v_tag_3230_ = 0;
struct lean_results_1 _res = {v___x_3229_, v_tag_3230_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_3232_; lean_object* v_proof_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3246_; 
lean_del_object(v___x_3222_);
v_e_x27_3232_ = lean_ctor_get(v___y_3224_, 0);
v_proof_3233_ = lean_ctor_get(v___y_3224_, 1);
v_isSharedCheck_3246_ = !lean_is_exclusive(v___y_3224_);
if (v_isSharedCheck_3246_ == 0)
{
v___x_3235_ = v___y_3224_;
v_isShared_3236_ = v_isSharedCheck_3246_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_proof_3233_);
lean_inc(v_e_x27_3232_);
lean_dec(v___y_3224_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3246_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v___y_3237_; uint8_t v___y_3238_; 
lean_inc_ref(v_e_x27_3232_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_x_3194_, v_e_x27_3218_, v_proof_3219_, v_e_x27_3232_, v_proof_3233_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_);
v___y_3237_ = _res.v0;
v___y_3238_ = _res.v1;
}
if (v___y_3238_ == 0)
{
uint8_t v___y_3240_; 
if (v_contextDependent_3220_ == 0)
{
v___y_3240_ = v___x_3205_;
goto v___jp_3239_;
}
else
{
v___y_3240_ = v_contextDependent_3220_;
goto v___jp_3239_;
}
v___jp_3239_:
{
lean_object* v___x_3242_; 
if (v_isShared_3236_ == 0)
{
lean_ctor_set(v___x_3235_, 1, v___y_3237_);
v___x_3242_ = v___x_3235_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3244_; 
v_reuseFailAlloc_3244_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3244_, 0, v_e_x27_3232_);
lean_ctor_set(v_reuseFailAlloc_3244_, 1, v___y_3237_);
v___x_3242_ = v_reuseFailAlloc_3244_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
uint8_t v_tag_3243_; 
lean_ctor_set_uint8(v___x_3242_, sizeof(void*)*2, v___x_3205_);
lean_ctor_set_uint8(v___x_3242_, sizeof(void*)*2 + 1, v___y_3240_);
v_tag_3243_ = 0;
struct lean_results_1 _res = {v___x_3242_, v_tag_3243_};
return _res;
}
}
}
else
{
uint8_t v_tag_3245_; 
lean_del_object(v___x_3235_);
lean_dec_ref(v_e_x27_3232_);
v_tag_3245_ = 1;
struct lean_results_1 _res = {v___y_3237_, v_tag_3245_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_3222_);
lean_dec_ref(v_proof_3219_);
lean_dec_ref(v_e_x27_3218_);
lean_dec_ref(v_x_3194_);
struct lean_results_1 _res = {v___y_3224_, v___y_3225_};
return _res;
}
}
}
else
{
lean_dec_ref(v_x_3194_);
struct lean_results_1 _res = {v___y_3207_, v___y_3208_};
return _res;
}
}
}
else
{
lean_dec_ref(v_x_3194_);
struct lean_results_1 _res = {v___y_3207_, v___y_3208_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___boxed(lean_object* v_x_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_){
_start:
{
lean_object* v_res_3259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec(v_x_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_);
v_res_3259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3259_, 0, _res.v0);
}
lean_dec(v_a_3257_);
lean_dec_ref(v_a_3256_);
lean_dec(v_a_3255_);
lean_dec_ref(v_a_3254_);
lean_dec(v_a_3253_);
lean_dec_ref(v_a_3252_);
lean_dec(v_a_3251_);
lean_dec_ref(v_a_3250_);
lean_dec(v_a_3249_);
return v_res_3259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_(){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; 
v___x_3281_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_));
v___x_3282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__5_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_));
v___x_3283_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc(v___x_3281_, v___x_3282_, v___x_3283_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17____boxed(lean_object* v_a_3286_){
_start:
{
lean_object* v_res_3287_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_();
v_res_3287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3287_, 0, _res.v0);
}
return v_res_3287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19_(){
_start:
{
lean_object* v___x_3289_; uint8_t v___x_3290_; lean_object* v___x_3291_; 
v___x_3289_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17_));
v___x_3290_ = 0;
v___x_3291_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___boxed), 11, 0);
return l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr(v___x_3289_, v___x_3290_, v___x_3291_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19____boxed(lean_object* v_a_3294_){
_start:
{
lean_object* v_res_3295_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19_();
v_res_3295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3295_, 0, _res.v0);
}
return v_res_3295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap(lean_object* v_e_3301_, lean_object* v_a_3302_, lean_object* v_a_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_){
_start:
{
lean_object* v___y_3312_; uint8_t v___y_3313_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getConfig___redArg(v_a_3303_);
v___y_3312_ = _res.v0;
v___y_3313_ = _res.v1;
}
if (v___y_3313_ == 0)
{
lean_object* v_maxDischargeDepth_3314_; lean_object* v_config_3315_; lean_object* v_initialLCtxSize_3316_; lean_object* v_dischargeDepth_3317_; uint8_t v___x_3318_; 
v_maxDischargeDepth_3314_ = lean_ctor_get(v___y_3312_, 1);
lean_inc(v_maxDischargeDepth_3314_);
lean_dec(v___y_3312_);
v_config_3315_ = lean_ctor_get(v_a_3303_, 0);
v_initialLCtxSize_3316_ = lean_ctor_get(v_a_3303_, 1);
v_dischargeDepth_3317_ = lean_ctor_get(v_a_3303_, 2);
v___x_3318_ = lean_nat_dec_lt(v_maxDischargeDepth_3314_, v_dischargeDepth_3317_);
lean_dec(v_maxDischargeDepth_3314_);
if (v___x_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___y_3323_; uint8_t v___y_3324_; 
v___x_3319_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__1));
v___x_3320_ = lean_unsigned_to_nat(1u);
v___x_3321_ = lean_nat_add(v_dischargeDepth_3317_, v___x_3320_);
lean_inc(v_initialLCtxSize_3316_);
lean_inc_ref(v_config_3315_);
v___x_3322_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3322_, 0, v_config_3315_);
lean_ctor_set(v___x_3322_, 1, v_initialLCtxSize_3316_);
lean_ctor_set(v___x_3322_, 2, v___x_3321_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc(v___x_3319_, v_e_3301_, v_a_3302_, v___x_3322_, v_a_3304_, v_a_3305_, v_a_3306_, v_a_3307_, v_a_3308_, v_a_3309_, v_a_3310_);
v___y_3323_ = _res.v0;
v___y_3324_ = _res.v1;
}
lean_dec_ref_known(v___x_3322_, 3);
struct lean_results_1 _res = {v___y_3323_, v___y_3324_};
return _res;
}
else
{
lean_object* v___x_3325_; uint8_t v_tag_3326_; 
lean_dec_ref(v_e_3301_);
v___x_3325_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___closed__2));
v_tag_3326_ = 0;
struct lean_results_1 _res = {v___x_3325_, v_tag_3326_};
return _res;
}
}
else
{
uint8_t v_tag_3327_; 
lean_dec_ref(v_e_3301_);
v_tag_3327_ = 1;
struct lean_results_1 _res = {v___y_3312_, v_tag_3327_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___boxed(lean_object* v_e_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap(v_e_3328_, v_a_3329_, v_a_3330_, v_a_3331_, v_a_3332_, v_a_3333_, v_a_3334_, v_a_3335_, v_a_3336_, v_a_3337_);
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
lean_dec(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec(v_a_3335_);
lean_dec_ref(v_a_3334_);
lean_dec(v_a_3333_);
lean_dec_ref(v_a_3332_);
lean_dec(v_a_3331_);
lean_dec_ref(v_a_3330_);
lean_dec(v_a_3329_);
return v_res_3339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations(lean_object* v_appFn_3340_, lean_object* v_e_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v___y_3352_; uint8_t v___y_3353_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getMatchTheorems(v_appFn_3340_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_);
v___y_3352_ = _res.v0;
v___y_3353_ = _res.v1;
}
if (v___y_3353_ == 0)
{
lean_object* v___x_3354_; lean_object* v___y_3355_; uint8_t v___y_3356_; 
v___x_3354_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___boxed), 11, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v___y_3352_, v___x_3354_, v_e_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_);
v___y_3355_ = _res.v0;
v___y_3356_ = _res.v1;
}
lean_dec(v___y_3352_);
struct lean_results_1 _res = {v___y_3355_, v___y_3356_};
return _res;
}
else
{
uint8_t v_tag_3357_; 
lean_dec_ref(v_e_3341_);
v_tag_3357_ = 1;
struct lean_results_1 _res = {v___y_3352_, v_tag_3357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations___boxed(lean_object* v_appFn_3358_, lean_object* v_e_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v_res_3370_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations(v_appFn_3358_, v_e_3359_, v_a_3360_, v_a_3361_, v_a_3362_, v_a_3363_, v_a_3364_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_);
v_res_3370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3370_, 0, _res.v0);
}
lean_dec(v_a_3368_);
lean_dec_ref(v_a_3367_);
lean_dec(v_a_3366_);
lean_dec_ref(v_a_3365_);
lean_dec(v_a_3364_);
lean_dec_ref(v_a_3363_);
lean_dec(v_a_3362_);
lean_dec_ref(v_a_3361_);
lean_dec(v_a_3360_);
return v_res_3370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg(lean_object* v_declName_3371_, lean_object* v___y_3372_){
_start:
{
lean_object* v___x_3374_; lean_object* v_env_3375_; lean_object* v___x_3376_; uint8_t v_tag_3377_; 
v___x_3374_ = lean_st_ref_get(v___y_3372_);
v_env_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc_ref(v_env_3375_);
lean_dec(v___x_3374_);
v___x_3376_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_3375_, v_declName_3371_);
lean_dec_ref(v_env_3375_);
v_tag_3377_ = 0;
struct lean_results_1 _res = {v___x_3376_, v_tag_3377_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg___boxed(lean_object* v_declName_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
lean_object* v_res_3381_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg(v_declName_3378_, v___y_3379_);
v_res_3381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3381_, 0, _res.v0);
}
lean_dec(v___y_3379_);
return v_res_3381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0(lean_object* v_declName_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg(v_declName_3382_, v___y_3391_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___boxed(lean_object* v_declName_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_){
_start:
{
lean_object* v_res_3406_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0(v_declName_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_);
v_res_3406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3406_, 0, _res.v0);
}
lean_dec(v___y_3404_);
lean_dec_ref(v___y_3403_);
lean_dec(v___y_3402_);
lean_dec_ref(v___y_3401_);
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
return v_res_3406_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2(void){
_start:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
v___x_3413_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1));
v___x_3414_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__4));
v___x_3415_ = l_Lean_Name_append(v___x_3414_, v___x_3413_);
return v___x_3415_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4(void){
_start:
{
lean_object* v___x_3417_; lean_object* v___x_3418_; 
v___x_3417_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__3));
v___x_3418_ = l_Lean_stringToMessageData(v___x_3417_);
return v___x_3418_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6(void){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3420_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__5));
v___x_3421_ = l_Lean_stringToMessageData(v___x_3420_);
return v___x_3421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_tryMatcher(lean_object* v_e_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_){
_start:
{
uint8_t v___x_3433_; 
v___x_3433_ = l_Lean_Expr_isApp(v_e_3422_);
if (v___x_3433_ == 0)
{
lean_object* v___x_3434_; uint8_t v_tag_3435_; 
lean_dec_ref(v_e_3422_);
v___x_3434_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3434_, 0, v___x_3433_);
lean_ctor_set_uint8(v___x_3434_, 1, v___x_3433_);
v_tag_3435_ = 0;
struct lean_results_1 _res = {v___x_3434_, v_tag_3435_};
return _res;
}
else
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3436_ = l_Lean_Expr_getAppFn(v_e_3422_);
v___x_3437_ = l_Lean_Expr_constName_x3f(v___x_3436_);
lean_dec_ref(v___x_3436_);
if (lean_obj_tag(v___x_3437_) == 1)
{
lean_object* v_val_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3554_; 
v_val_3438_ = lean_ctor_get(v___x_3437_, 0);
v_isSharedCheck_3554_ = !lean_is_exclusive(v___x_3437_);
if (v_isSharedCheck_3554_ == 0)
{
v___x_3440_ = v___x_3437_;
v_isShared_3441_ = v_isSharedCheck_3554_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_val_3438_);
lean_dec(v___x_3437_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3554_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v_a_3443_; lean_object* v_e_x27_3444_; lean_object* v___y_3470_; lean_object* v_a_3471_; lean_object* v___y_3474_; lean_object* v___y_3475_; uint8_t v___y_3476_; lean_object* v___y_3482_; lean_object* v_a_3483_; lean_object* v___y_3491_; uint8_t v___y_3492_; 
lean_inc(v_val_3438_);
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Tactic_Cbv_tryMatcher_spec__0___redArg(v_val_3438_, v_a_3431_);
v___y_3491_ = _res.v0;
v___y_3492_ = _res.v1;
}
if (lean_obj_tag(v___y_3491_) == 1)
{
lean_object* v_val_3493_; lean_object* v_numParams_3494_; lean_object* v_numDiscrs_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; 
v_val_3493_ = lean_ctor_get(v___y_3491_, 0);
lean_inc(v_val_3493_);
lean_dec_ref_known(v___y_3491_, 1);
v_numParams_3494_ = lean_ctor_get(v_val_3493_, 0);
lean_inc(v_numParams_3494_);
v_numDiscrs_3495_ = lean_ctor_get(v_val_3493_, 1);
lean_inc(v_numDiscrs_3495_);
lean_dec(v_val_3493_);
v___x_3496_ = lean_unsigned_to_nat(1u);
v___x_3497_ = lean_nat_add(v_numParams_3494_, v___x_3496_);
lean_dec(v_numParams_3494_);
v___x_3498_ = lean_nat_add(v___x_3497_, v_numDiscrs_3495_);
lean_dec(v_numDiscrs_3495_);
lean_inc_ref(v_e_3422_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgRange(v_e_3422_, v___x_3497_, v___x_3498_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___y_3499_ = _res.v0;
v___y_3500_ = _res.v1;
}
lean_dec(v___x_3498_);
lean_dec(v___x_3497_);
if (v___y_3500_ == 0)
{
if (lean_obj_tag(v___y_3499_) == 0)
{
uint8_t v_done_3501_; 
v_done_3501_ = lean_ctor_get_uint8(v___y_3499_, 0);
if (v_done_3501_ == 0)
{
uint8_t v_contextDependent_3502_; lean_object* v___x_3503_; 
v_contextDependent_3502_ = lean_ctor_get_uint8(v___y_3499_, 1);
lean_dec_ref_known(v___y_3499_, 0);
lean_inc_ref(v_e_3422_);
lean_inc(v_val_3438_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations(v_val_3438_, v_e_3422_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___x_3503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3503_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3503_) == 0)
{
lean_object* v_a_3504_; uint8_t v___y_3506_; 
v_a_3504_ = lean_ctor_get(v___x_3503_, 0);
lean_inc(v_a_3504_);
if (v_contextDependent_3502_ == 0)
{
v___y_3482_ = v___x_3503_;
v_a_3483_ = v_a_3504_;
goto v___jp_3481_;
}
else
{
if (lean_obj_tag(v_a_3504_) == 0)
{
uint8_t v_contextDependent_3516_; 
v_contextDependent_3516_ = lean_ctor_get_uint8(v_a_3504_, 1);
v___y_3506_ = v_contextDependent_3516_;
goto v___jp_3505_;
}
else
{
uint8_t v_contextDependent_3517_; 
v_contextDependent_3517_ = lean_ctor_get_uint8(v_a_3504_, sizeof(void*)*2 + 1);
v___y_3506_ = v_contextDependent_3517_;
goto v___jp_3505_;
}
}
v___jp_3505_:
{
if (v___y_3506_ == 0)
{
lean_object* v___x_3508_; uint8_t v_isShared_3509_; uint8_t v_isSharedCheck_3514_; 
v_isSharedCheck_3514_ = !lean_is_exclusive(v___x_3503_);
if (v_isSharedCheck_3514_ == 0)
{
lean_object* v_unused_3515_; 
v_unused_3515_ = lean_ctor_get(v___x_3503_, 0);
lean_dec(v_unused_3515_);
v___x_3508_ = v___x_3503_;
v_isShared_3509_ = v_isSharedCheck_3514_;
goto v_resetjp_3507_;
}
else
{
lean_dec(v___x_3503_);
v___x_3508_ = lean_box(0);
v_isShared_3509_ = v_isSharedCheck_3514_;
goto v_resetjp_3507_;
}
v_resetjp_3507_:
{
lean_object* v___x_3510_; lean_object* v___x_3512_; 
v___x_3510_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_3504_);
lean_inc_ref(v___x_3510_);
if (v_isShared_3509_ == 0)
{
lean_ctor_set(v___x_3508_, 0, v___x_3510_);
v___x_3512_ = v___x_3508_;
goto v_reusejp_3511_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v___x_3510_);
v___x_3512_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3511_;
}
v_reusejp_3511_:
{
v___y_3482_ = v___x_3512_;
v_a_3483_ = v___x_3510_;
goto v___jp_3481_;
}
}
}
else
{
v___y_3482_ = v___x_3503_;
v_a_3483_ = v_a_3504_;
goto v___jp_3481_;
}
}
}
else
{
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3503_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3503_);
lean_dec_ref(v___x_3503_);
return _res;
}
}
else
{
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res = {v___y_3499_, v___y_3500_};
return _res;
}
}
else
{
uint8_t v_done_3518_; 
lean_del_object(v___x_3440_);
v_done_3518_ = lean_ctor_get_uint8(v___y_3499_, sizeof(void*)*2);
if (v_done_3518_ == 0)
{
lean_object* v_e_x27_3519_; lean_object* v_proof_3520_; uint8_t v_contextDependent_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3550_; 
v_e_x27_3519_ = lean_ctor_get(v___y_3499_, 0);
v_proof_3520_ = lean_ctor_get(v___y_3499_, 1);
v_contextDependent_3521_ = lean_ctor_get_uint8(v___y_3499_, sizeof(void*)*2 + 1);
v_isSharedCheck_3550_ = !lean_is_exclusive(v___y_3499_);
if (v_isSharedCheck_3550_ == 0)
{
v___x_3523_ = v___y_3499_;
v_isShared_3524_ = v_isSharedCheck_3550_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_proof_3520_);
lean_inc(v_e_x27_3519_);
lean_dec(v___y_3499_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3550_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
lean_object* v___y_3525_; uint8_t v___y_3526_; 
lean_inc_ref(v_e_x27_3519_);
lean_inc(v_val_3438_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_tryMatchEquations(v_val_3438_, v_e_x27_3519_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___y_3525_ = _res.v0;
v___y_3526_ = _res.v1;
}
if (v___y_3526_ == 0)
{
if (lean_obj_tag(v___y_3525_) == 0)
{
uint8_t v_done_3527_; uint8_t v_contextDependent_3528_; uint8_t v___y_3530_; 
v_done_3527_ = lean_ctor_get_uint8(v___y_3525_, 0);
v_contextDependent_3528_ = lean_ctor_get_uint8(v___y_3525_, 1);
lean_dec_ref_known(v___y_3525_, 0);
if (v_contextDependent_3521_ == 0)
{
v___y_3530_ = v_contextDependent_3528_;
goto v___jp_3529_;
}
else
{
v___y_3530_ = v_contextDependent_3521_;
goto v___jp_3529_;
}
v___jp_3529_:
{
lean_object* v___x_3532_; 
lean_inc_ref(v_e_x27_3519_);
if (v_isShared_3524_ == 0)
{
v___x_3532_ = v___x_3523_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v_e_x27_3519_);
lean_ctor_set(v_reuseFailAlloc_3533_, 1, v_proof_3520_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
lean_ctor_set_uint8(v___x_3532_, sizeof(void*)*2, v_done_3527_);
lean_ctor_set_uint8(v___x_3532_, sizeof(void*)*2 + 1, v___y_3530_);
v_a_3443_ = v___x_3532_;
v_e_x27_3444_ = v_e_x27_3519_;
goto v___jp_3442_;
}
}
}
else
{
lean_object* v_e_x27_3534_; lean_object* v_proof_3535_; uint8_t v_done_3536_; uint8_t v_contextDependent_3537_; lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3549_; 
lean_del_object(v___x_3523_);
v_e_x27_3534_ = lean_ctor_get(v___y_3525_, 0);
v_proof_3535_ = lean_ctor_get(v___y_3525_, 1);
v_done_3536_ = lean_ctor_get_uint8(v___y_3525_, sizeof(void*)*2);
v_contextDependent_3537_ = lean_ctor_get_uint8(v___y_3525_, sizeof(void*)*2 + 1);
v_isSharedCheck_3549_ = !lean_is_exclusive(v___y_3525_);
if (v_isSharedCheck_3549_ == 0)
{
v___x_3539_ = v___y_3525_;
v_isShared_3540_ = v_isSharedCheck_3549_;
goto v_resetjp_3538_;
}
else
{
lean_inc(v_proof_3535_);
lean_inc(v_e_x27_3534_);
lean_dec(v___y_3525_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3549_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
lean_object* v___y_3541_; uint8_t v___y_3542_; 
lean_inc_ref(v_e_x27_3534_);
lean_inc_ref(v_e_3422_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_3422_, v_e_x27_3519_, v_proof_3520_, v_e_x27_3534_, v_proof_3535_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___y_3541_ = _res.v0;
v___y_3542_ = _res.v1;
}
if (v___y_3542_ == 0)
{
uint8_t v___y_3544_; 
if (v_contextDependent_3521_ == 0)
{
v___y_3544_ = v_contextDependent_3537_;
goto v___jp_3543_;
}
else
{
v___y_3544_ = v_contextDependent_3521_;
goto v___jp_3543_;
}
v___jp_3543_:
{
lean_object* v___x_3546_; 
lean_inc_ref(v_e_x27_3534_);
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 1, v___y_3541_);
v___x_3546_ = v___x_3539_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v_e_x27_3534_);
lean_ctor_set(v_reuseFailAlloc_3547_, 1, v___y_3541_);
lean_ctor_set_uint8(v_reuseFailAlloc_3547_, sizeof(void*)*2, v_done_3536_);
v___x_3546_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
lean_ctor_set_uint8(v___x_3546_, sizeof(void*)*2 + 1, v___y_3544_);
v_a_3443_ = v___x_3546_;
v_e_x27_3444_ = v_e_x27_3534_;
goto v___jp_3442_;
}
}
}
else
{
uint8_t v_tag_3548_; 
lean_del_object(v___x_3539_);
lean_dec_ref(v_e_x27_3534_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3541_, v_tag_3548_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_3523_);
lean_dec_ref(v_proof_3520_);
lean_dec_ref(v_e_x27_3519_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res = {v___y_3525_, v___y_3526_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_3551_; 
v_e_x27_3551_ = lean_ctor_get(v___y_3499_, 0);
lean_inc_ref(v_e_x27_3551_);
v_a_3443_ = v___y_3499_;
v_e_x27_3444_ = v_e_x27_3551_;
goto v___jp_3442_;
}
}
}
else
{
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res = {v___y_3499_, v___y_3500_};
return _res;
}
}
else
{
lean_object* v___x_3552_; uint8_t v_tag_3553_; 
lean_dec(v___y_3491_);
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
v___x_3552_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1));
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___x_3552_, v_tag_3553_};
return _res;
}
v___jp_3442_:
{
lean_object* v_toCold_3445_; lean_object* v_options_3446_; uint8_t v_hasTrace_3447_; 
v_toCold_3445_ = lean_ctor_get(v_a_3430_, 0);
v_options_3446_ = lean_ctor_get(v_toCold_3445_, 2);
v_hasTrace_3447_ = lean_ctor_get_uint8(v_options_3446_, sizeof(void*)*1);
if (v_hasTrace_3447_ == 0)
{
uint8_t v_tag_3448_; 
lean_dec_ref(v_e_x27_3444_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
v_tag_3448_ = 0;
struct lean_results_1 _res = {v_a_3443_, v_tag_3448_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; uint8_t v___x_3452_; 
v_inheritedTraceOptions_3449_ = lean_ctor_get(v_toCold_3445_, 11);
v___x_3450_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__1));
v___x_3451_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2, &l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2_once, _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__2);
v___x_3452_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3449_, v_options_3446_, v___x_3451_);
if (v___x_3452_ == 0)
{
uint8_t v_tag_3453_; 
lean_dec_ref(v_e_x27_3444_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
v_tag_3453_ = 0;
struct lean_results_1 _res = {v_a_3443_, v_tag_3453_};
return _res;
}
else
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___y_3465_; uint8_t v___y_3466_; 
v___x_3454_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4, &l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4_once, _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__4);
v___x_3455_ = l_Lean_MessageData_ofName(v_val_3438_);
v___x_3456_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3456_, 0, v___x_3454_);
lean_ctor_set(v___x_3456_, 1, v___x_3455_);
v___x_3457_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6, &l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6_once, _init_l_Lean_Meta_Tactic_Cbv_tryMatcher___closed__6);
v___x_3458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3458_, 0, v___x_3456_);
lean_ctor_set(v___x_3458_, 1, v___x_3457_);
v___x_3459_ = l_Lean_indentExpr(v_e_3422_);
v___x_3460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3460_, 0, v___x_3458_);
lean_ctor_set(v___x_3460_, 1, v___x_3459_);
v___x_3461_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9, &l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9_once, _init_l_Lean_Meta_Tactic_Cbv_reduceRecMatcher___closed__9);
v___x_3462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3460_);
lean_ctor_set(v___x_3462_, 1, v___x_3461_);
v___x_3463_ = l_Lean_indentExpr(v_e_x27_3444_);
v___x_3464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3464_, 0, v___x_3462_);
lean_ctor_set(v___x_3464_, 1, v___x_3463_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_reduceRecMatcher_spec__0___redArg(v___x_3450_, v___x_3464_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___y_3465_ = _res.v0;
v___y_3466_ = _res.v1;
}
if (v___y_3466_ == 0)
{
uint8_t v_tag_3467_; 
lean_dec(v___y_3465_);
v_tag_3467_ = 0;
struct lean_results_1 _res = {v_a_3443_, v_tag_3467_};
return _res;
}
else
{
uint8_t v_tag_3468_; 
lean_dec_ref(v_a_3443_);
v_tag_3468_ = 1;
struct lean_results_1 _res = {v___y_3465_, v_tag_3468_};
return _res;
}
}
}
}
v___jp_3469_:
{
if (lean_ptr_tag(v_a_3471_) == 1)
{
lean_object* v_e_x27_3472_; 
lean_dec_ref(v___y_3470_);
v_e_x27_3472_ = lean_ctor_get(v_a_3471_, 0);
lean_inc_ref(v_e_x27_3472_);
v_a_3443_ = v_a_3471_;
v_e_x27_3444_ = v_e_x27_3472_;
goto v___jp_3442_;
}
else
{
lean_dec_ref(v_a_3471_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3470_);
lean_dec_ref(v___y_3470_);
return _res;
}
}
v___jp_3473_:
{
lean_object* v___x_3477_; lean_object* v___x_3479_; 
lean_dec_ref(v___y_3475_);
v___x_3477_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3474_);
lean_inc_ref(v___x_3477_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set_tag(v___x_3440_, 0);
lean_ctor_set(v___x_3440_, 0, v___x_3477_);
v___x_3479_ = v___x_3440_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3480_; 
v_reuseFailAlloc_3480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3480_, 0, v___x_3477_);
v___x_3479_ = v_reuseFailAlloc_3480_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
v___y_3470_ = v___x_3479_;
v_a_3471_ = v___x_3477_;
goto v___jp_3469_;
}
}
v___jp_3481_:
{
if (lean_ptr_tag(v_a_3483_) == 0)
{
uint8_t v_done_3484_; 
v_done_3484_ = lean_ctor_get_uint8(v_a_3483_, 0);
if (v_done_3484_ == 0)
{
uint8_t v_contextDependent_3485_; lean_object* v___x_3486_; 
lean_dec_ref(v___y_3482_);
v_contextDependent_3485_ = lean_ctor_get_uint8(v_a_3483_, 1);
lean_dec_ref_known(v_a_3483_, 0);
lean_inc_ref(v_e_3422_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(v_e_3422_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v___x_3486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3486_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3486_) == 0)
{
if (v_contextDependent_3485_ == 0)
{
lean_object* v_a_3487_; 
lean_del_object(v___x_3440_);
v_a_3487_ = lean_ctor_get(v___x_3486_, 0);
lean_inc(v_a_3487_);
v___y_3470_ = v___x_3486_;
v_a_3471_ = v_a_3487_;
goto v___jp_3469_;
}
else
{
lean_object* v_a_3488_; uint8_t v___x_3489_; 
v_a_3488_ = lean_ctor_get(v___x_3486_, 0);
lean_inc(v_a_3488_);
v___x_3489_ = 0;
v___y_3474_ = v_a_3488_;
v___y_3475_ = v___x_3486_;
v___y_3476_ = v___x_3489_;
goto v___jp_3473_;
}
}
else
{
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3486_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3486_);
lean_dec_ref(v___x_3486_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_3483_, 0);
lean_del_object(v___x_3440_);
lean_dec(v_val_3438_);
lean_dec_ref(v_e_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3482_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3482_);
lean_dec_ref(v___y_3482_);
return _res;
}
}
else
{
lean_object* v_e_x27_3490_; 
lean_dec_ref(v___y_3482_);
lean_del_object(v___x_3440_);
v_e_x27_3490_ = lean_ctor_get(v_a_3483_, 0);
lean_inc_ref(v_e_x27_3490_);
v_a_3443_ = v_a_3483_;
v_e_x27_3444_ = v_e_x27_3490_;
goto v___jp_3442_;
}
}
}
}
else
{
lean_object* v___x_3555_; uint8_t v_tag_3556_; 
lean_dec(v___x_3437_);
lean_dec_ref(v_e_3422_);
v___x_3555_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_rewriteDecidableInstance___closed__1));
v_tag_3556_ = 0;
struct lean_results_1 _res = {v___x_3555_, v_tag_3556_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_tryMatcher___boxed(lean_object* v_e_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_){
_start:
{
lean_object* v_res_3568_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_tryMatcher(v_e_3557_, v_a_3558_, v_a_3559_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_, v_a_3565_, v_a_3566_);
v_res_3568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3568_, 0, _res.v0);
}
lean_dec(v_a_3566_);
lean_dec_ref(v_a_3565_);
lean_dec(v_a_3564_);
lean_dec_ref(v_a_3563_);
lean_dec(v_a_3562_);
lean_dec_ref(v_a_3561_);
lean_dec(v_a_3560_);
lean_dec_ref(v_a_3559_);
lean_dec(v_a_3558_);
return v_res_3568_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_Opaque(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NoncomputableAttr(uint8_t builtin);
lean_object* runtime_initialize_Init_CbvSimproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(uint8_t builtin) {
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
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_Opaque(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NoncomputableAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__26_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_17____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1644260207____hygCtx___hyg_19____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__43_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_17____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIteCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_2250268465____hygCtx___hyg_19____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__60_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_14____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Sym_Simp_simpDecideCbv_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_4092751164____hygCtx___hyg_16____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__68_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_17____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpCbvCond_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_1681263823____hygCtx___hyg_19____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0____regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__76_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_17____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec___regBuiltin___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_simpDecidableRec_declare__1_00___x40_Lean_Meta_Tactic_Cbv_ControlFlow_3437262075____hygCtx___hyg_19____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_Opaque(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NoncomputableAttr(uint8_t builtin);
lean_object* initialize_Init_CbvSimproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Cbv_ControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_Opaque(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NoncomputableAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Cbv_ControlFlow(builtin);
}
#ifdef __cplusplus
}
#endif
