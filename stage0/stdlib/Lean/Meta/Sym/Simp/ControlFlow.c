// Lean compiler output
// Module: Lean.Meta.Sym.Simp.ControlFlow
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InferType import Lean.Meta.Sym.Simp.App import Lean.Meta.Sym.Simp.Result import Lean.Meta.Sym.Simp.Rewrite import Lean.Meta.Sym.Simp.Discharger import Lean.Meta.Sym.Simp.TheoremsLookup import Lean.Meta.Sym.Util import Lean.Meta.Sym.Reduce import Lean.Meta.WHNF import Lean.Meta.Match.Value import Lean.Meta.AppBuilder import Init.Sym.Lemmas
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
size_t lean_ptr_addr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResult(uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFn(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_getMatchTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_propagateOverApplied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_markAsNotDone(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ite_false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(217, 231, 214, 152, 207, 100, 121, 38)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ite_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(28, 219, 17, 217, 43, 100, 109, 98)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(149, 115, 5, 135, 85, 70, 205, 95)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ite_eq_right_of_eq_false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(85, 26, 223, 35, 242, 130, 83, 13)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ite_eq_left_of_eq_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(73, 84, 15, 184, 226, 12, 142, 9)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__16_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 21, 178, 198, 97, 164, 246, 137)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dite_false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(78, 119, 178, 178, 249, 126, 188, 7)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "dite_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(65, 218, 189, 96, 14, 237, 238, 210)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mpr_prop"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(169, 177, 76, 157, 211, 15, 217, 219)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mpr_not"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__22_value),LEAN_SCALAR_PTR_LITERAL(121, 56, 250, 51, 9, 123, 141, 181)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__25_value),LEAN_SCALAR_PTR_LITERAL(72, 238, 116, 219, 106, 19, 52, 46)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "dite_eq_right_of_eq_false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__27 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__27_value),LEAN_SCALAR_PTR_LITERAL(181, 72, 248, 145, 136, 9, 228, 221)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__28 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "dite_eq_left_of_eq_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__29 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__29_value),LEAN_SCALAR_PTR_LITERAL(36, 253, 19, 136, 170, 78, 36, 13)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__30 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__30_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "cond_false"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(183, 254, 30, 71, 207, 190, 109, 169)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "cond_true"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(202, 229, 240, 170, 21, 237, 212, 14)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "cond_cond_congr"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(41, 228, 101, 80, 96, 119, 204, 25)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "cond_cond_eq_false"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(22, 101, 151, 22, 186, 118, 232, 224)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "cond_cond_eq_true"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(52, 237, 153, 45, 203, 196, 217, 147)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpCond___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpControl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceControl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(lean_object* v_f_1_, lean_object* v_a_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___y_11_; lean_object* v___x_15_; uint8_t v_debug_16_; 
v___x_15_ = lean_st_ref_get(v___y_4_);
v_debug_16_ = lean_ctor_get_uint8(v___x_15_, sizeof(void*)*13);
lean_dec(v___x_15_);
if (v_debug_16_ == 0)
{
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
lean_object* v___y_17_; uint8_t v___y_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___y_19_; uint8_t v___y_20_; 
lean_dec(v___y_17_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_dec(v___y_19_);
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
uint8_t v_tag_21_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_21_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_21_};
return _res;
}
}
else
{
uint8_t v_tag_22_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_22_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_22_};
return _res;
}
}
v___jp_10_:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Expr_app___override(v_f_1_, v_a_2_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_12_, v___y_11_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg___boxed(lean_object* v_f_23_, lean_object* v_a_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v_f_23_, v_a_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1(lean_object* v_f_33_, lean_object* v_a_u2081_34_, lean_object* v_a_u2082_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
lean_object* v___y_46_; uint8_t v___y_47_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v_f_33_, v_a_u2081_34_, v___y_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v___y_46_ = _res.v0;
v___y_47_ = _res.v1;
}
if (v___y_47_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v___y_46_, v_a_u2082_35_, v___y_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
}
else
{
lean_dec_ref(v_a_u2082_35_);
struct lean_results_1 _res = {v___y_46_, v___y_47_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1___boxed(lean_object* v_f_50_, lean_object* v_a_u2081_51_, lean_object* v_a_u2082_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1(v_f_50_, v_a_u2081_51_, v_a_u2082_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0(lean_object* v_f_64_, lean_object* v_a_u2081_65_, lean_object* v_a_u2082_66_, lean_object* v_a_u2083_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v___y_78_; uint8_t v___y_79_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0_spec__1(v_f_64_, v_a_u2081_65_, v_a_u2082_66_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
if (v___y_79_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v___y_78_, v_a_u2083_67_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
}
else
{
lean_dec_ref(v_a_u2083_67_);
struct lean_results_1 _res = {v___y_78_, v___y_79_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0___boxed(lean_object* v_f_82_, lean_object* v_a_u2081_83_, lean_object* v_a_u2082_84_, lean_object* v_a_u2083_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0(v_f_82_, v_a_u2081_83_, v_a_u2082_84_, v_a_u2083_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0(lean_object* v_f_97_, lean_object* v_a_u2081_98_, lean_object* v_a_u2082_99_, lean_object* v_a_u2083_100_, lean_object* v_a_u2084_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v___y_112_; uint8_t v___y_113_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0(v_f_97_, v_a_u2081_98_, v_a_u2082_99_, v_a_u2083_100_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v___y_112_, v_a_u2084_101_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
}
else
{
lean_dec_ref(v_a_u2084_101_);
struct lean_results_1 _res = {v___y_112_, v___y_113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0___boxed(lean_object* v_f_116_, lean_object* v_a_u2081_117_, lean_object* v_a_u2082_118_, lean_object* v_a_u2083_119_, lean_object* v_a_u2084_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0(v_f_116_, v_a_u2081_117_, v_a_u2082_118_, v_a_u2083_119_, v_a_u2084_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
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
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8(void){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_144_ = lean_box(0);
v___x_145_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__7));
v___x_146_ = l_Lean_mkConst(v___x_145_, v___x_144_);
return v___x_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0(uint8_t v___x_160_, lean_object* v_e_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_175_ = l_Lean_Expr_cleanupAnnotations(v_e_161_);
v___x_176_ = l_Lean_Expr_isApp(v___x_175_);
if (v___x_176_ == 0)
{
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = l_Lean_Expr_appFnCleanup___redArg(v___x_175_);
v___x_178_ = l_Lean_Expr_isApp(v___x_177_);
if (v___x_178_ == 0)
{
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = l_Lean_Expr_appFnCleanup___redArg(v___x_177_);
v___x_180_ = l_Lean_Expr_isApp(v___x_179_);
if (v___x_180_ == 0)
{
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = l_Lean_Expr_appFnCleanup___redArg(v___x_179_);
v___x_182_ = l_Lean_Expr_isApp(v___x_181_);
if (v___x_182_ == 0)
{
lean_dec_ref(v___x_181_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = l_Lean_Expr_appFnCleanup___redArg(v___x_181_);
v___x_184_ = l_Lean_Expr_isApp(v___x_183_);
if (v___x_184_ == 0)
{
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_181_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_185_ = l_Lean_Expr_appFnCleanup___redArg(v___x_183_);
v___x_186_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__1));
v___x_187_ = l_Lean_Expr_isConstOf(v___x_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_dec_ref(v___x_185_);
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_181_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_161_);
goto v___jp_172_;
}
else
{
lean_object* v_arg_188_; lean_object* v_arg_189_; lean_object* v_arg_190_; lean_object* v_arg_191_; lean_object* v_arg_192_; lean_object* v___x_193_; 
v_arg_188_ = lean_ctor_get(v___x_175_, 1);
lean_inc_ref(v_arg_188_);
lean_dec_ref(v___x_175_);
v_arg_189_ = lean_ctor_get(v___x_177_, 1);
lean_inc_ref(v_arg_189_);
lean_dec_ref(v___x_177_);
v_arg_190_ = lean_ctor_get(v___x_179_, 1);
lean_inc_ref(v_arg_190_);
lean_dec_ref(v___x_179_);
v_arg_191_ = lean_ctor_get(v___x_181_, 1);
lean_inc_ref_n(v_arg_191_, 2);
lean_dec_ref(v___x_181_);
v_arg_192_ = lean_ctor_get(v___x_183_, 1);
lean_inc_ref(v_arg_192_);
lean_dec_ref(v___x_183_);
v___x_193_ = lean_sym_simp(v_arg_191_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
if (lean_ptr_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc(v_a_194_);
lean_dec_ref_known(v___x_193_, 1);
if (lean_obj_tag(v_a_194_) == 0)
{
uint8_t v_contextDependent_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
lean_dec_ref(v_e_161_);
v_contextDependent_195_ = lean_ctor_get_uint8(v_a_194_, 1);
lean_dec_ref_known(v_a_194_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_191_, v___y_165_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
uint8_t v___x_198_; 
v___x_198_ = lean_unbox(v___y_196_);
if (v___x_198_ == 0)
{
lean_object* v___y_199_; uint8_t v___y_200_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_arg_191_, v___y_165_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
lean_dec_ref(v_arg_191_);
if (v___y_200_ == 0)
{
uint8_t v___x_201_; 
v___x_201_ = lean_unbox(v___y_199_);
lean_dec(v___y_199_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; uint8_t v_tag_203_; 
lean_dec(v___y_196_);
lean_dec_ref(v_arg_192_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v___x_185_);
v___x_202_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_187_, v_contextDependent_195_);
v_tag_203_ = 0;
struct lean_results_1 _res = {v___x_202_, v_tag_203_};
return _res;
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; uint8_t v___x_209_; uint8_t v_tag_210_; 
v___x_204_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__3));
v___x_205_ = l_Lean_Expr_constLevels_x21(v___x_185_);
lean_dec_ref(v___x_185_);
v___x_206_ = l_Lean_mkConst(v___x_204_, v___x_205_);
lean_inc_ref(v_arg_188_);
v___x_207_ = l_Lean_mkApp4(v___x_206_, v_arg_192_, v_arg_190_, v_arg_189_, v_arg_188_);
v___x_208_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_208_, 0, v_arg_188_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
v___x_209_ = lean_unbox(v___y_196_);
lean_dec(v___y_196_);
lean_ctor_set_uint8(v___x_208_, sizeof(void*)*2, v___x_209_);
lean_ctor_set_uint8(v___x_208_, sizeof(void*)*2 + 1, v_contextDependent_195_);
v_tag_210_ = 0;
struct lean_results_1 _res = {v___x_208_, v_tag_210_};
return _res;
}
}
else
{
uint8_t v_tag_211_; 
lean_dec(v___y_196_);
lean_dec_ref(v_arg_192_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v___x_185_);
v_tag_211_ = 1;
struct lean_results_1 _res = {v___y_199_, v_tag_211_};
return _res;
}
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v_tag_217_; 
lean_dec(v___y_196_);
lean_dec_ref(v_arg_191_);
v___x_212_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__5));
v___x_213_ = l_Lean_Expr_constLevels_x21(v___x_185_);
lean_dec_ref(v___x_185_);
v___x_214_ = l_Lean_mkConst(v___x_212_, v___x_213_);
lean_inc_ref(v_arg_189_);
v___x_215_ = l_Lean_mkApp4(v___x_214_, v_arg_192_, v_arg_190_, v_arg_189_, v_arg_188_);
v___x_216_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_216_, 0, v_arg_189_);
lean_ctor_set(v___x_216_, 1, v___x_215_);
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*2, v___x_160_);
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*2 + 1, v_contextDependent_195_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
}
else
{
uint8_t v_tag_218_; 
lean_dec_ref(v_arg_192_);
lean_dec_ref(v_arg_191_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v___x_185_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_218_};
return _res;
}
}
else
{
lean_object* v_e_x27_219_; lean_object* v_proof_220_; uint8_t v_contextDependent_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_274_; 
lean_dec_ref(v_arg_192_);
lean_dec_ref(v_arg_191_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v___x_185_);
v_e_x27_219_ = lean_ctor_get(v_a_194_, 0);
v_proof_220_ = lean_ctor_get(v_a_194_, 1);
v_contextDependent_221_ = lean_ctor_get_uint8(v_a_194_, sizeof(void*)*2 + 1);
v_isSharedCheck_274_ = !lean_is_exclusive(v_a_194_);
if (v_isSharedCheck_274_ == 0)
{
v___x_223_ = v_a_194_;
v_isShared_224_ = v_isSharedCheck_274_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_proof_220_);
lean_inc(v_e_x27_219_);
lean_dec(v_a_194_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_274_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___y_225_; uint8_t v___y_226_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_219_, v___y_165_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
uint8_t v___x_227_; 
v___x_227_ = lean_unbox(v___y_225_);
if (v___x_227_ == 0)
{
lean_object* v___y_228_; uint8_t v___y_229_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_x27_219_, v___y_165_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
uint8_t v___x_230_; 
v___x_230_ = lean_unbox(v___y_228_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
lean_dec(v___y_225_);
v___x_231_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8);
lean_inc_ref(v_e_x27_219_);
v___x_232_ = l_Lean_Expr_app___override(v___x_231_, v_e_x27_219_);
v___x_233_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_232_, v___x_233_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
if (lean_obj_tag(v___y_234_) == 1)
{
lean_object* v_a_236_; lean_object* v___y_237_; uint8_t v___y_238_; 
lean_dec(v___y_228_);
v_a_236_ = lean_ctor_get(v___y_234_, 0);
lean_inc(v_a_236_);
lean_dec_ref_known(v___y_234_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_a_236_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v___x_239_ = lean_unsigned_to_nat(4u);
v___x_240_ = l_Lean_Expr_getBoundedAppFn(v___x_239_, v_e_161_);
lean_inc(v___y_237_);
lean_inc_ref(v_e_x27_219_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0(v___x_240_, v_e_x27_219_, v___y_237_, v_arg_189_, v_arg_188_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_243_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__12));
v___x_244_ = l_Lean_Expr_replaceFn(v_e_161_, v___x_243_);
v___x_245_ = l_Lean_mkApp3(v___x_244_, v_e_x27_219_, v___y_237_, v_proof_220_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_245_);
lean_ctor_set(v___x_223_, 0, v___y_241_);
v___x_247_ = v___x_223_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___y_241_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___x_245_);
lean_ctor_set_uint8(v_reuseFailAlloc_249_, sizeof(void*)*2 + 1, v_contextDependent_221_);
v___x_247_ = v_reuseFailAlloc_249_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
uint8_t v_tag_248_; 
lean_ctor_set_uint8(v___x_247_, sizeof(void*)*2, v___x_187_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
else
{
uint8_t v_tag_250_; 
lean_dec(v___y_237_);
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_e_161_);
v_tag_250_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_250_};
return _res;
}
}
else
{
uint8_t v_tag_251_; 
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_e_161_);
v_tag_251_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_251_};
return _res;
}
}
else
{
lean_object* v___x_252_; uint8_t v___x_253_; uint8_t v___x_254_; uint8_t v_tag_255_; 
lean_dec(v___y_234_);
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_e_161_);
v___x_252_ = lean_alloc_ctor(0, 0, 2);
v___x_253_ = lean_unbox(v___y_228_);
lean_ctor_set_uint8(v___x_252_, 0, v___x_253_);
v___x_254_ = lean_unbox(v___y_228_);
lean_dec(v___y_228_);
lean_ctor_set_uint8(v___x_252_, 1, v___x_254_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_255_};
return _res;
}
}
else
{
uint8_t v_tag_256_; 
lean_dec(v___y_228_);
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_e_161_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_234_, v_tag_256_};
return _res;
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
lean_dec(v___y_228_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
v___x_257_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__14));
v___x_258_ = l_Lean_Expr_replaceFn(v_e_161_, v___x_257_);
v___x_259_ = l_Lean_Expr_app___override(v___x_258_, v_proof_220_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_259_);
lean_ctor_set(v___x_223_, 0, v_arg_188_);
v___x_261_ = v___x_223_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_arg_188_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v___x_259_);
v___x_261_ = v_reuseFailAlloc_264_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
uint8_t v___x_262_; uint8_t v_tag_263_; 
v___x_262_ = lean_unbox(v___y_225_);
lean_dec(v___y_225_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*2, v___x_262_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*2 + 1, v_contextDependent_221_);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_263_};
return _res;
}
}
}
else
{
uint8_t v_tag_265_; 
lean_dec(v___y_225_);
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_e_161_);
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_228_, v_tag_265_};
return _res;
}
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_270_; 
lean_dec(v___y_225_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_188_);
v___x_266_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__16));
v___x_267_ = l_Lean_Expr_replaceFn(v_e_161_, v___x_266_);
v___x_268_ = l_Lean_Expr_app___override(v___x_267_, v_proof_220_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_268_);
lean_ctor_set(v___x_223_, 0, v_arg_189_);
v___x_270_ = v___x_223_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_arg_189_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v___x_268_);
lean_ctor_set_uint8(v_reuseFailAlloc_272_, sizeof(void*)*2 + 1, v_contextDependent_221_);
v___x_270_ = v_reuseFailAlloc_272_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
uint8_t v_tag_271_; 
lean_ctor_set_uint8(v___x_270_, sizeof(void*)*2, v___x_160_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
}
}
else
{
uint8_t v_tag_273_; 
lean_del_object(v___x_223_);
lean_dec_ref(v_proof_220_);
lean_dec_ref(v_e_x27_219_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_e_161_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_273_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_192_);
lean_dec_ref(v_arg_191_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v___x_185_);
lean_dec_ref(v_e_161_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_193_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_193_);
lean_dec_ref(v___x_193_);
return _res;
}
}
}
}
}
}
}
v___jp_172_:
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
v___x_173_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_173_, 0, v___x_160_);
lean_ctor_set_uint8(v___x_173_, 1, v___x_160_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___boxed(lean_object* v___x_275_, lean_object* v_e_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
uint8_t v___x_14922__boxed_287_; lean_object* v_res_288_; 
v___x_14922__boxed_287_ = lean_unbox(v___x_275_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0(v___x_14922__boxed_287_, v_e_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte(lean_object* v_e_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_numArgs_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v_numArgs_300_ = l_Lean_Expr_getAppNumArgs(v_e_289_);
v___x_301_ = lean_unsigned_to_nat(5u);
v___x_302_ = lean_nat_dec_lt(v_numArgs_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___f_304_; lean_object* v___x_305_; lean_object* v___y_306_; uint8_t v___y_307_; 
v___x_303_ = lean_box(v___x_302_);
v___f_304_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___boxed), 12, 1);
lean_closure_set(v___f_304_, 0, v___x_303_);
v___x_305_ = lean_nat_sub(v_numArgs_300_, v___x_301_);
lean_dec(v_numArgs_300_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_289_, v___x_305_, v___f_304_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
lean_dec(v___x_305_);
struct lean_results_1 _res = {v___y_306_, v___y_307_};
return _res;
}
else
{
uint8_t v___x_308_; lean_object* v___x_309_; uint8_t v_tag_310_; 
lean_dec(v_numArgs_300_);
lean_dec_ref(v_e_289_);
v___x_308_ = 0;
v___x_309_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_309_, 0, v___x_302_);
lean_ctor_set_uint8(v___x_309_, 1, v___x_308_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___boxed(lean_object* v_e_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte(v_e_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_);
v_res_322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_322_, 0, _res.v0);
}
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
return v_res_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1(lean_object* v_f_323_, lean_object* v_a_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___redArg(v_f_323_, v_a_324_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1___boxed(lean_object* v_f_337_, lean_object* v_a_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__1(v_f_337_, v_a_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
return v_res_349_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4(void){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_356_ = lean_box(0);
v___x_357_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__3));
v___x_358_ = l_Lean_mkConst(v___x_357_, v___x_356_);
return v___x_358_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5(void){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_359_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__4);
v___x_360_ = lean_unsigned_to_nat(1u);
v___x_361_ = lean_mk_empty_array_with_capacity(v___x_360_);
v___x_362_ = lean_array_push(v___x_361_, v___x_359_);
return v___x_362_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_371_ = lean_box(0);
v___x_372_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__10));
v___x_373_ = l_Lean_mkConst(v___x_372_, v___x_371_);
return v___x_373_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12(void){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__11);
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_mk_empty_array_with_capacity(v___x_375_);
v___x_377_ = lean_array_push(v___x_376_, v___x_374_);
return v___x_377_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_389_ = lean_box(0);
v___x_390_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__19));
v___x_391_ = l_Lean_mkConst(v___x_390_, v___x_389_);
return v___x_391_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21(void){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = lean_unsigned_to_nat(0u);
v___x_393_ = l_Lean_mkBVar(v___x_392_);
return v___x_393_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_box(0);
v___x_399_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__23));
v___x_400_ = l_Lean_mkConst(v___x_399_, v___x_398_);
return v___x_400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0(uint8_t v___x_412_, lean_object* v_e_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v___x_427_; uint8_t v___x_428_; 
v___x_427_ = l_Lean_Expr_cleanupAnnotations(v_e_413_);
v___x_428_ = l_Lean_Expr_isApp(v___x_427_);
if (v___x_428_ == 0)
{
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_429_ = l_Lean_Expr_appFnCleanup___redArg(v___x_427_);
v___x_430_ = l_Lean_Expr_isApp(v___x_429_);
if (v___x_430_ == 0)
{
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_431_ = l_Lean_Expr_appFnCleanup___redArg(v___x_429_);
v___x_432_ = l_Lean_Expr_isApp(v___x_431_);
if (v___x_432_ == 0)
{
lean_dec_ref(v___x_431_);
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_433_ = l_Lean_Expr_appFnCleanup___redArg(v___x_431_);
v___x_434_ = l_Lean_Expr_isApp(v___x_433_);
if (v___x_434_ == 0)
{
lean_dec_ref(v___x_433_);
lean_dec_ref(v___x_431_);
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_435_ = l_Lean_Expr_appFnCleanup___redArg(v___x_433_);
v___x_436_ = l_Lean_Expr_isApp(v___x_435_);
if (v___x_436_ == 0)
{
lean_dec_ref(v___x_435_);
lean_dec_ref(v___x_433_);
lean_dec_ref(v___x_431_);
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_437_ = l_Lean_Expr_appFnCleanup___redArg(v___x_435_);
v___x_438_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__1));
v___x_439_ = l_Lean_Expr_isConstOf(v___x_437_, v___x_438_);
if (v___x_439_ == 0)
{
lean_dec_ref(v___x_437_);
lean_dec_ref(v___x_435_);
lean_dec_ref(v___x_433_);
lean_dec_ref(v___x_431_);
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_e_413_);
goto v___jp_424_;
}
else
{
lean_object* v_arg_440_; lean_object* v_arg_441_; lean_object* v_arg_442_; lean_object* v_arg_443_; lean_object* v_arg_444_; lean_object* v___x_445_; 
v_arg_440_ = lean_ctor_get(v___x_427_, 1);
lean_inc_ref(v_arg_440_);
lean_dec_ref(v___x_427_);
v_arg_441_ = lean_ctor_get(v___x_429_, 1);
lean_inc_ref(v_arg_441_);
lean_dec_ref(v___x_429_);
v_arg_442_ = lean_ctor_get(v___x_431_, 1);
lean_inc_ref(v_arg_442_);
lean_dec_ref(v___x_431_);
v_arg_443_ = lean_ctor_get(v___x_433_, 1);
lean_inc_ref_n(v_arg_443_, 2);
lean_dec_ref(v___x_433_);
v_arg_444_ = lean_ctor_get(v___x_435_, 1);
lean_inc_ref(v_arg_444_);
lean_dec_ref(v___x_435_);
v___x_445_ = lean_sym_simp(v_arg_443_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
if (lean_ptr_tag(v___x_445_) == 0)
{
lean_object* v_a_446_; 
v_a_446_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v___x_445_, 1);
if (lean_obj_tag(v_a_446_) == 0)
{
uint8_t v_contextDependent_447_; lean_object* v___y_448_; uint8_t v___y_449_; 
lean_dec_ref(v_e_413_);
v_contextDependent_447_ = lean_ctor_get_uint8(v_a_446_, 1);
lean_dec_ref_known(v_a_446_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_443_, v___y_417_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
uint8_t v___x_450_; 
v___x_450_ = lean_unbox(v___y_448_);
if (v___x_450_ == 0)
{
lean_object* v___y_451_; uint8_t v___y_452_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_arg_443_, v___y_417_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
lean_dec_ref(v_arg_443_);
if (v___y_452_ == 0)
{
uint8_t v___x_453_; 
v___x_453_ = lean_unbox(v___y_451_);
lean_dec(v___y_451_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; uint8_t v_tag_455_; 
lean_dec(v___y_448_);
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
v___x_454_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_439_, v_contextDependent_447_);
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
else
{
lean_object* v___x_456_; uint8_t v___x_457_; uint8_t v___x_458_; lean_object* v___x_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
v___x_456_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__5);
v___x_457_ = lean_unbox(v___y_448_);
v___x_458_ = lean_unbox(v___y_448_);
lean_inc_ref(v_arg_440_);
v___x_459_ = l_Lean_Expr_betaRev(v_arg_440_, v___x_456_, v___x_457_, v___x_458_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_459_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; uint8_t v_tag_468_; 
v___x_462_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__7));
v___x_463_ = l_Lean_Expr_constLevels_x21(v___x_437_);
lean_dec_ref(v___x_437_);
v___x_464_ = l_Lean_mkConst(v___x_462_, v___x_463_);
v___x_465_ = l_Lean_mkApp4(v___x_464_, v_arg_444_, v_arg_442_, v_arg_441_, v_arg_440_);
v___x_466_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_466_, 0, v___y_460_);
lean_ctor_set(v___x_466_, 1, v___x_465_);
v___x_467_ = lean_unbox(v___y_448_);
lean_dec(v___y_448_);
lean_ctor_set_uint8(v___x_466_, sizeof(void*)*2, v___x_467_);
lean_ctor_set_uint8(v___x_466_, sizeof(void*)*2 + 1, v_contextDependent_447_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v___x_466_, v_tag_468_};
return _res;
}
else
{
uint8_t v_tag_469_; 
lean_dec(v___y_448_);
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_460_, v_tag_469_};
return _res;
}
}
}
else
{
uint8_t v_tag_470_; 
lean_dec(v___y_448_);
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_470_};
return _res;
}
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
lean_dec(v___y_448_);
lean_dec_ref(v_arg_443_);
v___x_471_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__12);
lean_inc_ref(v_arg_441_);
v___x_472_ = l_Lean_Expr_betaRev(v_arg_441_, v___x_471_, v___x_412_, v___x_412_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_472_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v_tag_480_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__14));
v___x_476_ = l_Lean_Expr_constLevels_x21(v___x_437_);
lean_dec_ref(v___x_437_);
v___x_477_ = l_Lean_mkConst(v___x_475_, v___x_476_);
v___x_478_ = l_Lean_mkApp4(v___x_477_, v_arg_444_, v_arg_442_, v_arg_441_, v_arg_440_);
v___x_479_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_479_, 0, v___y_473_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
lean_ctor_set_uint8(v___x_479_, sizeof(void*)*2, v___x_412_);
lean_ctor_set_uint8(v___x_479_, sizeof(void*)*2 + 1, v_contextDependent_447_);
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
else
{
uint8_t v_tag_481_; 
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
v_tag_481_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_481_};
return _res;
}
}
}
else
{
uint8_t v_tag_482_; 
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_482_};
return _res;
}
}
else
{
lean_object* v_e_x27_483_; lean_object* v_proof_484_; uint8_t v_contextDependent_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_591_; 
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v___x_437_);
v_e_x27_483_ = lean_ctor_get(v_a_446_, 0);
v_proof_484_ = lean_ctor_get(v_a_446_, 1);
v_contextDependent_485_ = lean_ctor_get_uint8(v_a_446_, sizeof(void*)*2 + 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_a_446_);
if (v_isSharedCheck_591_ == 0)
{
v___x_487_ = v_a_446_;
v_isShared_488_ = v_isSharedCheck_591_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_proof_484_);
lean_inc(v_e_x27_483_);
lean_dec(v_a_446_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_591_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___y_489_; uint8_t v___y_490_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_483_, v___y_417_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
if (v___y_490_ == 0)
{
uint8_t v___x_491_; 
v___x_491_ = lean_unbox(v___y_489_);
if (v___x_491_ == 0)
{
lean_object* v___y_492_; uint8_t v___y_493_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_e_x27_483_, v___y_417_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
uint8_t v___x_494_; 
v___x_494_ = lean_unbox(v___y_492_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
lean_dec(v___y_489_);
v___x_495_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__8);
lean_inc_ref(v_e_x27_483_);
v___x_496_ = l_Lean_Expr_app___override(v___x_495_, v_e_x27_483_);
v___x_497_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_496_, v___x_497_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
if (lean_obj_tag(v___y_498_) == 1)
{
lean_object* v_a_500_; lean_object* v___y_501_; uint8_t v___y_502_; 
v_a_500_ = lean_ctor_get(v___y_498_, 0);
lean_inc(v_a_500_);
lean_dec_ref_known(v___y_498_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_a_500_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v___x_503_ = lean_unsigned_to_nat(4u);
v___x_504_ = l_Lean_Expr_getBoundedAppFn(v___x_503_, v_e_413_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_proof_484_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___x_507_; uint8_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; uint8_t v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v___x_507_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__16));
v___x_508_ = 0;
v___x_509_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__20);
v___x_510_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__21);
lean_inc(v___y_505_);
lean_inc_ref_n(v_e_x27_483_, 2);
lean_inc_ref(v_arg_443_);
v___x_511_ = l_Lean_mkApp4(v___x_509_, v_arg_443_, v_e_x27_483_, v___y_505_, v___x_510_);
v___x_512_ = lean_unsigned_to_nat(1u);
v___x_513_ = lean_mk_empty_array_with_capacity(v___x_512_);
lean_inc_ref(v___x_513_);
v___x_514_ = lean_array_push(v___x_513_, v___x_511_);
v___x_515_ = lean_unbox(v___y_492_);
v___x_516_ = lean_unbox(v___y_492_);
v___x_517_ = l_Lean_Expr_betaRev(v_arg_441_, v___x_514_, v___x_515_, v___x_516_);
lean_dec_ref(v___x_514_);
v___x_518_ = l_Lean_mkLambda(v___x_507_, v___x_508_, v_e_x27_483_, v___x_517_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_518_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; uint8_t v___x_525_; uint8_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
lean_inc_ref_n(v_e_x27_483_, 2);
v___x_521_ = l_Lean_mkNot(v_e_x27_483_);
v___x_522_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24, &l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24_once, _init_l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__24);
lean_inc(v___y_505_);
v___x_523_ = l_Lean_mkApp4(v___x_522_, v_arg_443_, v_e_x27_483_, v___y_505_, v___x_510_);
v___x_524_ = lean_array_push(v___x_513_, v___x_523_);
v___x_525_ = lean_unbox(v___y_492_);
v___x_526_ = lean_unbox(v___y_492_);
lean_dec(v___y_492_);
v___x_527_ = l_Lean_Expr_betaRev(v_arg_440_, v___x_524_, v___x_525_, v___x_526_);
lean_dec_ref(v___x_524_);
v___x_528_ = l_Lean_mkLambda(v___x_507_, v___x_508_, v___x_521_, v___x_527_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_528_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v___y_531_; uint8_t v___y_532_; 
lean_inc(v___y_501_);
lean_inc_ref(v_e_x27_483_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0(v___x_504_, v_e_x27_483_, v___y_501_, v___y_519_, v___y_529_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
if (v___y_532_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_537_; 
v___x_533_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__26));
v___x_534_ = l_Lean_Expr_replaceFn(v_e_413_, v___x_533_);
v___x_535_ = l_Lean_mkApp3(v___x_534_, v_e_x27_483_, v___y_501_, v___y_505_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 1, v___x_535_);
lean_ctor_set(v___x_487_, 0, v___y_531_);
v___x_537_ = v___x_487_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___y_531_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v___x_535_);
lean_ctor_set_uint8(v_reuseFailAlloc_539_, sizeof(void*)*2 + 1, v_contextDependent_485_);
v___x_537_ = v_reuseFailAlloc_539_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
uint8_t v_tag_538_; 
lean_ctor_set_uint8(v___x_537_, sizeof(void*)*2, v___x_439_);
v_tag_538_ = 0;
struct lean_results_1 _res = {v___x_537_, v_tag_538_};
return _res;
}
}
else
{
uint8_t v_tag_540_; 
lean_dec(v___y_505_);
lean_dec(v___y_501_);
lean_del_object(v___x_487_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_e_413_);
v_tag_540_ = 1;
struct lean_results_1 _res = {v___y_531_, v_tag_540_};
return _res;
}
}
else
{
uint8_t v_tag_541_; 
lean_dec(v___y_519_);
lean_dec(v___y_505_);
lean_dec_ref(v___x_504_);
lean_dec(v___y_501_);
lean_del_object(v___x_487_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_e_413_);
v_tag_541_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_541_};
return _res;
}
}
else
{
uint8_t v_tag_542_; 
lean_dec_ref(v___x_513_);
lean_dec(v___y_505_);
lean_dec_ref(v___x_504_);
lean_dec(v___y_501_);
lean_dec(v___y_492_);
lean_del_object(v___x_487_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_542_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_542_};
return _res;
}
}
else
{
uint8_t v_tag_543_; 
lean_dec_ref(v___x_504_);
lean_dec(v___y_501_);
lean_dec(v___y_492_);
lean_del_object(v___x_487_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_543_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_543_};
return _res;
}
}
else
{
uint8_t v_tag_544_; 
lean_dec(v___y_492_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_544_ = 1;
struct lean_results_1 _res = {v___y_501_, v_tag_544_};
return _res;
}
}
else
{
lean_object* v___x_545_; uint8_t v___x_546_; uint8_t v___x_547_; uint8_t v_tag_548_; 
lean_dec(v___y_498_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v___x_545_ = lean_alloc_ctor(0, 0, 2);
v___x_546_ = lean_unbox(v___y_492_);
lean_ctor_set_uint8(v___x_545_, 0, v___x_546_);
v___x_547_ = lean_unbox(v___y_492_);
lean_dec(v___y_492_);
lean_ctor_set_uint8(v___x_545_, 1, v___x_547_);
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_545_, v_tag_548_};
return _res;
}
}
else
{
uint8_t v_tag_549_; 
lean_dec(v___y_492_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_549_};
return _res;
}
}
else
{
lean_object* v___x_550_; lean_object* v___y_551_; uint8_t v___y_552_; 
lean_dec(v___y_492_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_441_);
lean_inc_ref(v_proof_484_);
v___x_550_ = l_Lean_Meta_mkOfEqFalseCore(v_arg_443_, v_proof_484_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_550_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
if (v___y_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; uint8_t v___x_557_; lean_object* v___x_558_; lean_object* v___y_559_; uint8_t v___y_560_; 
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_mk_empty_array_with_capacity(v___x_553_);
v___x_555_ = lean_array_push(v___x_554_, v___y_551_);
v___x_556_ = lean_unbox(v___y_489_);
v___x_557_ = lean_unbox(v___y_489_);
v___x_558_ = l_Lean_Expr_betaRev(v_arg_440_, v___x_555_, v___x_556_, v___x_557_);
lean_dec_ref(v___x_555_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_558_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_565_; 
v___x_561_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__28));
v___x_562_ = l_Lean_Expr_replaceFn(v_e_413_, v___x_561_);
v___x_563_ = l_Lean_Expr_app___override(v___x_562_, v_proof_484_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 1, v___x_563_);
lean_ctor_set(v___x_487_, 0, v___y_559_);
v___x_565_ = v___x_487_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___y_559_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_563_);
v___x_565_ = v_reuseFailAlloc_568_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
uint8_t v___x_566_; uint8_t v_tag_567_; 
v___x_566_ = lean_unbox(v___y_489_);
lean_dec(v___y_489_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*2, v___x_566_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*2 + 1, v_contextDependent_485_);
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_565_, v_tag_567_};
return _res;
}
}
else
{
uint8_t v_tag_569_; 
lean_dec(v___y_489_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_413_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_559_, v_tag_569_};
return _res;
}
}
else
{
uint8_t v_tag_570_; 
lean_dec(v___y_489_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_551_, v_tag_570_};
return _res;
}
}
}
else
{
uint8_t v_tag_571_; 
lean_dec(v___y_489_);
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_571_};
return _res;
}
}
else
{
lean_object* v___x_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
lean_dec(v___y_489_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_440_);
lean_inc_ref(v_proof_484_);
v___x_572_ = l_Lean_Meta_mkOfEqTrueCore(v_arg_443_, v_proof_484_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_572_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
v___x_575_ = lean_unsigned_to_nat(1u);
v___x_576_ = lean_mk_empty_array_with_capacity(v___x_575_);
v___x_577_ = lean_array_push(v___x_576_, v___y_573_);
v___x_578_ = l_Lean_Expr_betaRev(v_arg_441_, v___x_577_, v___x_412_, v___x_412_);
lean_dec_ref(v___x_577_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_578_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_585_; 
v___x_581_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__30));
v___x_582_ = l_Lean_Expr_replaceFn(v_e_413_, v___x_581_);
v___x_583_ = l_Lean_Expr_app___override(v___x_582_, v_proof_484_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 1, v___x_583_);
lean_ctor_set(v___x_487_, 0, v___y_579_);
v___x_585_ = v___x_487_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___y_579_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v___x_583_);
lean_ctor_set_uint8(v_reuseFailAlloc_587_, sizeof(void*)*2 + 1, v_contextDependent_485_);
v___x_585_ = v_reuseFailAlloc_587_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
uint8_t v_tag_586_; 
lean_ctor_set_uint8(v___x_585_, sizeof(void*)*2, v___x_412_);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
else
{
uint8_t v_tag_588_; 
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_413_);
v_tag_588_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_588_};
return _res;
}
}
else
{
uint8_t v_tag_589_; 
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_e_413_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_589_};
return _res;
}
}
}
else
{
uint8_t v_tag_590_; 
lean_del_object(v___x_487_);
lean_dec_ref(v_proof_484_);
lean_dec_ref(v_e_x27_483_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v_e_413_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_489_, v_tag_590_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_444_);
lean_dec_ref(v_arg_443_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_arg_441_);
lean_dec_ref(v_arg_440_);
lean_dec_ref(v___x_437_);
lean_dec_ref(v_e_413_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_445_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_445_);
lean_dec_ref(v___x_445_);
return _res;
}
}
}
}
}
}
}
v___jp_424_:
{
lean_object* v___x_425_; uint8_t v_tag_426_; 
v___x_425_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_425_, 0, v___x_412_);
lean_ctor_set_uint8(v___x_425_, 1, v___x_412_);
v_tag_426_ = 0;
struct lean_results_1 _res = {v___x_425_, v_tag_426_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___boxed(lean_object* v___x_592_, lean_object* v_e_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
uint8_t v___x_29010__boxed_604_; lean_object* v_res_605_; 
v___x_29010__boxed_604_ = lean_unbox(v___x_592_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0(v___x_29010__boxed_604_, v_e_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
lean_dec(v___y_594_);
return v_res_605_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte(lean_object* v_e_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_){
_start:
{
lean_object* v_numArgs_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
v_numArgs_617_ = l_Lean_Expr_getAppNumArgs(v_e_606_);
v___x_618_ = lean_unsigned_to_nat(5u);
v___x_619_ = lean_nat_dec_lt(v_numArgs_617_, v___x_618_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; lean_object* v___f_621_; lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_620_ = lean_box(v___x_619_);
v___f_621_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___boxed), 12, 1);
lean_closure_set(v___f_621_, 0, v___x_620_);
v___x_622_ = lean_nat_sub(v_numArgs_617_, v___x_618_);
lean_dec(v_numArgs_617_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_606_, v___x_622_, v___f_621_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
lean_dec(v___x_622_);
struct lean_results_1 _res = {v___y_623_, v___y_624_};
return _res;
}
else
{
uint8_t v___x_625_; lean_object* v___x_626_; uint8_t v_tag_627_; 
lean_dec(v_numArgs_617_);
lean_dec_ref(v_e_606_);
v___x_625_ = 0;
v___x_626_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_626_, 0, v___x_619_);
lean_ctor_set_uint8(v___x_626_, 1, v___x_625_);
v_tag_627_ = 0;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___boxed(lean_object* v_e_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte(v_e_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
lean_dec(v_a_637_);
lean_dec_ref(v_a_636_);
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
lean_dec(v_a_633_);
lean_dec_ref(v_a_632_);
lean_dec(v_a_631_);
lean_dec_ref(v_a_630_);
lean_dec(v_a_629_);
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpCond___lam__0(uint8_t v___x_667_, lean_object* v_e_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_682_ = l_Lean_Expr_cleanupAnnotations(v_e_668_);
v___x_683_ = l_Lean_Expr_isApp(v___x_682_);
if (v___x_683_ == 0)
{
lean_dec_ref(v___x_682_);
lean_dec_ref(v_e_668_);
goto v___jp_679_;
}
else
{
lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_684_ = l_Lean_Expr_appFnCleanup___redArg(v___x_682_);
v___x_685_ = l_Lean_Expr_isApp(v___x_684_);
if (v___x_685_ == 0)
{
lean_dec_ref(v___x_684_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v_e_668_);
goto v___jp_679_;
}
else
{
lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_686_ = l_Lean_Expr_appFnCleanup___redArg(v___x_684_);
v___x_687_ = l_Lean_Expr_isApp(v___x_686_);
if (v___x_687_ == 0)
{
lean_dec_ref(v___x_686_);
lean_dec_ref(v___x_684_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v_e_668_);
goto v___jp_679_;
}
else
{
lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_688_ = l_Lean_Expr_appFnCleanup___redArg(v___x_686_);
v___x_689_ = l_Lean_Expr_isApp(v___x_688_);
if (v___x_689_ == 0)
{
lean_dec_ref(v___x_688_);
lean_dec_ref(v___x_686_);
lean_dec_ref(v___x_684_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v_e_668_);
goto v___jp_679_;
}
else
{
lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_690_ = l_Lean_Expr_appFnCleanup___redArg(v___x_688_);
v___x_691_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__1));
v___x_692_ = l_Lean_Expr_isConstOf(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_dec_ref(v___x_690_);
lean_dec_ref(v___x_688_);
lean_dec_ref(v___x_686_);
lean_dec_ref(v___x_684_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v_e_668_);
goto v___jp_679_;
}
else
{
lean_object* v_arg_693_; lean_object* v_arg_694_; lean_object* v_arg_695_; lean_object* v_arg_696_; lean_object* v___x_697_; 
v_arg_693_ = lean_ctor_get(v___x_682_, 1);
lean_inc_ref(v_arg_693_);
lean_dec_ref(v___x_682_);
v_arg_694_ = lean_ctor_get(v___x_684_, 1);
lean_inc_ref(v_arg_694_);
lean_dec_ref(v___x_684_);
v_arg_695_ = lean_ctor_get(v___x_686_, 1);
lean_inc_ref_n(v_arg_695_, 2);
lean_dec_ref(v___x_686_);
v_arg_696_ = lean_ctor_get(v___x_688_, 1);
lean_inc_ref(v_arg_696_);
lean_dec_ref(v___x_688_);
v___x_697_ = lean_sym_simp(v_arg_695_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
if (lean_ptr_tag(v___x_697_) == 0)
{
lean_object* v_a_698_; 
v_a_698_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_698_);
lean_dec_ref_known(v___x_697_, 1);
if (lean_obj_tag(v_a_698_) == 0)
{
uint8_t v_contextDependent_699_; lean_object* v___y_700_; uint8_t v___y_701_; 
lean_dec_ref(v_e_668_);
v_contextDependent_699_ = lean_ctor_get_uint8(v_a_698_, 1);
lean_dec_ref_known(v_a_698_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v___y_672_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
size_t v___x_702_; size_t v___x_703_; uint8_t v___x_704_; 
v___x_702_ = lean_ptr_addr(v_arg_695_);
v___x_703_ = lean_ptr_addr(v___y_700_);
lean_dec(v___y_700_);
v___x_704_ = lean_usize_dec_eq(v___x_702_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v___y_672_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
size_t v___x_707_; size_t v___x_708_; uint8_t v___x_709_; 
v___x_707_ = lean_ptr_addr(v_arg_695_);
lean_dec_ref(v_arg_695_);
v___x_708_ = lean_ptr_addr(v___y_705_);
lean_dec(v___y_705_);
v___x_709_ = lean_usize_dec_eq(v___x_707_, v___x_708_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; uint8_t v_tag_711_; 
lean_dec_ref(v_arg_696_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v___x_690_);
v___x_710_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_692_, v_contextDependent_699_);
v_tag_711_ = 0;
struct lean_results_1 _res = {v___x_710_, v_tag_711_};
return _res;
}
else
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_712_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__4));
v___x_713_ = l_Lean_Expr_constLevels_x21(v___x_690_);
lean_dec_ref(v___x_690_);
v___x_714_ = l_Lean_mkConst(v___x_712_, v___x_713_);
lean_inc_ref(v_arg_693_);
v___x_715_ = l_Lean_mkApp3(v___x_714_, v_arg_696_, v_arg_694_, v_arg_693_);
v___x_716_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_716_, 0, v_arg_693_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*2, v___x_704_);
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*2 + 1, v_contextDependent_699_);
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
}
else
{
uint8_t v_tag_718_; 
lean_dec_ref(v_arg_696_);
lean_dec_ref(v_arg_695_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v___x_690_);
v_tag_718_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_718_};
return _res;
}
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; uint8_t v_tag_724_; 
lean_dec_ref(v_arg_695_);
v___x_719_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__6));
v___x_720_ = l_Lean_Expr_constLevels_x21(v___x_690_);
lean_dec_ref(v___x_690_);
v___x_721_ = l_Lean_mkConst(v___x_719_, v___x_720_);
lean_inc_ref(v_arg_694_);
v___x_722_ = l_Lean_mkApp3(v___x_721_, v_arg_696_, v_arg_694_, v_arg_693_);
v___x_723_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_723_, 0, v_arg_694_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*2, v___x_667_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*2 + 1, v_contextDependent_699_);
v_tag_724_ = 0;
struct lean_results_1 _res = {v___x_723_, v_tag_724_};
return _res;
}
}
else
{
uint8_t v_tag_725_; 
lean_dec_ref(v_arg_696_);
lean_dec_ref(v_arg_695_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v___x_690_);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_725_};
return _res;
}
}
else
{
lean_object* v_e_x27_726_; lean_object* v_proof_727_; uint8_t v_contextDependent_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_770_; 
lean_dec_ref(v_arg_696_);
lean_dec_ref(v_arg_695_);
lean_dec_ref(v___x_690_);
v_e_x27_726_ = lean_ctor_get(v_a_698_, 0);
v_proof_727_ = lean_ctor_get(v_a_698_, 1);
v_contextDependent_728_ = lean_ctor_get_uint8(v_a_698_, sizeof(void*)*2 + 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v_a_698_);
if (v_isSharedCheck_770_ == 0)
{
v___x_730_ = v_a_698_;
v_isShared_731_ = v_isSharedCheck_770_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_proof_727_);
lean_inc(v_e_x27_726_);
lean_dec(v_a_698_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_770_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___y_732_; uint8_t v___y_733_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v___y_672_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
size_t v___x_734_; size_t v___x_735_; uint8_t v___x_736_; 
v___x_734_ = lean_ptr_addr(v_e_x27_726_);
v___x_735_ = lean_ptr_addr(v___y_732_);
lean_dec(v___y_732_);
v___x_736_ = lean_usize_dec_eq(v___x_734_, v___x_735_);
if (v___x_736_ == 0)
{
lean_object* v___y_737_; uint8_t v___y_738_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v___y_672_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
size_t v___x_739_; size_t v___x_740_; uint8_t v___x_741_; 
v___x_739_ = lean_ptr_addr(v_e_x27_726_);
v___x_740_ = lean_ptr_addr(v___y_737_);
lean_dec(v___y_737_);
v___x_741_ = lean_usize_dec_eq(v___x_739_, v___x_740_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v___x_742_ = lean_unsigned_to_nat(3u);
v___x_743_ = l_Lean_Expr_getBoundedAppFn(v___x_742_, v_e_668_);
lean_inc_ref(v_e_x27_726_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte_spec__0_spec__0(v___x_743_, v_e_x27_726_, v_arg_694_, v_arg_693_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_746_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__8));
v___x_747_ = l_Lean_Expr_replaceFn(v_e_668_, v___x_746_);
v___x_748_ = l_Lean_mkAppB(v___x_747_, v_e_x27_726_, v_proof_727_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_748_);
lean_ctor_set(v___x_730_, 0, v___y_744_);
v___x_750_ = v___x_730_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___y_744_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v___x_748_);
lean_ctor_set_uint8(v_reuseFailAlloc_752_, sizeof(void*)*2 + 1, v_contextDependent_728_);
v___x_750_ = v_reuseFailAlloc_752_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
uint8_t v_tag_751_; 
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*2, v___x_692_);
v_tag_751_ = 0;
struct lean_results_1 _res = {v___x_750_, v_tag_751_};
return _res;
}
}
else
{
uint8_t v_tag_753_; 
lean_del_object(v___x_730_);
lean_dec_ref(v_proof_727_);
lean_dec_ref(v_e_x27_726_);
lean_dec_ref(v_e_668_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_753_};
return _res;
}
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_758_; 
lean_dec_ref(v_e_x27_726_);
lean_dec_ref(v_arg_694_);
v___x_754_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__10));
v___x_755_ = l_Lean_Expr_replaceFn(v_e_668_, v___x_754_);
v___x_756_ = l_Lean_Expr_app___override(v___x_755_, v_proof_727_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_756_);
lean_ctor_set(v___x_730_, 0, v_arg_693_);
v___x_758_ = v___x_730_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_arg_693_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v___x_756_);
lean_ctor_set_uint8(v_reuseFailAlloc_760_, sizeof(void*)*2 + 1, v_contextDependent_728_);
v___x_758_ = v_reuseFailAlloc_760_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
uint8_t v_tag_759_; 
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*2, v___x_736_);
v_tag_759_ = 0;
struct lean_results_1 _res = {v___x_758_, v_tag_759_};
return _res;
}
}
}
else
{
uint8_t v_tag_761_; 
lean_del_object(v___x_730_);
lean_dec_ref(v_proof_727_);
lean_dec_ref(v_e_x27_726_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v_e_668_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_761_};
return _res;
}
}
else
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_766_; 
lean_dec_ref(v_e_x27_726_);
lean_dec_ref(v_arg_693_);
v___x_762_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__12));
v___x_763_ = l_Lean_Expr_replaceFn(v_e_668_, v___x_762_);
v___x_764_ = l_Lean_Expr_app___override(v___x_763_, v_proof_727_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_764_);
lean_ctor_set(v___x_730_, 0, v_arg_694_);
v___x_766_ = v___x_730_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_arg_694_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v___x_764_);
lean_ctor_set_uint8(v_reuseFailAlloc_768_, sizeof(void*)*2 + 1, v_contextDependent_728_);
v___x_766_ = v_reuseFailAlloc_768_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
uint8_t v_tag_767_; 
lean_ctor_set_uint8(v___x_766_, sizeof(void*)*2, v___x_667_);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
}
else
{
uint8_t v_tag_769_; 
lean_del_object(v___x_730_);
lean_dec_ref(v_proof_727_);
lean_dec_ref(v_e_x27_726_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v_e_668_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___y_732_, v_tag_769_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_696_);
lean_dec_ref(v_arg_695_);
lean_dec_ref(v_arg_694_);
lean_dec_ref(v_arg_693_);
lean_dec_ref(v___x_690_);
lean_dec_ref(v_e_668_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_697_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_697_);
lean_dec_ref(v___x_697_);
return _res;
}
}
}
}
}
}
v___jp_679_:
{
lean_object* v___x_680_; uint8_t v_tag_681_; 
v___x_680_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_680_, 0, v___x_667_);
lean_ctor_set_uint8(v___x_680_, 1, v___x_667_);
v_tag_681_ = 0;
struct lean_results_1 _res = {v___x_680_, v_tag_681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpCond___lam__0___boxed(lean_object* v___x_771_, lean_object* v_e_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
uint8_t v___x_9921__boxed_783_; lean_object* v_res_784_; 
v___x_9921__boxed_783_ = lean_unbox(v___x_771_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpCond___lam__0(v___x_9921__boxed_783_, v_e_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_);
v_res_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_784_, 0, _res.v0);
}
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpCond(lean_object* v_e_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_){
_start:
{
lean_object* v_numArgs_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
v_numArgs_796_ = l_Lean_Expr_getAppNumArgs(v_e_785_);
v___x_797_ = lean_unsigned_to_nat(4u);
v___x_798_ = lean_nat_dec_lt(v_numArgs_796_, v___x_797_);
if (v___x_798_ == 0)
{
lean_object* v___x_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
v___x_799_ = lean_box(v___x_798_);
v___f_800_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___boxed), 12, 1);
lean_closure_set(v___f_800_, 0, v___x_799_);
v___x_801_ = lean_nat_sub(v_numArgs_796_, v___x_797_);
lean_dec(v_numArgs_796_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_785_, v___x_801_, v___f_800_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
lean_dec(v___x_801_);
struct lean_results_1 _res = {v___y_802_, v___y_803_};
return _res;
}
else
{
uint8_t v___x_804_; lean_object* v___x_805_; uint8_t v_tag_806_; 
lean_dec(v_numArgs_796_);
lean_dec_ref(v_e_785_);
v___x_804_ = 0;
v___x_805_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_805_, 0, v___x_798_);
lean_ctor_set_uint8(v___x_805_, 1, v___x_804_);
v_tag_806_ = 0;
struct lean_results_1 _res = {v___x_805_, v_tag_806_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpCond___boxed(lean_object* v_e_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_){
_start:
{
lean_object* v_res_818_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpCond(v_e_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v_a_816_);
lean_dec_ref(v_a_815_);
lean_dec(v_a_814_);
lean_dec_ref(v_a_813_);
lean_dec(v_a_812_);
lean_dec_ref(v_a_811_);
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
return v_res_818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg(lean_object* v_declName_819_, lean_object* v___y_820_){
_start:
{
lean_object* v___x_822_; lean_object* v_env_823_; lean_object* v___x_824_; uint8_t v_tag_825_; 
v___x_822_ = lean_st_ref_get(v___y_820_);
v_env_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc_ref(v_env_823_);
lean_dec(v___x_822_);
v___x_824_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_823_, v_declName_819_);
lean_dec_ref(v_env_823_);
v_tag_825_ = 0;
struct lean_results_1 _res = {v___x_824_, v_tag_825_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg___boxed(lean_object* v_declName_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg(v_declName_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0(lean_object* v_declName_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg(v_declName_830_, v___y_839_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___boxed(lean_object* v_declName_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0(v_declName_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
return v_res_854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg(lean_object* v_as_855_, size_t v_i_856_, size_t v_stop_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
uint8_t v___x_863_; 
v___x_863_ = lean_usize_dec_eq(v_i_856_, v_stop_857_);
if (v___x_863_ == 0)
{
uint8_t v___x_864_; lean_object* v___x_865_; lean_object* v___y_866_; uint8_t v___y_867_; 
v___x_864_ = 1;
v___x_865_ = lean_array_uget_borrowed(v_as_855_, v_i_856_);
lean_inc(v___x_865_);
{
struct lean_results_1 _res = l_Lean_Meta_isMatchValue(v___x_865_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v___y_866_ = _res.v0;
v___y_867_ = _res.v1;
}
if (v___y_867_ == 0)
{
uint8_t v___x_868_; 
v___x_868_ = lean_unbox(v___y_866_);
lean_dec(v___y_866_);
if (v___x_868_ == 0)
{
size_t v___x_869_; size_t v___x_870_; 
v___x_869_ = ((size_t)1ULL);
v___x_870_ = lean_usize_add(v_i_856_, v___x_869_);
v_i_856_ = v___x_870_;
goto _start;
}
else
{
uint8_t v_tag_873_; lean_object* v___x_874_; 
v_tag_873_ = 0;
v___x_874_ = lean_box(v___x_864_);
struct lean_results_1 _res = {v___x_874_, v_tag_873_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_866_, v___y_867_};
return _res;
}
}
else
{
uint8_t v___x_875_; uint8_t v_tag_876_; lean_object* v___x_877_; 
v___x_875_ = 0;
v_tag_876_ = 0;
v___x_877_ = lean_box(v___x_875_);
struct lean_results_1 _res = {v___x_877_, v_tag_876_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg___boxed(lean_object* v_as_878_, lean_object* v_i_879_, lean_object* v_stop_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
size_t v_i_boxed_886_; size_t v_stop_boxed_887_; lean_object* v_res_888_; 
v_i_boxed_886_ = lean_unbox_usize(v_i_879_);
lean_dec(v_i_879_);
v_stop_boxed_887_ = lean_unbox_usize(v_stop_880_);
lean_dec(v_stop_880_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg(v_as_878_, v_i_boxed_886_, v_stop_boxed_887_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec_ref(v_as_878_);
return v_res_888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch(lean_object* v_declName_894_, lean_object* v_e_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
uint8_t v___y_907_; uint8_t v___y_908_; uint8_t v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; uint8_t v___y_915_; lean_object* v___y_918_; uint8_t v___y_919_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceMatcherApp_x3f(v_e_895_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
if (v___y_919_ == 0)
{
if (lean_obj_tag(v___y_918_) == 1)
{
lean_object* v_val_920_; lean_object* v___y_921_; uint8_t v___y_922_; 
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
v_val_920_ = lean_ctor_get(v___y_918_, 0);
lean_inc_n(v_val_920_, 2);
lean_dec_ref_known(v___y_918_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_val_920_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
uint8_t v___x_923_; lean_object* v___x_924_; uint8_t v_tag_925_; 
v___x_923_ = 0;
v___x_924_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_924_, 0, v_val_920_);
lean_ctor_set(v___x_924_, 1, v___y_921_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*2, v___x_923_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*2 + 1, v___x_923_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v___x_924_, v_tag_925_};
return _res;
}
else
{
uint8_t v_tag_926_; 
lean_dec(v_val_920_);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_926_};
return _res;
}
}
else
{
lean_object* v___y_927_; uint8_t v___y_928_; 
lean_dec(v___y_918_);
lean_inc(v_declName_894_);
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__0___redArg(v_declName_894_, v_a_904_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (lean_obj_tag(v___y_927_) == 1)
{
lean_object* v_val_929_; lean_object* v_numParams_930_; lean_object* v_numDiscrs_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v_val_929_ = lean_ctor_get(v___y_927_, 0);
lean_inc(v_val_929_);
lean_dec_ref_known(v___y_927_, 1);
v_numParams_930_ = lean_ctor_get(v_val_929_, 0);
lean_inc(v_numParams_930_);
v_numDiscrs_931_ = lean_ctor_get(v_val_929_, 1);
lean_inc(v_numDiscrs_931_);
lean_dec(v_val_929_);
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_add(v_numParams_930_, v___x_932_);
lean_dec(v_numParams_930_);
v___x_934_ = lean_nat_add(v___x_933_, v_numDiscrs_931_);
lean_dec(v_numDiscrs_931_);
lean_inc_ref(v_e_895_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgRange(v_e_895_, v___x_933_, v___x_934_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
if (lean_obj_tag(v___y_935_) == 0)
{
uint8_t v_contextDependent_937_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_967_; uint8_t v___x_971_; 
v_contextDependent_937_ = lean_ctor_get_uint8(v___y_935_, 1);
lean_dec_ref_known(v___y_935_, 0);
v___x_971_ = l_Lean_Expr_isApp(v_e_895_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; 
v___x_972_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__1));
v___y_967_ = v___x_972_;
goto v___jp_966_;
}
else
{
lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_973_ = l_Lean_Expr_getAppNumArgs(v_e_895_);
v___x_974_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_973_, v_e_895_);
lean_dec(v___x_973_);
v___y_967_ = v___x_974_;
goto v___jp_966_;
}
v___jp_938_:
{
uint8_t v___x_939_; lean_object* v___x_940_; uint8_t v_tag_941_; 
v___x_939_ = 1;
v___x_940_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_939_, v_contextDependent_937_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
v___jp_942_:
{
uint8_t v___x_945_; 
v___x_945_ = lean_nat_dec_lt(v___x_933_, v___y_944_);
if (v___x_945_ == 0)
{
lean_dec(v___y_944_);
lean_dec_ref(v___y_943_);
lean_dec(v___x_933_);
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
goto v___jp_938_;
}
else
{
size_t v___x_946_; size_t v___x_947_; lean_object* v___y_948_; uint8_t v___y_949_; 
v___x_946_ = lean_usize_of_nat(v___x_933_);
lean_dec(v___x_933_);
v___x_947_ = lean_usize_of_nat(v___y_944_);
lean_dec(v___y_944_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg(v___y_943_, v___x_946_, v___x_947_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
lean_dec_ref(v___y_943_);
if (v___y_949_ == 0)
{
uint8_t v___x_950_; 
v___x_950_ = lean_unbox(v___y_948_);
lean_dec(v___y_948_);
if (v___x_950_ == 0)
{
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
goto v___jp_938_;
}
else
{
lean_object* v___y_951_; uint8_t v___y_952_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getMatchTheorems(v_declName_894_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___y_954_; uint8_t v___y_955_; 
v___x_953_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v___y_951_, v___x_953_, v_e_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
lean_dec(v___y_951_);
if (v___y_955_ == 0)
{
if (lean_obj_tag(v___y_954_) == 0)
{
if (v_contextDependent_937_ == 0)
{
uint8_t v_contextDependent_956_; 
v_contextDependent_956_ = lean_ctor_get_uint8(v___y_954_, 1);
lean_dec_ref_known(v___y_954_, 0);
v___y_907_ = v___x_945_;
v___y_908_ = v_contextDependent_956_;
goto v___jp_906_;
}
else
{
lean_dec_ref_known(v___y_954_, 0);
v___y_907_ = v___x_945_;
v___y_908_ = v___x_945_;
goto v___jp_906_;
}
}
else
{
if (v_contextDependent_937_ == 0)
{
lean_object* v_e_x27_957_; lean_object* v_proof_958_; uint8_t v_done_959_; uint8_t v_contextDependent_960_; 
v_e_x27_957_ = lean_ctor_get(v___y_954_, 0);
lean_inc_ref(v_e_x27_957_);
v_proof_958_ = lean_ctor_get(v___y_954_, 1);
lean_inc_ref(v_proof_958_);
v_done_959_ = lean_ctor_get_uint8(v___y_954_, sizeof(void*)*2);
v_contextDependent_960_ = lean_ctor_get_uint8(v___y_954_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_954_, 2);
v___y_912_ = v_done_959_;
v___y_913_ = v_e_x27_957_;
v___y_914_ = v_proof_958_;
v___y_915_ = v_contextDependent_960_;
goto v___jp_911_;
}
else
{
lean_object* v_e_x27_961_; lean_object* v_proof_962_; uint8_t v_done_963_; 
v_e_x27_961_ = lean_ctor_get(v___y_954_, 0);
lean_inc_ref(v_e_x27_961_);
v_proof_962_ = lean_ctor_get(v___y_954_, 1);
lean_inc_ref(v_proof_962_);
v_done_963_ = lean_ctor_get_uint8(v___y_954_, sizeof(void*)*2);
lean_dec_ref_known(v___y_954_, 2);
v___y_912_ = v_done_963_;
v___y_913_ = v_e_x27_961_;
v___y_914_ = v_proof_962_;
v___y_915_ = v___x_945_;
goto v___jp_911_;
}
}
}
else
{
struct lean_results_1 _res = {v___y_954_, v___y_955_};
return _res;
}
}
else
{
uint8_t v_tag_964_; 
lean_dec_ref(v_e_895_);
v_tag_964_ = 1;
struct lean_results_1 _res = {v___y_951_, v_tag_964_};
return _res;
}
}
}
else
{
uint8_t v_tag_965_; 
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
v_tag_965_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_965_};
return _res;
}
}
}
v___jp_966_:
{
uint8_t v___x_968_; 
v___x_968_ = lean_nat_dec_lt(v___x_933_, v___x_934_);
if (v___x_968_ == 0)
{
lean_dec_ref(v___y_967_);
lean_dec(v___x_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
goto v___jp_938_;
}
else
{
lean_object* v___x_969_; uint8_t v___x_970_; 
v___x_969_ = lean_array_get_size(v___y_967_);
v___x_970_ = lean_nat_dec_le(v___x_934_, v___x_969_);
if (v___x_970_ == 0)
{
lean_dec(v___x_934_);
v___y_943_ = v___y_967_;
v___y_944_ = v___x_969_;
goto v___jp_942_;
}
else
{
v___y_943_ = v___y_967_;
v___y_944_ = v___x_934_;
goto v___jp_942_;
}
}
}
}
else
{
lean_dec(v___x_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
struct lean_results_1 _res = {v___y_935_, v___y_936_};
return _res;
}
}
else
{
lean_dec(v___x_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
struct lean_results_1 _res = {v___y_935_, v___y_936_};
return _res;
}
}
else
{
lean_object* v___x_975_; uint8_t v_tag_976_; 
lean_dec(v___y_927_);
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
v___x_975_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__2));
v_tag_976_ = 0;
struct lean_results_1 _res = {v___x_975_, v_tag_976_};
return _res;
}
}
}
else
{
uint8_t v_tag_977_; 
lean_dec_ref(v_e_895_);
lean_dec(v_declName_894_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___y_918_, v_tag_977_};
return _res;
}
v___jp_906_:
{
lean_object* v___x_909_; uint8_t v_tag_910_; 
v___x_909_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___y_907_, v___y_908_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_909_, v_tag_910_};
return _res;
}
v___jp_911_:
{
lean_object* v___x_916_; uint8_t v_tag_917_; 
v___x_916_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_916_, 0, v___y_913_);
lean_ctor_set(v___x_916_, 1, v___y_914_);
lean_ctor_set_uint8(v___x_916_, sizeof(void*)*2, v___y_912_);
lean_ctor_set_uint8(v___x_916_, sizeof(void*)*2 + 1, v___y_915_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___boxed(lean_object* v_declName_978_, lean_object* v_e_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_){
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch(v_declName_978_, v_e_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
return v_res_990_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1(lean_object* v_as_991_, size_t v_i_992_, size_t v_stop_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___redArg(v_as_991_, v_i_992_, v_stop_993_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1___boxed(lean_object* v_as_1006_, lean_object* v_i_1007_, lean_object* v_stop_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
size_t v_i_boxed_1019_; size_t v_stop_boxed_1020_; lean_object* v_res_1021_; 
v_i_boxed_1019_ = lean_unbox_usize(v_i_1007_);
lean_dec(v_i_1007_);
v_stop_boxed_1020_ = lean_unbox_usize(v_stop_1008_);
lean_dec(v_stop_1008_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch_spec__1(v_as_1006_, v_i_boxed_1019_, v_stop_boxed_1020_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v_as_1006_);
return v_res_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpControl(lean_object* v_e_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_){
_start:
{
uint8_t v___x_1033_; 
v___x_1033_ = l_Lean_Expr_isApp(v_e_1022_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
lean_dec_ref(v_e_1022_);
v___x_1034_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1034_, 0, v___x_1033_);
lean_ctor_set_uint8(v___x_1034_, 1, v___x_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
else
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Lean_Expr_getAppFn(v_e_1022_);
if (lean_ptr_tag(v___x_1036_) == 4)
{
lean_object* v_declName_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v_declName_1037_ = lean_ctor_get(v___x_1036_, 0);
lean_inc(v_declName_1037_);
lean_dec_ref_known(v___x_1036_, 2);
v___x_1038_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte___lam__0___closed__1));
v___x_1039_ = lean_name_eq(v_declName_1037_, v___x_1038_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; uint8_t v___x_1041_; 
v___x_1040_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpCond___lam__0___closed__1));
v___x_1041_ = lean_name_eq(v_declName_1037_, v___x_1040_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; uint8_t v___x_1043_; 
v___x_1042_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte___lam__0___closed__1));
v___x_1043_ = lean_name_eq(v_declName_1037_, v___x_1042_);
if (v___x_1043_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch(v_declName_1037_, v_e_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
}
else
{
lean_dec(v_declName_1037_);
return l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpDIte(v_e_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
}
}
else
{
lean_dec(v_declName_1037_);
return l_Lean_Meta_Sym_Simp_simpCond(v_e_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
}
}
else
{
lean_dec(v_declName_1037_);
return l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpIte(v_e_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
}
}
else
{
lean_object* v___x_1052_; uint8_t v_tag_1053_; 
lean_dec_ref(v___x_1036_);
lean_dec_ref(v_e_1022_);
v___x_1052_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_ControlFlow_0__Lean_Meta_Sym_Simp_simpMatch___closed__2));
v_tag_1053_ = 0;
struct lean_results_1 _res = {v___x_1052_, v_tag_1053_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpControl___boxed(lean_object* v_e_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_){
_start:
{
lean_object* v_res_1065_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpControl(v_e_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec_ref(v_a_1058_);
lean_dec(v_a_1057_);
lean_dec_ref(v_a_1056_);
lean_dec(v_a_1055_);
return v_res_1065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceControl(lean_object* v_e_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpControl(v_e_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v_tag_1080_; 
v___x_1079_ = l_Lean_Meta_Sym_Simp_Result_markAsNotDone(v___y_1077_);
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1079_, v_tag_1080_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1077_, v___y_1078_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceControl___boxed(lean_object* v_e_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v_res_1092_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceControl(v_e_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
lean_dec(v_a_1090_);
lean_dec_ref(v_a_1089_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
return v_res_1092_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
}
#ifdef __cplusplus
}
#endif
