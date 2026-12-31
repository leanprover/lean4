// Lean compiler output
// Module: Lean.Meta.Sym.Simp.NNF
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.Util import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.InferType import Init.Grind.Norm import Init.Sym.Lemmas import Lean.Meta.AppBuilder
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
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkNotS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "eq_comm"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__5_value),LEAN_SCALAR_PTR_LITERAL(167, 239, 253, 155, 14, 133, 114, 108)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "not"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(208, 215, 171, 150, 192, 180, 249, 22)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__3_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(16, 96, 65, 173, 152, 155, 4, 222)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "or"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__6_value),LEAN_SCALAR_PTR_LITERAL(90, 191, 239, 225, 113, 224, 109, 182)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "and"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__8_value),LEAN_SCALAR_PTR_LITERAL(160, 26, 8, 228, 104, 32, 82, 85)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__10_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__12_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__13_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "bne"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__15_value),LEAN_SCALAR_PTR_LITERAL(232, 187, 84, 23, 255, 12, 25, 13)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__17_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ite_bool_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__21 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__21_value),LEAN_SCALAR_PTR_LITERAL(64, 92, 94, 245, 113, 100, 89, 29)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "bne_eq_false_iff_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__24 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__24_value),LEAN_SCALAR_PTR_LITERAL(208, 134, 73, 173, 24, 66, 102, 129)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "bne_iff_ne"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__26_value),LEAN_SCALAR_PTR_LITERAL(139, 67, 17, 82, 125, 50, 37, 219)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__27 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__27_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "beq_eq_false_iff_ne"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__28 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__28_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__28_value),LEAN_SCALAR_PTR_LITERAL(24, 118, 55, 30, 87, 247, 204, 106)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__29 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__29_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "beq_to_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__30 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__30_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__30_value),LEAN_SCALAR_PTR_LITERAL(168, 27, 243, 89, 229, 33, 253, 157)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "cond_bool_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__33 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__33_value),LEAN_SCALAR_PTR_LITERAL(203, 103, 47, 139, 29, 155, 172, 144)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "and_eq_false_iff"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__36 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__36_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__36_value),LEAN_SCALAR_PTR_LITERAL(210, 220, 253, 115, 64, 67, 211, 107)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "and_eq_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__39 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__39_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__39_value),LEAN_SCALAR_PTR_LITERAL(121, 172, 205, 59, 218, 74, 84, 159)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "or_eq_false_iff"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__42 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__42_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__42_value),LEAN_SCALAR_PTR_LITERAL(92, 10, 12, 152, 34, 194, 74, 145)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "or_eq_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__45 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__45_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__45_value),LEAN_SCALAR_PTR_LITERAL(157, 75, 40, 29, 194, 149, 38, 132)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "decide_eq_false_iff_not"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__48 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__48_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__48_value),LEAN_SCALAR_PTR_LITERAL(114, 97, 46, 181, 212, 187, 217, 163)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__49 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__49_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "decide_eq_true_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__51 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__51_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__51_value),LEAN_SCALAR_PTR_LITERAL(36, 171, 12, 14, 206, 183, 248, 192)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__52 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__52_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "not_eq_false'"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__54 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__54_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__54_value),LEAN_SCALAR_PTR_LITERAL(87, 25, 129, 36, 127, 35, 19, 47)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "not_eq_true'"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__56 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__56_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__56_value),LEAN_SCALAR_PTR_LITERAL(89, 68, 99, 80, 180, 223, 161, 115)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "imp_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 83, 152, 39, 213, 103, 165, 10)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__2;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "not_forall"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__4_value),LEAN_SCALAR_PTR_LITERAL(133, 192, 91, 90, 91, 211, 131, 26)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__6_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__7_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__8_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__9_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ite_eq_and"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__10_value),LEAN_SCALAR_PTR_LITERAL(129, 97, 31, 89, 241, 41, 194, 82)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__11 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__12;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "cond_eq_and"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__13 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__14_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__13_value),LEAN_SCALAR_PTR_LITERAL(83, 251, 1, 132, 120, 220, 250, 120)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__14 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__15;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "eq_prop_eq_and"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__16 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__17_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__16_value),LEAN_SCALAR_PTR_LITERAL(196, 211, 222, 129, 241, 70, 136, 15)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__17 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__17_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__18;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "iff_eq_and"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__19 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__20_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__19_value),LEAN_SCALAR_PTR_LITERAL(121, 72, 168, 42, 146, 38, 94, 94)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__20 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__20_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__21;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__22 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__22_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__23 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__23_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__24 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__24_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__25 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__25_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__26 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__26_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__26_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__27 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__27_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__28 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__28_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__28_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__29 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__29_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__30 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__30_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__31 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__31_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__32 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__32_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__32_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__33 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__33_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__34;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__35;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__36;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__37;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__38;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "not_eq_false"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__39 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__39_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__40_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__39_value),LEAN_SCALAR_PTR_LITERAL(83, 226, 87, 91, 103, 177, 77, 30)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__40 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__40_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__41;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "not_eq_true"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__42 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__42_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__43_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__42_value),LEAN_SCALAR_PTR_LITERAL(225, 244, 63, 40, 164, 6, 8, 162)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__43 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__43_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__44;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "not_and"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__45 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__45_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__46_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__46_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__46_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__45_value),LEAN_SCALAR_PTR_LITERAL(239, 225, 24, 71, 205, 142, 249, 26)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__46 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__46_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__47;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "not_or"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__48 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__48_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__49_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__49_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__49_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__48_value),LEAN_SCALAR_PTR_LITERAL(235, 74, 178, 162, 31, 3, 143, 38)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__49 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__49_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__50;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__51 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__51_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__51_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__52 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__52_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "not_exists"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__53 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__53_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__54_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__54_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__54_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__54_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__53_value),LEAN_SCALAR_PTR_LITERAL(122, 84, 103, 56, 9, 28, 88, 199)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__54 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__54_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "not_not"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__55 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__55_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__56_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__56_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__55_value),LEAN_SCALAR_PTR_LITERAL(37, 13, 167, 116, 75, 172, 227, 19)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__56 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__56_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__57;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "not_true"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__58 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__58_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__59_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__59_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__59_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__59_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__58_value),LEAN_SCALAR_PTR_LITERAL(189, 233, 184, 33, 201, 88, 141, 182)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__59 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__59_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__60_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__60;
static const lean_string_object l_Lean_Meta_Sym_Simp_nnf___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_false"};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__61 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__61_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__62_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__19_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__62_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__62_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_nnf___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__62_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__61_value),LEAN_SCALAR_PTR_LITERAL(32, 161, 26, 17, 134, 82, 22, 22)}};
static const lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__62 = (const lean_object*)&l_Lean_Meta_Sym_Simp_nnf___closed__62_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_nnf___closed__63_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_nnf___closed__63;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_nnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(lean_object* v_x_1_, uint8_t v_bi_2_, lean_object* v_t_3_, lean_object* v_b_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v___y_13_; lean_object* v___x_17_; uint8_t v_debug_18_; 
v___x_17_ = lean_st_ref_get(v___y_6_);
v_debug_18_ = lean_ctor_get_uint8(v___x_17_, sizeof(void*)*13);
lean_dec(v___x_17_);
if (v_debug_18_ == 0)
{
v___y_13_ = v___y_6_;
goto v___jp_12_;
}
else
{
lean_object* v___y_19_; uint8_t v___y_20_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_3_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_object* v___y_21_; uint8_t v___y_22_; 
lean_dec(v___y_19_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
v___y_21_ = _res.v0;
v___y_22_ = _res.v1;
}
if (v___y_22_ == 0)
{
lean_dec(v___y_21_);
v___y_13_ = v___y_6_;
goto v___jp_12_;
}
else
{
uint8_t v_tag_23_; 
lean_dec_ref(v_b_4_);
lean_dec_ref(v_t_3_);
lean_dec(v_x_1_);
v_tag_23_ = 1;
struct lean_results_1 _res = {v___y_21_, v_tag_23_};
return _res;
}
}
else
{
uint8_t v_tag_24_; 
lean_dec_ref(v_b_4_);
lean_dec_ref(v_t_3_);
lean_dec(v_x_1_);
v_tag_24_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_24_};
return _res;
}
}
v___jp_12_:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Expr_forallE___override(v_x_1_, v_t_3_, v_b_4_, v_bi_2_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_14_, v___y_13_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0___boxed(lean_object* v_x_25_, lean_object* v_bi_26_, lean_object* v_t_27_, lean_object* v_b_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
uint8_t v_bi_boxed_36_; lean_object* v_res_37_; 
v_bi_boxed_36_ = lean_unbox(v_bi_26_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(v_x_25_, v_bi_boxed_36_, v_t_27_, v_b_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_);
v_res_37_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_37_, 0, _res.v0);
}
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
return v_res_37_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(lean_object* v_p_38_, lean_object* v_q_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v___x_47_; uint8_t v___x_48_; 
v___x_47_ = lean_box(0);
v___x_48_ = 0;
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(v___x_47_, v___x_48_, v_p_38_, v_q_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS___boxed(lean_object* v_p_51_, lean_object* v_q_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_p_51_, v_q_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(lean_object* v_e_70_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2));
v___x_72_ = l_Lean_Expr_isConstOf(v_e_70_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4));
v___x_74_ = l_Lean_Expr_isConstOf(v_e_70_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; 
v___x_75_ = lean_box(0);
return v___x_75_;
}
else
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_box(v___x_72_);
v___x_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
return v___x_77_;
}
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_box(v___x_72_);
v___x_79_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___boxed(lean_object* v_e_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_e_80_);
lean_dec_ref(v_e_80_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(lean_object* v_declName_82_, lean_object* v_us_83_, lean_object* v___y_84_){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = l_Lean_Expr_const___override(v_declName_82_, v_us_83_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_86_, v___y_84_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg___boxed(lean_object* v_declName_89_, lean_object* v_us_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v_declName_89_, v_us_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(lean_object* v_declName_94_, lean_object* v_us_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v_declName_94_, v_us_95_, v___y_97_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___boxed(lean_object* v_declName_105_, lean_object* v_us_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(v_declName_105_, v_us_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(lean_object* v_f_115_, lean_object* v_a_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v___y_125_; lean_object* v___x_129_; uint8_t v_debug_130_; 
v___x_129_ = lean_st_ref_get(v___y_118_);
v_debug_130_ = lean_ctor_get_uint8(v___x_129_, sizeof(void*)*13);
lean_dec(v___x_129_);
if (v_debug_130_ == 0)
{
v___y_125_ = v___y_118_;
goto v___jp_124_;
}
else
{
lean_object* v___y_131_; uint8_t v___y_132_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_115_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
if (v___y_132_ == 0)
{
lean_object* v___y_133_; uint8_t v___y_134_; 
lean_dec(v___y_131_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
v___y_133_ = _res.v0;
v___y_134_ = _res.v1;
}
if (v___y_134_ == 0)
{
lean_dec(v___y_133_);
v___y_125_ = v___y_118_;
goto v___jp_124_;
}
else
{
uint8_t v_tag_135_; 
lean_dec_ref(v_a_116_);
lean_dec_ref(v_f_115_);
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_133_, v_tag_135_};
return _res;
}
}
else
{
uint8_t v_tag_136_; 
lean_dec_ref(v_a_116_);
lean_dec_ref(v_f_115_);
v_tag_136_ = 1;
struct lean_results_1 _res = {v___y_131_, v_tag_136_};
return _res;
}
}
v___jp_124_:
{
lean_object* v___x_126_; 
v___x_126_ = l_Lean_Expr_app___override(v_f_115_, v_a_116_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_126_, v___y_125_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2___boxed(lean_object* v_f_137_, lean_object* v_a_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_f_137_, v_a_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(lean_object* v_f_147_, lean_object* v_a_u2081_148_, lean_object* v_a_u2082_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v___y_157_; uint8_t v___y_158_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_f_147_, v_a_u2081_148_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v___y_157_, v_a_u2082_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
}
else
{
lean_dec_ref(v_a_u2082_149_);
struct lean_results_1 _res = {v___y_157_, v___y_158_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1___boxed(lean_object* v_f_161_, lean_object* v_a_u2081_162_, lean_object* v_a_u2082_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(v_f_161_, v_a_u2081_162_, v_a_u2082_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(lean_object* v_f_172_, lean_object* v_a_u2081_173_, lean_object* v_a_u2082_174_, lean_object* v_a_u2083_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
lean_object* v___y_183_; uint8_t v___y_184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(v_f_172_, v_a_u2081_173_, v_a_u2082_174_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v___y_183_, v_a_u2083_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
}
else
{
lean_dec_ref(v_a_u2083_175_);
struct lean_results_1 _res = {v___y_183_, v___y_184_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1___boxed(lean_object* v_f_187_, lean_object* v_a_u2081_188_, lean_object* v_a_u2082_189_, lean_object* v_a_u2083_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(v_f_187_, v_a_u2081_188_, v_a_u2082_189_, v_a_u2083_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
return v_res_198_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = l_Lean_Level_ofNat(v___x_202_);
return v___x_203_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
v___x_205_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2);
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v___x_204_);
return v___x_206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(lean_object* v_a_209_, lean_object* v_b_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v___x_218_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_219_ = lean_box(0);
v___x_220_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v___x_218_, v___x_220_, v_a_212_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v___x_223_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v___x_223_, v___x_219_, v_a_212_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(v___y_221_, v___y_224_, v_a_209_, v_b_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
}
else
{
lean_dec(v___y_221_);
lean_dec_ref(v_b_210_);
lean_dec_ref(v_a_209_);
struct lean_results_1 _res = {v___y_224_, v___y_225_};
return _res;
}
}
else
{
lean_dec_ref(v_b_210_);
lean_dec_ref(v_a_209_);
struct lean_results_1 _res = {v___y_221_, v___y_222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___boxed(lean_object* v_a_228_, lean_object* v_b_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_228_, v_b_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(lean_object* v_a_238_, uint8_t v_b_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
if (v_b_239_ == 0)
{
lean_object* v___y_247_; uint8_t v___y_248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_240_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_238_, v___y_247_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
}
else
{
lean_dec_ref(v_a_238_);
struct lean_results_1 _res = {v___y_247_, v___y_248_};
return _res;
}
}
else
{
lean_object* v___y_251_; uint8_t v___y_252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_240_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_238_, v___y_251_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
}
else
{
lean_dec_ref(v_a_238_);
struct lean_results_1 _res = {v___y_251_, v___y_252_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS___boxed(lean_object* v_a_255_, lean_object* v_b_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_){
_start:
{
uint8_t v_b_boxed_264_; lean_object* v_res_265_; 
v_b_boxed_264_ = lean_unbox(v_b_256_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_a_255_, v_b_boxed_264_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
lean_dec(v_a_258_);
lean_dec_ref(v_a_257_);
return v_res_265_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v_bool_268_; 
v___x_266_ = lean_box(0);
v___x_267_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v_bool_268_ = l_Lean_mkConst(v___x_267_, v___x_266_);
return v_bool_268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = lean_box(0);
v___x_273_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2));
v___x_274_ = l_Lean_mkConst(v___x_273_, v___x_272_);
return v___x_274_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_277_ = l_Lean_mkConst(v___x_276_, v___x_275_);
return v___x_277_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_281_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_282_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__6));
v___x_283_ = l_Lean_mkConst(v___x_282_, v___x_281_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(lean_object* v_a_284_, lean_object* v_b_285_){
_start:
{
lean_object* v_bool_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_bool_286_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0);
v___x_287_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3);
v___x_288_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4);
lean_inc_ref_n(v_b_285_, 2);
lean_inc_ref_n(v_a_284_, 2);
v___x_289_ = l_Lean_mkApp3(v___x_288_, v_bool_286_, v_a_284_, v_b_285_);
v___x_290_ = l_Lean_mkApp3(v___x_288_, v_bool_286_, v_b_285_, v_a_284_);
v___x_291_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7);
v___x_292_ = l_Lean_mkApp3(v___x_291_, v_bool_286_, v_a_284_, v_b_285_);
v___x_293_ = l_Lean_mkApp3(v___x_287_, v___x_289_, v___x_290_, v___x_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(lean_object* v___x_294_, lean_object* v_lhs_295_, lean_object* v_rhs_296_, lean_object* v_h_297_){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_298_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2));
v___x_299_ = l_Lean_mkConst(v___x_298_, v___x_294_);
v___x_300_ = l_Lean_mkApp3(v___x_299_, v_lhs_295_, v_rhs_296_, v_h_297_);
return v___x_300_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23(void){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_341_ = lean_box(0);
v___x_342_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22));
v___x_343_ = l_Lean_mkConst(v___x_342_, v___x_341_);
return v___x_343_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_357_ = lean_box(0);
v___x_358_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31));
v___x_359_ = l_Lean_mkConst(v___x_358_, v___x_357_);
return v___x_359_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_365_ = lean_box(0);
v___x_366_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34));
v___x_367_ = l_Lean_mkConst(v___x_366_, v___x_365_);
return v___x_367_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_372_ = lean_box(0);
v___x_373_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37));
v___x_374_ = l_Lean_mkConst(v___x_373_, v___x_372_);
return v___x_374_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_box(0);
v___x_380_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40));
v___x_381_ = l_Lean_mkConst(v___x_380_, v___x_379_);
return v___x_381_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_386_ = lean_box(0);
v___x_387_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43));
v___x_388_ = l_Lean_mkConst(v___x_387_, v___x_386_);
return v___x_388_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_box(0);
v___x_394_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46));
v___x_395_ = l_Lean_mkConst(v___x_394_, v___x_393_);
return v___x_395_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_399_ = lean_box(0);
v___x_400_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__49));
v___x_401_ = l_Lean_mkConst(v___x_400_, v___x_399_);
return v___x_401_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_box(0);
v___x_406_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__52));
v___x_407_ = l_Lean_mkConst(v___x_406_, v___x_405_);
return v___x_407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(lean_object* v_a_416_, lean_object* v_t_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_t_417_);
if (lean_obj_tag(v___x_428_) == 1)
{
lean_object* v_val_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_710_; 
v_val_429_ = lean_ctor_get(v___x_428_, 0);
v_isSharedCheck_710_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_710_ == 0)
{
v___x_431_ = v___x_428_;
v_isShared_432_ = v_isSharedCheck_710_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_val_429_);
lean_dec(v___x_428_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_710_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v_lhs_437_; lean_object* v___y_438_; uint8_t v___y_439_; 
v___x_433_ = lean_box(0);
v___x_434_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4);
v___x_435_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_436_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0);
lean_inc_ref(v_t_417_);
lean_inc_ref(v_a_416_);
v_lhs_437_ = l_Lean_mkApp3(v___x_434_, v___x_436_, v_a_416_, v_t_417_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_416_, v_a_421_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = l_Lean_Expr_cleanupAnnotations(v___y_438_);
lean_dec(v___y_438_);
v___x_441_ = l_Lean_Expr_isApp(v___x_440_);
if (v___x_441_ == 0)
{
lean_dec_ref(v___x_440_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v_arg_442_; lean_object* v___y_444_; uint8_t v___y_445_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; lean_object* v___y_458_; 
v_arg_442_ = lean_ctor_get(v___x_440_, 1);
lean_inc_ref(v_arg_442_);
v___x_454_ = l_Lean_Expr_appFnCleanup___redArg(v___x_440_);
lean_dec_ref(v___x_440_);
v___x_455_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2));
v___x_456_ = l_Lean_Expr_isConstOf(v___x_454_, v___x_455_);
if (v___x_456_ == 0)
{
uint8_t v___x_461_; 
v___x_461_ = l_Lean_Expr_isApp(v___x_454_);
if (v___x_461_ == 0)
{
lean_dec_ref(v___x_454_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v_arg_462_; lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; 
v_arg_462_ = lean_ctor_get(v___x_454_, 1);
lean_inc_ref(v_arg_462_);
v___x_463_ = l_Lean_Expr_appFnCleanup___redArg(v___x_454_);
lean_dec_ref(v___x_454_);
v___x_464_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5));
v___x_465_ = l_Lean_Expr_isConstOf(v___x_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_466_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7));
v___x_467_ = l_Lean_Expr_isConstOf(v___x_463_, v___x_466_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_468_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9));
v___x_469_ = l_Lean_Expr_isConstOf(v___x_463_, v___x_468_);
if (v___x_469_ == 0)
{
uint8_t v___x_470_; 
v___x_470_ = l_Lean_Expr_isApp(v___x_463_);
if (v___x_470_ == 0)
{
lean_dec_ref(v___x_463_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = l_Lean_Expr_appFnCleanup___redArg(v___x_463_);
v___x_472_ = l_Lean_Expr_isApp(v___x_471_);
if (v___x_472_ == 0)
{
lean_dec_ref(v___x_471_);
lean_dec_ref(v___x_463_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v_arg_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v_arg_473_ = lean_ctor_get(v___x_463_, 1);
lean_inc_ref(v_arg_473_);
lean_dec_ref(v___x_463_);
v___x_474_ = l_Lean_Expr_appFnCleanup___redArg(v___x_471_);
v___x_475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11));
v___x_476_ = l_Lean_Expr_isConstOf(v___x_474_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v_arg_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v_arg_477_ = lean_ctor_get(v___x_471_, 1);
lean_inc_ref(v_arg_477_);
lean_dec_ref(v___x_471_);
v___x_478_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14));
v___x_479_ = l_Lean_Expr_isConstOf(v___x_474_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__16));
v___x_481_ = l_Lean_Expr_isConstOf(v___x_474_, v___x_480_);
if (v___x_481_ == 0)
{
uint8_t v___x_482_; 
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v___x_482_ = l_Lean_Expr_isApp(v___x_474_);
if (v___x_482_ == 0)
{
lean_dec_ref(v_arg_477_);
lean_dec_ref(v___x_474_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_483_ = l_Lean_Expr_appFnCleanup___redArg(v___x_474_);
lean_dec_ref(v___x_474_);
v___x_484_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18));
v___x_485_ = l_Lean_Expr_isConstOf(v___x_483_, v___x_484_);
lean_dec_ref(v___x_483_);
if (v___x_485_ == 0)
{
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
goto v___jp_425_;
}
else
{
lean_object* v___y_486_; uint8_t v___y_487_; 
lean_inc_ref(v_arg_477_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_477_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_object* v___y_488_; uint8_t v___y_489_; 
lean_inc_ref(v_t_417_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_t_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
lean_object* v___y_490_; uint8_t v___y_491_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_486_, v___y_488_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
if (v___y_491_ == 0)
{
lean_object* v___y_492_; uint8_t v___y_493_; 
lean_inc_ref(v_t_417_);
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_442_, v_t_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
lean_object* v___y_494_; uint8_t v___y_495_; 
lean_inc_ref(v_arg_477_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_477_, v___y_492_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_object* v___y_496_; uint8_t v___y_497_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_490_, v___y_494_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v_tag_501_; 
v___x_498_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23);
v___x_499_ = l_Lean_mkApp5(v___x_498_, v_arg_477_, v_arg_473_, v_arg_462_, v_arg_442_, v_t_417_);
v___x_500_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_500_, 0, v___y_496_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*2, v___x_481_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*2 + 1, v___x_481_);
v_tag_501_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
else
{
uint8_t v_tag_502_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_502_};
return _res;
}
}
else
{
uint8_t v_tag_503_; 
lean_dec(v___y_490_);
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_503_};
return _res;
}
}
else
{
uint8_t v_tag_504_; 
lean_dec(v___y_490_);
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_504_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_504_};
return _res;
}
}
else
{
uint8_t v_tag_505_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_505_ = 1;
struct lean_results_1 _res = {v___y_490_, v_tag_505_};
return _res;
}
}
else
{
uint8_t v_tag_506_; 
lean_dec(v___y_486_);
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_506_ = 1;
struct lean_results_1 _res = {v___y_488_, v_tag_506_};
return _res;
}
}
else
{
uint8_t v_tag_507_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_507_ = 1;
struct lean_results_1 _res = {v___y_486_, v_tag_507_};
return _res;
}
}
}
}
else
{
uint8_t v___x_508_; 
lean_dec_ref(v___x_474_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_t_417_);
v___x_508_ = l_Lean_Expr_isConstOf(v_arg_477_, v___x_435_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; uint8_t v_tag_510_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v___x_509_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_509_, 0, v___x_508_);
lean_ctor_set_uint8(v___x_509_, 1, v___x_508_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v___x_509_, v_tag_510_};
return _res;
}
else
{
uint8_t v___x_511_; 
v___x_511_ = lean_unbox(v_val_429_);
if (v___x_511_ == 0)
{
lean_object* v___y_512_; uint8_t v___y_513_; 
lean_inc_ref(v_arg_442_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_arg_442_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__25));
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 0, v_arg_477_);
v___x_516_ = v___x_431_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_arg_477_);
v___x_516_ = v_reuseFailAlloc_535_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v___x_517_ = lean_box(0);
v___x_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_518_, 0, v_arg_462_);
v___x_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_519_, 0, v_arg_442_);
v___x_520_ = lean_unsigned_to_nat(5u);
v___x_521_ = lean_mk_empty_array_with_capacity(v___x_520_);
v___x_522_ = lean_array_push(v___x_521_, v___x_516_);
v___x_523_ = lean_array_push(v___x_522_, v___x_517_);
v___x_524_ = lean_array_push(v___x_523_, v___x_517_);
v___x_525_ = lean_array_push(v___x_524_, v___x_518_);
v___x_526_ = lean_array_push(v___x_525_, v___x_519_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_514_, v___x_526_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; uint8_t v___x_532_; uint8_t v_tag_533_; 
lean_inc(v___y_512_);
v___x_529_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_512_, v___y_527_);
v___x_530_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_530_, 0, v___y_512_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
v___x_531_ = lean_unbox(v_val_429_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*2, v___x_531_);
v___x_532_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*2 + 1, v___x_532_);
v_tag_533_ = 0;
struct lean_results_1 _res = {v___x_530_, v_tag_533_};
return _res;
}
else
{
uint8_t v_tag_534_; 
lean_dec(v___y_512_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_534_};
return _res;
}
}
}
else
{
uint8_t v_tag_536_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v_tag_536_ = 1;
struct lean_results_1 _res = {v___y_512_, v_tag_536_};
return _res;
}
}
else
{
lean_object* v___y_537_; uint8_t v___y_538_; 
lean_dec(v_val_429_);
lean_inc_ref(v_arg_442_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_arg_442_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_object* v___y_539_; uint8_t v___y_540_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_537_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_541_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__27));
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 0, v_arg_477_);
v___x_543_ = v___x_431_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_arg_477_);
v___x_543_ = v_reuseFailAlloc_560_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v___x_544_ = lean_box(0);
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v_arg_462_);
v___x_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_546_, 0, v_arg_442_);
v___x_547_ = lean_unsigned_to_nat(5u);
v___x_548_ = lean_mk_empty_array_with_capacity(v___x_547_);
v___x_549_ = lean_array_push(v___x_548_, v___x_543_);
v___x_550_ = lean_array_push(v___x_549_, v___x_544_);
v___x_551_ = lean_array_push(v___x_550_, v___x_544_);
v___x_552_ = lean_array_push(v___x_551_, v___x_545_);
v___x_553_ = lean_array_push(v___x_552_, v___x_546_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_541_, v___x_553_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v_tag_558_; 
lean_inc(v___y_539_);
v___x_556_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_539_, v___y_554_);
v___x_557_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_557_, 0, v___y_539_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*2, v___x_479_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*2 + 1, v___x_479_);
v_tag_558_ = 0;
struct lean_results_1 _res = {v___x_557_, v_tag_558_};
return _res;
}
else
{
uint8_t v_tag_559_; 
lean_dec(v___y_539_);
lean_dec_ref(v_lhs_437_);
v_tag_559_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_559_};
return _res;
}
}
}
else
{
uint8_t v_tag_561_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
v_tag_561_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_561_};
return _res;
}
}
else
{
uint8_t v_tag_562_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_562_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_563_; 
lean_dec_ref(v___x_474_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_t_417_);
v___x_563_ = l_Lean_Expr_isConstOf(v_arg_477_, v___x_435_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; uint8_t v_tag_565_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v___x_564_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_564_, 0, v___x_563_);
lean_ctor_set_uint8(v___x_564_, 1, v___x_563_);
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
else
{
uint8_t v___x_566_; 
v___x_566_ = lean_unbox(v_val_429_);
if (v___x_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; 
lean_inc_ref(v_arg_442_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_arg_442_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___y_569_; uint8_t v___y_570_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_567_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___x_571_; lean_object* v___x_573_; 
v___x_571_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__29));
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 0, v_arg_477_);
v___x_573_ = v___x_431_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_arg_477_);
v___x_573_ = v_reuseFailAlloc_592_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___y_584_; uint8_t v___y_585_; 
v___x_574_ = lean_box(0);
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v_arg_462_);
v___x_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_576_, 0, v_arg_442_);
v___x_577_ = lean_unsigned_to_nat(5u);
v___x_578_ = lean_mk_empty_array_with_capacity(v___x_577_);
v___x_579_ = lean_array_push(v___x_578_, v___x_573_);
v___x_580_ = lean_array_push(v___x_579_, v___x_574_);
v___x_581_ = lean_array_push(v___x_580_, v___x_574_);
v___x_582_ = lean_array_push(v___x_581_, v___x_575_);
v___x_583_ = lean_array_push(v___x_582_, v___x_576_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_571_, v___x_583_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_584_ = _res.v0;
v___y_585_ = _res.v1;
}
if (v___y_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; uint8_t v___x_589_; uint8_t v_tag_590_; 
lean_inc(v___y_569_);
v___x_586_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_569_, v___y_584_);
v___x_587_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_587_, 0, v___y_569_);
lean_ctor_set(v___x_587_, 1, v___x_586_);
v___x_588_ = lean_unbox(v_val_429_);
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*2, v___x_588_);
v___x_589_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*2 + 1, v___x_589_);
v_tag_590_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_590_};
return _res;
}
else
{
uint8_t v_tag_591_; 
lean_dec(v___y_569_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_584_, v_tag_591_};
return _res;
}
}
}
else
{
uint8_t v_tag_593_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_593_};
return _res;
}
}
else
{
uint8_t v_tag_594_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_594_};
return _res;
}
}
else
{
lean_object* v___y_595_; uint8_t v___y_596_; 
lean_dec_ref(v_arg_477_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_inc_ref(v_arg_442_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_arg_442_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v_tag_600_; 
v___x_597_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32);
v___x_598_ = l_Lean_mkAppB(v___x_597_, v_arg_462_, v_arg_442_);
v___x_599_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_599_, 0, v___y_595_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*2, v___x_476_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*2 + 1, v___x_476_);
v_tag_600_ = 0;
struct lean_results_1 _res = {v___x_599_, v_tag_600_};
return _res;
}
else
{
uint8_t v_tag_601_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_601_ = 1;
struct lean_results_1 _res = {v___y_595_, v_tag_601_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_602_; uint8_t v___y_603_; 
lean_dec_ref(v___x_474_);
lean_dec_ref(v___x_471_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_inc_ref(v_arg_473_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_473_, v___x_469_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v___y_604_; uint8_t v___y_605_; 
lean_inc_ref(v_t_417_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_462_, v_t_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
lean_object* v___y_606_; uint8_t v___y_607_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_602_, v___y_604_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v___y_608_; uint8_t v___y_609_; 
lean_inc_ref(v_arg_473_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_473_, v___x_476_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_608_ = _res.v0;
v___y_609_ = _res.v1;
}
if (v___y_609_ == 0)
{
lean_object* v___y_610_; uint8_t v___y_611_; 
lean_inc_ref(v_t_417_);
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_442_, v_t_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___y_612_; uint8_t v___y_613_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_608_, v___y_610_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
if (v___y_613_ == 0)
{
lean_object* v___y_614_; uint8_t v___y_615_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_606_, v___y_612_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
if (v___y_615_ == 0)
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v_tag_619_; 
v___x_616_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35);
v___x_617_ = l_Lean_mkApp4(v___x_616_, v_arg_473_, v_arg_462_, v_arg_442_, v_t_417_);
v___x_618_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_618_, 0, v___y_614_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*2, v___x_469_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*2 + 1, v___x_469_);
v_tag_619_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_619_};
return _res;
}
else
{
uint8_t v_tag_620_; 
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_620_ = 1;
struct lean_results_1 _res = {v___y_614_, v_tag_620_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_dec(v___y_606_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_612_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_622_; 
lean_dec(v___y_608_);
lean_dec(v___y_606_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_622_};
return _res;
}
}
else
{
uint8_t v_tag_623_; 
lean_dec(v___y_606_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_623_ = 1;
struct lean_results_1 _res = {v___y_608_, v_tag_623_};
return _res;
}
}
else
{
uint8_t v_tag_624_; 
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_624_};
return _res;
}
}
else
{
uint8_t v_tag_625_; 
lean_dec(v___y_602_);
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_625_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_625_};
return _res;
}
}
else
{
uint8_t v_tag_626_; 
lean_dec_ref(v_arg_473_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_t_417_);
v_tag_626_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_626_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_627_; 
lean_dec_ref(v___x_463_);
lean_del_object(v___x_431_);
lean_dec_ref(v_t_417_);
v___x_627_ = lean_unbox(v_val_429_);
if (v___x_627_ == 0)
{
uint8_t v___x_628_; lean_object* v___y_629_; uint8_t v___y_630_; 
v___x_628_ = lean_unbox(v_val_429_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_462_, v___x_628_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
uint8_t v___x_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v___x_631_ = lean_unbox(v_val_429_);
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_442_, v___x_631_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_object* v___y_634_; uint8_t v___y_635_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_629_, v___y_632_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
if (v___y_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; uint8_t v___x_641_; uint8_t v_tag_642_; 
v___x_636_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38);
v___x_637_ = l_Lean_mkAppB(v___x_636_, v_arg_462_, v_arg_442_);
lean_inc(v___y_634_);
v___x_638_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_634_, v___x_637_);
v___x_639_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_639_, 0, v___y_634_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = lean_unbox(v_val_429_);
lean_ctor_set_uint8(v___x_639_, sizeof(void*)*2, v___x_640_);
v___x_641_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
lean_ctor_set_uint8(v___x_639_, sizeof(void*)*2 + 1, v___x_641_);
v_tag_642_ = 0;
struct lean_results_1 _res = {v___x_639_, v_tag_642_};
return _res;
}
else
{
uint8_t v_tag_643_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_643_ = 1;
struct lean_results_1 _res = {v___y_634_, v_tag_643_};
return _res;
}
}
else
{
uint8_t v_tag_644_; 
lean_dec(v___y_629_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_644_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_644_};
return _res;
}
}
else
{
uint8_t v_tag_645_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_645_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_645_};
return _res;
}
}
else
{
lean_object* v___y_646_; uint8_t v___y_647_; 
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_462_, v___x_469_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
lean_object* v___y_648_; uint8_t v___y_649_; 
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_442_, v___x_469_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
if (v___y_649_ == 0)
{
lean_object* v___y_650_; uint8_t v___y_651_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_646_, v___y_648_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
if (v___y_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; uint8_t v_tag_655_; 
v___x_652_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41);
v___x_653_ = l_Lean_mkAppB(v___x_652_, v_arg_462_, v_arg_442_);
v___x_654_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_654_, 0, v___y_650_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
lean_ctor_set_uint8(v___x_654_, sizeof(void*)*2, v___x_467_);
lean_ctor_set_uint8(v___x_654_, sizeof(void*)*2 + 1, v___x_467_);
v_tag_655_ = 0;
struct lean_results_1 _res = {v___x_654_, v_tag_655_};
return _res;
}
else
{
uint8_t v_tag_656_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v___y_650_, v_tag_656_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec(v___y_646_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_648_, v_tag_657_};
return _res;
}
}
else
{
uint8_t v_tag_658_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_658_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_658_};
return _res;
}
}
}
}
else
{
uint8_t v___x_659_; 
lean_dec_ref(v___x_463_);
lean_del_object(v___x_431_);
lean_dec_ref(v_t_417_);
v___x_659_ = lean_unbox(v_val_429_);
if (v___x_659_ == 0)
{
uint8_t v___x_660_; lean_object* v___y_661_; uint8_t v___y_662_; 
v___x_660_ = lean_unbox(v_val_429_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_462_, v___x_660_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_661_ = _res.v0;
v___y_662_ = _res.v1;
}
if (v___y_662_ == 0)
{
uint8_t v___x_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
v___x_663_ = lean_unbox(v_val_429_);
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_442_, v___x_663_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v___y_666_; uint8_t v___y_667_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_661_, v___y_664_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; uint8_t v___x_673_; uint8_t v_tag_674_; 
v___x_668_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44);
v___x_669_ = l_Lean_mkAppB(v___x_668_, v_arg_462_, v_arg_442_);
lean_inc(v___y_666_);
v___x_670_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_666_, v___x_669_);
v___x_671_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_671_, 0, v___y_666_);
lean_ctor_set(v___x_671_, 1, v___x_670_);
v___x_672_ = lean_unbox(v_val_429_);
lean_ctor_set_uint8(v___x_671_, sizeof(void*)*2, v___x_672_);
v___x_673_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
lean_ctor_set_uint8(v___x_671_, sizeof(void*)*2 + 1, v___x_673_);
v_tag_674_ = 0;
struct lean_results_1 _res = {v___x_671_, v_tag_674_};
return _res;
}
else
{
uint8_t v_tag_675_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_675_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_675_};
return _res;
}
}
else
{
uint8_t v_tag_676_; 
lean_dec(v___y_661_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_664_, v_tag_676_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_661_, v_tag_677_};
return _res;
}
}
else
{
lean_object* v___y_678_; uint8_t v___y_679_; 
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_462_, v___x_467_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
if (v___y_679_ == 0)
{
lean_object* v___y_680_; uint8_t v___y_681_; 
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_442_, v___x_467_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v___y_682_; uint8_t v___y_683_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_678_, v___y_680_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v_tag_687_; 
v___x_684_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47);
v___x_685_ = l_Lean_mkAppB(v___x_684_, v_arg_462_, v_arg_442_);
v___x_686_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_686_, 0, v___y_682_);
lean_ctor_set(v___x_686_, 1, v___x_685_);
lean_ctor_set_uint8(v___x_686_, sizeof(void*)*2, v___x_465_);
lean_ctor_set_uint8(v___x_686_, sizeof(void*)*2 + 1, v___x_465_);
v_tag_687_ = 0;
struct lean_results_1 _res = {v___x_686_, v_tag_687_};
return _res;
}
else
{
uint8_t v_tag_688_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_682_, v_tag_688_};
return _res;
}
}
else
{
uint8_t v_tag_689_; 
lean_dec(v___y_678_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_689_};
return _res;
}
}
else
{
uint8_t v_tag_690_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_678_, v_tag_690_};
return _res;
}
}
}
}
else
{
uint8_t v___x_691_; 
lean_dec_ref(v___x_463_);
lean_del_object(v___x_431_);
lean_dec_ref(v_t_417_);
v___x_691_ = lean_unbox(v_val_429_);
if (v___x_691_ == 0)
{
lean_object* v___y_692_; uint8_t v___y_693_; 
lean_inc_ref(v_arg_462_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_462_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; uint8_t v___x_698_; uint8_t v___x_699_; uint8_t v_tag_700_; 
v___x_694_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50);
v___x_695_ = l_Lean_mkAppB(v___x_694_, v_arg_462_, v_arg_442_);
lean_inc(v___y_692_);
v___x_696_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_433_, v_lhs_437_, v___y_692_, v___x_695_);
v___x_697_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_697_, 0, v___y_692_);
lean_ctor_set(v___x_697_, 1, v___x_696_);
v___x_698_ = lean_unbox(v_val_429_);
lean_ctor_set_uint8(v___x_697_, sizeof(void*)*2, v___x_698_);
v___x_699_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
lean_ctor_set_uint8(v___x_697_, sizeof(void*)*2 + 1, v___x_699_);
v_tag_700_ = 0;
struct lean_results_1 _res = {v___x_697_, v_tag_700_};
return _res;
}
else
{
uint8_t v_tag_701_; 
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_442_);
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v_tag_701_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_701_};
return _res;
}
}
else
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v_tag_705_; 
lean_dec_ref(v_lhs_437_);
lean_dec(v_val_429_);
v___x_702_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53);
lean_inc_ref(v_arg_462_);
v___x_703_ = l_Lean_mkAppB(v___x_702_, v_arg_462_, v_arg_442_);
v___x_704_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_704_, 0, v_arg_462_);
lean_ctor_set(v___x_704_, 1, v___x_703_);
lean_ctor_set_uint8(v___x_704_, sizeof(void*)*2, v___x_456_);
lean_ctor_set_uint8(v___x_704_, sizeof(void*)*2 + 1, v___x_456_);
v_tag_705_ = 0;
struct lean_results_1 _res = {v___x_704_, v_tag_705_};
return _res;
}
}
}
}
else
{
uint8_t v___x_706_; 
lean_dec_ref(v___x_454_);
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec_ref(v_t_417_);
v___x_706_ = lean_unbox(v_val_429_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; 
v___x_707_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55));
v___y_458_ = v___x_707_;
goto v___jp_457_;
}
else
{
lean_object* v___x_708_; 
v___x_708_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57));
v___y_458_ = v___x_708_;
goto v___jp_457_;
}
}
v___jp_443_:
{
lean_object* v___y_446_; uint8_t v___y_447_; 
lean_inc_ref(v_arg_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_442_, v___y_445_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; lean_object* v___x_451_; uint8_t v_tag_452_; 
lean_inc(v___y_444_);
v___x_448_ = l_Lean_mkConst(v___y_444_, v___x_433_);
v___x_449_ = l_Lean_Expr_app___override(v___x_448_, v_arg_442_);
v___x_450_ = 0;
v___x_451_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_451_, 0, v___y_446_);
lean_ctor_set(v___x_451_, 1, v___x_449_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*2, v___x_450_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*2 + 1, v___x_450_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
else
{
uint8_t v_tag_453_; 
lean_dec_ref(v_arg_442_);
v_tag_453_ = 1;
struct lean_results_1 _res = {v___y_446_, v_tag_453_};
return _res;
}
}
v___jp_457_:
{
uint8_t v___x_459_; 
v___x_459_ = lean_unbox(v_val_429_);
lean_dec(v_val_429_);
if (v___x_459_ == 0)
{
v___y_444_ = v___y_458_;
v___y_445_ = v___x_456_;
goto v___jp_443_;
}
else
{
uint8_t v___x_460_; 
v___x_460_ = 0;
v___y_444_ = v___y_458_;
v___y_445_ = v___x_460_;
goto v___jp_443_;
}
}
}
}
else
{
uint8_t v_tag_709_; 
lean_dec_ref(v_lhs_437_);
lean_del_object(v___x_431_);
lean_dec(v_val_429_);
lean_dec_ref(v_t_417_);
v_tag_709_ = 1;
struct lean_results_1 _res = {v___y_438_, v_tag_709_};
return _res;
}
}
}
else
{
lean_object* v___x_711_; 
lean_dec(v___x_428_);
v___x_711_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_a_416_);
if (!lean_is_scalar(v___x_711_))
{
lean_object* v___y_714_; uint8_t v___y_715_; 
lean_dec_ref_known(v___x_711_, 1);
lean_inc_ref(v_a_416_);
lean_inc_ref(v_t_417_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_t_417_, v_a_416_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
if (v___y_715_ == 0)
{
lean_object* v___x_716_; uint8_t v___x_717_; lean_object* v___x_718_; uint8_t v_tag_719_; 
v___x_716_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(v_a_416_, v_t_417_);
v___x_717_ = 0;
v___x_718_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_718_, 0, v___y_714_);
lean_ctor_set(v___x_718_, 1, v___x_716_);
lean_ctor_set_uint8(v___x_718_, sizeof(void*)*2, v___x_717_);
lean_ctor_set_uint8(v___x_718_, sizeof(void*)*2 + 1, v___x_717_);
v_tag_719_ = 0;
struct lean_results_1 _res = {v___x_718_, v_tag_719_};
return _res;
}
else
{
uint8_t v_tag_720_; 
lean_dec_ref(v_t_417_);
lean_dec_ref(v_a_416_);
v_tag_720_ = 1;
struct lean_results_1 _res = {v___y_714_, v_tag_720_};
return _res;
}
}
else
{
lean_object* v___x_712_; uint8_t v_tag_713_; 
lean_dec_ref(v_t_417_);
lean_dec_ref(v_a_416_);
v___x_712_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v_tag_713_ = 0;
struct lean_results_1 _res = {v___x_712_, v_tag_713_};
return _res;
}
}
v___jp_425_:
{
lean_object* v___x_426_; uint8_t v_tag_427_; 
v___x_426_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___boxed(lean_object* v_a_721_, lean_object* v_t_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(v_a_721_, v_t_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(lean_object* v_x_731_, uint8_t v_bi_732_, lean_object* v_t_733_, lean_object* v_b_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v___y_743_; lean_object* v___x_747_; uint8_t v_debug_748_; 
v___x_747_ = lean_st_ref_get(v___y_736_);
v_debug_748_ = lean_ctor_get_uint8(v___x_747_, sizeof(void*)*13);
lean_dec(v___x_747_);
if (v_debug_748_ == 0)
{
v___y_743_ = v___y_736_;
goto v___jp_742_;
}
else
{
lean_object* v___y_749_; uint8_t v___y_750_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_733_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
if (v___y_750_ == 0)
{
lean_object* v___y_751_; uint8_t v___y_752_; 
lean_dec(v___y_749_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_dec(v___y_751_);
v___y_743_ = v___y_736_;
goto v___jp_742_;
}
else
{
uint8_t v_tag_753_; 
lean_dec_ref(v_b_734_);
lean_dec_ref(v_t_733_);
lean_dec(v_x_731_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_753_};
return _res;
}
}
else
{
uint8_t v_tag_754_; 
lean_dec_ref(v_b_734_);
lean_dec_ref(v_t_733_);
lean_dec(v_x_731_);
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_749_, v_tag_754_};
return _res;
}
}
v___jp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = l_Lean_Expr_lam___override(v_x_731_, v_t_733_, v_b_734_, v_bi_732_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_744_, v___y_743_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg___boxed(lean_object* v_x_755_, lean_object* v_bi_756_, lean_object* v_t_757_, lean_object* v_b_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
uint8_t v_bi_boxed_766_; lean_object* v_res_767_; 
v_bi_boxed_766_ = lean_unbox(v_bi_756_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v_x_755_, v_bi_boxed_766_, v_t_757_, v_b_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
return v_res_767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(lean_object* v_x_768_, uint8_t v_bi_769_, lean_object* v_t_770_, lean_object* v_b_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v_x_768_, v_bi_769_, v_t_770_, v_b_771_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___boxed(lean_object* v_x_784_, lean_object* v_bi_785_, lean_object* v_t_786_, lean_object* v_b_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_){
_start:
{
uint8_t v_bi_boxed_798_; lean_object* v_res_799_; 
v_bi_boxed_798_ = lean_unbox(v_bi_785_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(v_x_784_, v_bi_boxed_798_, v_t_786_, v_b_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(lean_object* v_declName_800_, lean_object* v_us_801_, lean_object* v___y_802_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_Expr_const___override(v_declName_800_, v_us_801_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_804_, v___y_802_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg___boxed(lean_object* v_declName_807_, lean_object* v_us_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
lean_object* v_res_811_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v_declName_807_, v_us_808_, v___y_809_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v___y_809_);
return v_res_811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(lean_object* v_declName_812_, lean_object* v_us_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v_declName_812_, v_us_813_, v___y_818_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___boxed(lean_object* v_declName_826_, lean_object* v_us_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v_res_838_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(v_declName_826_, v_us_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(lean_object* v_idx_839_, lean_object* v___y_840_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lean_Expr_bvar___override(v_idx_839_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_842_, v___y_840_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg___boxed(lean_object* v_idx_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v_idx_845_, v___y_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v___y_846_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(lean_object* v_idx_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v_idx_849_, v___y_854_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___boxed(lean_object* v_idx_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(v_idx_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
v_res_873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_873_, 0, _res.v0);
}
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
return v_res_873_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(lean_object* v_x_874_, uint8_t v_bi_875_, lean_object* v_t_876_, lean_object* v_b_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_){
_start:
{
lean_object* v___y_886_; lean_object* v___x_890_; uint8_t v_debug_891_; 
v___x_890_ = lean_st_ref_get(v___y_879_);
v_debug_891_ = lean_ctor_get_uint8(v___x_890_, sizeof(void*)*13);
lean_dec(v___x_890_);
if (v_debug_891_ == 0)
{
v___y_886_ = v___y_879_;
goto v___jp_885_;
}
else
{
lean_object* v___y_892_; uint8_t v___y_893_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_876_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
if (v___y_893_ == 0)
{
lean_object* v___y_894_; uint8_t v___y_895_; 
lean_dec(v___y_892_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
lean_dec(v___y_894_);
v___y_886_ = v___y_879_;
goto v___jp_885_;
}
else
{
uint8_t v_tag_896_; 
lean_dec_ref(v_b_877_);
lean_dec_ref(v_t_876_);
lean_dec(v_x_874_);
v_tag_896_ = 1;
struct lean_results_1 _res = {v___y_894_, v_tag_896_};
return _res;
}
}
else
{
uint8_t v_tag_897_; 
lean_dec_ref(v_b_877_);
lean_dec_ref(v_t_876_);
lean_dec(v_x_874_);
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_897_};
return _res;
}
}
v___jp_885_:
{
lean_object* v___x_887_; 
v___x_887_ = l_Lean_Expr_forallE___override(v_x_874_, v_t_876_, v_b_877_, v_bi_875_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_887_, v___y_886_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg___boxed(lean_object* v_x_898_, lean_object* v_bi_899_, lean_object* v_t_900_, lean_object* v_b_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
uint8_t v_bi_boxed_909_; lean_object* v_res_910_; 
v_bi_boxed_909_ = lean_unbox(v_bi_899_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v_x_898_, v_bi_boxed_909_, v_t_900_, v_b_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v_res_910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_910_, 0, _res.v0);
}
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
return v_res_910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(lean_object* v_x_911_, uint8_t v_bi_912_, lean_object* v_t_913_, lean_object* v_b_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v_x_911_, v_bi_912_, v_t_913_, v_b_914_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___boxed(lean_object* v_x_927_, lean_object* v_bi_928_, lean_object* v_t_929_, lean_object* v_b_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_){
_start:
{
uint8_t v_bi_boxed_941_; lean_object* v_res_942_; 
v_bi_boxed_941_ = lean_unbox(v_bi_928_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(v_x_927_, v_bi_boxed_941_, v_t_929_, v_b_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(lean_object* v_f_943_, lean_object* v_a_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v___y_953_; lean_object* v___x_957_; uint8_t v_debug_958_; 
v___x_957_ = lean_st_ref_get(v___y_946_);
v_debug_958_ = lean_ctor_get_uint8(v___x_957_, sizeof(void*)*13);
lean_dec(v___x_957_);
if (v_debug_958_ == 0)
{
v___y_953_ = v___y_946_;
goto v___jp_952_;
}
else
{
lean_object* v___y_959_; uint8_t v___y_960_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_943_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
lean_object* v___y_961_; uint8_t v___y_962_; 
lean_dec(v___y_959_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
if (v___y_962_ == 0)
{
lean_dec(v___y_961_);
v___y_953_ = v___y_946_;
goto v___jp_952_;
}
else
{
uint8_t v_tag_963_; 
lean_dec_ref(v_a_944_);
lean_dec_ref(v_f_943_);
v_tag_963_ = 1;
struct lean_results_1 _res = {v___y_961_, v_tag_963_};
return _res;
}
}
else
{
uint8_t v_tag_964_; 
lean_dec_ref(v_a_944_);
lean_dec_ref(v_f_943_);
v_tag_964_ = 1;
struct lean_results_1 _res = {v___y_959_, v_tag_964_};
return _res;
}
}
v___jp_952_:
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_Expr_app___override(v_f_943_, v_a_944_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_954_, v___y_953_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg___boxed(lean_object* v_f_965_, lean_object* v_a_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v_res_974_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_965_, v_a_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(lean_object* v_f_975_, lean_object* v_a_u2081_976_, lean_object* v_a_u2082_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v___y_988_; uint8_t v___y_989_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_975_, v_a_u2081_976_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
if (v___y_989_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v___y_988_, v_a_u2082_977_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
}
else
{
lean_dec_ref(v_a_u2082_977_);
struct lean_results_1 _res = {v___y_988_, v___y_989_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2___boxed(lean_object* v_f_992_, lean_object* v_a_u2081_993_, lean_object* v_a_u2082_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
lean_object* v_res_1005_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(v_f_992_, v_a_u2081_993_, v_a_u2082_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_);
v_res_1005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1005_, 0, _res.v0);
}
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
return v_res_1005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(lean_object* v_f_1006_, lean_object* v_a_u2081_1007_, lean_object* v_a_u2082_1008_, lean_object* v_a_u2083_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v___y_1020_; uint8_t v___y_1021_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(v_f_1006_, v_a_u2081_1007_, v_a_u2082_1008_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
if (v___y_1021_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v___y_1020_, v_a_u2083_1009_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
}
else
{
lean_dec_ref(v_a_u2083_1009_);
struct lean_results_1 _res = {v___y_1020_, v___y_1021_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2___boxed(lean_object* v_f_1024_, lean_object* v_a_u2081_1025_, lean_object* v_a_u2082_1026_, lean_object* v_a_u2083_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(v_f_1024_, v_a_u2081_1025_, v_a_u2082_1026_, v_a_u2083_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
return v_res_1038_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__2(void){
_start:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1044_ = lean_box(0);
v___x_1045_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__1));
v___x_1046_ = l_Lean_mkConst(v___x_1045_, v___x_1044_);
return v___x_1046_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__12(void){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1064_ = lean_box(0);
v___x_1065_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__11));
v___x_1066_ = l_Lean_mkConst(v___x_1065_, v___x_1064_);
return v___x_1066_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__15(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1072_ = lean_box(0);
v___x_1073_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__14));
v___x_1074_ = l_Lean_mkConst(v___x_1073_, v___x_1072_);
return v___x_1074_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__18(void){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1080_ = lean_box(0);
v___x_1081_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__17));
v___x_1082_ = l_Lean_mkConst(v___x_1081_, v___x_1080_);
return v___x_1082_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__21(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = lean_box(0);
v___x_1089_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__20));
v___x_1090_ = l_Lean_mkConst(v___x_1089_, v___x_1088_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__34(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_1110_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2);
v___x_1111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
lean_ctor_set(v___x_1111_, 1, v___x_1109_);
return v___x_1111_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__35(void){
_start:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1112_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__34, &l_Lean_Meta_Sym_Simp_nnf___closed__34_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__34);
v___x_1113_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__33));
v___x_1114_ = l_Lean_mkConst(v___x_1113_, v___x_1112_);
return v___x_1114_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__36(void){
_start:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = lean_unsigned_to_nat(0u);
v___x_1116_ = l_Lean_Level_ofNat(v___x_1115_);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__37(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__36, &l_Lean_Meta_Sym_Simp_nnf___closed__36_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__36);
v___x_1118_ = l_Lean_Expr_sort___override(v___x_1117_);
return v___x_1118_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__38(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1119_ = lean_box(0);
v___x_1120_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__7));
v___x_1121_ = l_Lean_mkConst(v___x_1120_, v___x_1119_);
return v___x_1121_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__41(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1126_ = lean_box(0);
v___x_1127_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__40));
v___x_1128_ = l_Lean_mkConst(v___x_1127_, v___x_1126_);
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__44(void){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = lean_box(0);
v___x_1134_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__43));
v___x_1135_ = l_Lean_mkConst(v___x_1134_, v___x_1133_);
return v___x_1135_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__47(void){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1141_ = lean_box(0);
v___x_1142_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__46));
v___x_1143_ = l_Lean_mkConst(v___x_1142_, v___x_1141_);
return v___x_1143_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__50(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1149_ = lean_box(0);
v___x_1150_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__49));
v___x_1151_ = l_Lean_mkConst(v___x_1150_, v___x_1149_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__57(void){
_start:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1165_ = lean_box(0);
v___x_1166_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__56));
v___x_1167_ = l_Lean_mkConst(v___x_1166_, v___x_1165_);
return v___x_1167_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__60(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1173_ = lean_box(0);
v___x_1174_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__59));
v___x_1175_ = l_Lean_mkConst(v___x_1174_, v___x_1173_);
return v___x_1175_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__63(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_box(0);
v___x_1182_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__62));
v___x_1183_ = l_Lean_mkConst(v___x_1182_, v___x_1181_);
return v___x_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_nnf(lean_object* v_e_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
uint8_t v_a_1196_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___y_1205_; uint8_t v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; uint8_t v_a_1246_; lean_object* v___y_1267_; uint8_t v___y_1268_; 
lean_inc_ref(v_e_1184_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1184_, v_a_1191_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = l_Lean_Expr_cleanupAnnotations(v___y_1267_);
lean_dec(v___y_1267_);
v___x_1270_ = l_Lean_Expr_isApp(v___x_1269_);
if (v___x_1270_ == 0)
{
lean_dec_ref(v___x_1269_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v_arg_1271_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; 
v_arg_1271_ = lean_ctor_get(v___x_1269_, 1);
lean_inc_ref(v_arg_1271_);
v___x_1297_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1269_);
lean_dec_ref(v___x_1269_);
v___x_1298_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__7));
v___x_1299_ = l_Lean_Expr_isConstOf(v___x_1297_, v___x_1298_);
if (v___x_1299_ == 0)
{
uint8_t v___x_1300_; 
v___x_1300_ = l_Lean_Expr_isApp(v___x_1297_);
if (v___x_1300_ == 0)
{
lean_dec_ref(v___x_1297_);
lean_dec_ref(v_arg_1271_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v_arg_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v_arg_1301_ = lean_ctor_get(v___x_1297_, 1);
lean_inc_ref(v_arg_1301_);
v___x_1302_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1297_);
lean_dec_ref(v___x_1297_);
v___x_1303_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__9));
v___x_1304_ = l_Lean_Expr_isConstOf(v___x_1302_, v___x_1303_);
if (v___x_1304_ == 0)
{
uint8_t v___x_1305_; 
v___x_1305_ = l_Lean_Expr_isApp(v___x_1302_);
if (v___x_1305_ == 0)
{
lean_dec_ref(v___x_1302_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v_arg_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; uint8_t v___x_1309_; 
v_arg_1306_ = lean_ctor_get(v___x_1302_, 1);
lean_inc_ref(v_arg_1306_);
v___x_1307_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1302_);
lean_dec_ref(v___x_1302_);
v___x_1308_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_1309_ = l_Lean_Expr_isConstOf(v___x_1307_, v___x_1308_);
if (v___x_1309_ == 0)
{
uint8_t v___x_1310_; 
v___x_1310_ = l_Lean_Expr_isApp(v___x_1307_);
if (v___x_1310_ == 0)
{
lean_dec_ref(v___x_1307_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v_arg_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; uint8_t v___x_1314_; 
v_arg_1311_ = lean_ctor_get(v___x_1307_, 1);
lean_inc_ref(v_arg_1311_);
v___x_1312_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1307_);
lean_dec_ref(v___x_1307_);
v___x_1313_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11));
v___x_1314_ = l_Lean_Expr_isConstOf(v___x_1312_, v___x_1313_);
if (v___x_1314_ == 0)
{
uint8_t v___x_1315_; 
v___x_1315_ = l_Lean_Expr_isApp(v___x_1312_);
if (v___x_1315_ == 0)
{
lean_dec_ref(v___x_1312_);
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v___x_1316_; lean_object* v___x_1317_; uint8_t v___x_1318_; 
v___x_1316_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1312_);
v___x_1317_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18));
v___x_1318_ = l_Lean_Expr_isConstOf(v___x_1316_, v___x_1317_);
lean_dec_ref(v___x_1316_);
if (v___x_1318_ == 0)
{
lean_dec_ref(v___x_1312_);
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1189_;
v___y_1202_ = v_a_1190_;
v___y_1203_ = v_a_1191_;
v___y_1204_ = v_a_1192_;
v___y_1205_ = v_a_1193_;
goto v___jp_1199_;
}
else
{
lean_object* v_arg_1319_; uint8_t v___x_1320_; 
lean_dec_ref(v_e_1184_);
v_arg_1319_ = lean_ctor_get(v___x_1312_, 1);
lean_inc_ref(v_arg_1319_);
lean_dec_ref(v___x_1312_);
v___x_1320_ = l_Lean_Expr_isProp(v_arg_1319_);
lean_dec_ref(v_arg_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; uint8_t v_tag_1322_; 
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___x_1321_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1321_, 0, v___x_1320_);
lean_ctor_set_uint8(v___x_1321_, 1, v___x_1320_);
v_tag_1322_ = 0;
struct lean_results_1 _res = {v___x_1321_, v_tag_1322_};
return _res;
}
else
{
lean_object* v___y_1323_; uint8_t v___y_1324_; 
lean_inc_ref(v_arg_1301_);
lean_inc_ref(v_arg_1311_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1311_, v_arg_1301_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
lean_object* v___y_1325_; uint8_t v___y_1326_; 
lean_inc_ref(v_arg_1311_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1311_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1325_ = _res.v0;
v___y_1326_ = _res.v1;
}
if (v___y_1326_ == 0)
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v___y_1325_, v_arg_1271_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
if (v___y_1328_ == 0)
{
lean_object* v___y_1329_; uint8_t v___y_1330_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1323_, v___y_1327_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
if (v___y_1330_ == 0)
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; uint8_t v_tag_1334_; 
v___x_1331_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__12, &l_Lean_Meta_Sym_Simp_nnf___closed__12_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__12);
v___x_1332_ = l_Lean_mkApp4(v___x_1331_, v_arg_1311_, v_arg_1306_, v_arg_1301_, v_arg_1271_);
v___x_1333_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1333_, 0, v___y_1329_);
lean_ctor_set(v___x_1333_, 1, v___x_1332_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*2, v___x_1314_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*2 + 1, v___x_1314_);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___x_1333_, v_tag_1334_};
return _res;
}
else
{
uint8_t v_tag_1335_; 
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1335_ = 1;
struct lean_results_1 _res = {v___y_1329_, v_tag_1335_};
return _res;
}
}
else
{
uint8_t v_tag_1336_; 
lean_dec(v___y_1323_);
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1336_ = 1;
struct lean_results_1 _res = {v___y_1327_, v_tag_1336_};
return _res;
}
}
else
{
uint8_t v_tag_1337_; 
lean_dec(v___y_1323_);
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1325_, v_tag_1337_};
return _res;
}
}
else
{
uint8_t v_tag_1338_; 
lean_dec_ref(v_arg_1311_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___y_1323_, v_tag_1338_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_1339_; 
lean_dec_ref(v___x_1312_);
lean_dec_ref(v_e_1184_);
v___x_1339_ = l_Lean_Expr_isProp(v_arg_1311_);
lean_dec_ref(v_arg_1311_);
if (v___x_1339_ == 0)
{
lean_object* v___x_1340_; uint8_t v_tag_1341_; 
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___x_1340_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1340_, 0, v___x_1339_);
lean_ctor_set_uint8(v___x_1340_, 1, v___x_1339_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1341_};
return _res;
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
v___x_1342_ = lean_box(0);
v___x_1343_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v___x_1308_, v___x_1343_, v_a_1189_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
lean_object* v___x_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
v___x_1346_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v___x_1346_, v___x_1342_, v_a_1189_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
lean_object* v___y_1349_; uint8_t v___y_1350_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_1188_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
lean_object* v___y_1351_; uint8_t v___y_1352_; 
lean_inc_ref(v_arg_1306_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(v___y_1344_, v___y_1347_, v_arg_1306_, v___y_1349_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
lean_object* v___y_1353_; uint8_t v___y_1354_; 
lean_inc_ref(v_arg_1301_);
lean_inc(v___y_1351_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v___y_1351_, v_arg_1301_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_object* v___y_1355_; uint8_t v___y_1356_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1351_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
lean_object* v___y_1357_; uint8_t v___y_1358_; 
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v___y_1355_, v_arg_1271_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
lean_object* v___y_1359_; uint8_t v___y_1360_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1353_, v___y_1357_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; uint8_t v_tag_1364_; 
v___x_1361_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__15, &l_Lean_Meta_Sym_Simp_nnf___closed__15_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__15);
v___x_1362_ = l_Lean_mkApp3(v___x_1361_, v_arg_1306_, v_arg_1301_, v_arg_1271_);
v___x_1363_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1363_, 0, v___y_1359_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
lean_ctor_set_uint8(v___x_1363_, sizeof(void*)*2, v___x_1309_);
lean_ctor_set_uint8(v___x_1363_, sizeof(void*)*2 + 1, v___x_1309_);
v_tag_1364_ = 0;
struct lean_results_1 _res = {v___x_1363_, v_tag_1364_};
return _res;
}
else
{
uint8_t v_tag_1365_; 
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1359_, v_tag_1365_};
return _res;
}
}
else
{
uint8_t v_tag_1366_; 
lean_dec(v___y_1353_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1366_ = 1;
struct lean_results_1 _res = {v___y_1357_, v_tag_1366_};
return _res;
}
}
else
{
uint8_t v_tag_1367_; 
lean_dec(v___y_1353_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1367_};
return _res;
}
}
else
{
uint8_t v_tag_1368_; 
lean_dec(v___y_1351_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1368_};
return _res;
}
}
else
{
uint8_t v_tag_1369_; 
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1369_ = 1;
struct lean_results_1 _res = {v___y_1351_, v_tag_1369_};
return _res;
}
}
else
{
uint8_t v_tag_1370_; 
lean_dec(v___y_1347_);
lean_dec(v___y_1344_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1370_};
return _res;
}
}
else
{
uint8_t v_tag_1371_; 
lean_dec(v___y_1344_);
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1371_ = 1;
struct lean_results_1 _res = {v___y_1347_, v_tag_1371_};
return _res;
}
}
else
{
uint8_t v_tag_1372_; 
lean_dec_ref(v_arg_1306_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1372_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1372_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1373_; uint8_t v___x_1374_; 
lean_dec_ref(v___x_1307_);
lean_dec_ref(v_e_1184_);
v___x_1373_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_1374_ = l_Lean_Expr_isConstOf(v_arg_1306_, v___x_1373_);
if (v___x_1374_ == 0)
{
uint8_t v___x_1375_; 
v___x_1375_ = l_Lean_Expr_isProp(v_arg_1306_);
lean_dec_ref(v_arg_1306_);
if (v___x_1375_ == 0)
{
lean_object* v___x_1376_; uint8_t v_tag_1377_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v___x_1376_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1376_, 0, v___x_1375_);
lean_ctor_set_uint8(v___x_1376_, 1, v___x_1375_);
v_tag_1377_ = 0;
struct lean_results_1 _res = {v___x_1376_, v_tag_1377_};
return _res;
}
else
{
lean_object* v___y_1378_; uint8_t v___y_1379_; 
lean_inc_ref(v_arg_1271_);
lean_inc_ref(v_arg_1301_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1301_, v_arg_1271_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1378_ = _res.v0;
v___y_1379_ = _res.v1;
}
if (v___y_1379_ == 0)
{
lean_object* v___y_1380_; uint8_t v___y_1381_; 
lean_inc_ref(v_arg_1301_);
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1271_, v_arg_1301_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___y_1382_; uint8_t v___y_1383_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1378_, v___y_1380_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v_tag_1387_; 
v___x_1384_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__18, &l_Lean_Meta_Sym_Simp_nnf___closed__18_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__18);
v___x_1385_ = l_Lean_mkAppB(v___x_1384_, v_arg_1301_, v_arg_1271_);
v___x_1386_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1386_, 0, v___y_1382_);
lean_ctor_set(v___x_1386_, 1, v___x_1385_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2, v___x_1374_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2 + 1, v___x_1374_);
v_tag_1387_ = 0;
struct lean_results_1 _res = {v___x_1386_, v_tag_1387_};
return _res;
}
else
{
uint8_t v_tag_1388_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1388_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1388_};
return _res;
}
}
else
{
uint8_t v_tag_1389_; 
lean_dec(v___y_1378_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1389_ = 1;
struct lean_results_1 _res = {v___y_1380_, v_tag_1389_};
return _res;
}
}
else
{
uint8_t v_tag_1390_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1390_ = 1;
struct lean_results_1 _res = {v___y_1378_, v_tag_1390_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1306_);
return l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(v_arg_1301_, v_arg_1271_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
}
}
}
}
else
{
lean_object* v___y_1393_; uint8_t v___y_1394_; 
lean_dec_ref(v___x_1302_);
lean_dec_ref(v_e_1184_);
lean_inc_ref(v_arg_1271_);
lean_inc_ref(v_arg_1301_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1301_, v_arg_1271_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
lean_object* v___y_1395_; uint8_t v___y_1396_; 
lean_inc_ref(v_arg_1301_);
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1271_, v_arg_1301_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_object* v___y_1397_; uint8_t v___y_1398_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1393_, v___y_1395_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; uint8_t v_tag_1402_; 
v___x_1399_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__21, &l_Lean_Meta_Sym_Simp_nnf___closed__21_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__21);
v___x_1400_ = l_Lean_mkAppB(v___x_1399_, v_arg_1301_, v_arg_1271_);
v___x_1401_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1401_, 0, v___y_1397_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*2, v___x_1299_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*2 + 1, v___x_1299_);
v_tag_1402_ = 0;
struct lean_results_1 _res = {v___x_1401_, v_tag_1402_};
return _res;
}
else
{
uint8_t v_tag_1403_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1403_ = 1;
struct lean_results_1 _res = {v___y_1397_, v_tag_1403_};
return _res;
}
}
else
{
uint8_t v_tag_1404_; 
lean_dec(v___y_1393_);
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v___y_1395_, v_tag_1404_};
return _res;
}
}
else
{
uint8_t v_tag_1405_; 
lean_dec_ref(v_arg_1301_);
lean_dec_ref(v_arg_1271_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v___y_1393_, v_tag_1405_};
return _res;
}
}
}
}
else
{
lean_object* v___y_1406_; uint8_t v___y_1407_; 
lean_dec_ref(v___x_1297_);
lean_dec_ref(v_e_1184_);
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1271_, v_a_1191_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1408_ = l_Lean_Expr_cleanupAnnotations(v___y_1406_);
lean_dec(v___y_1406_);
v___x_1409_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__23));
v___x_1410_ = l_Lean_Expr_isConstOf(v___x_1408_, v___x_1409_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1411_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__25));
v___x_1412_ = l_Lean_Expr_isConstOf(v___x_1408_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; 
v___x_1413_ = l_Lean_Expr_isApp(v___x_1408_);
if (v___x_1413_ == 0)
{
lean_dec_ref(v___x_1408_);
v___y_1273_ = v_a_1185_;
v___y_1274_ = v_a_1186_;
v___y_1275_ = v_a_1187_;
v___y_1276_ = v_a_1188_;
v___y_1277_ = v_a_1189_;
v___y_1278_ = v_a_1190_;
v___y_1279_ = v_a_1191_;
v___y_1280_ = v_a_1192_;
v___y_1281_ = v_a_1193_;
goto v___jp_1272_;
}
else
{
lean_object* v_arg_1414_; lean_object* v___x_1415_; uint8_t v___x_1416_; 
v_arg_1414_ = lean_ctor_get(v___x_1408_, 1);
lean_inc_ref(v_arg_1414_);
v___x_1415_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1408_);
lean_dec_ref(v___x_1408_);
v___x_1416_ = l_Lean_Expr_isConstOf(v___x_1415_, v___x_1298_);
if (v___x_1416_ == 0)
{
uint8_t v___x_1417_; 
v___x_1417_ = l_Lean_Expr_isApp(v___x_1415_);
if (v___x_1417_ == 0)
{
lean_dec_ref(v___x_1415_);
lean_dec_ref(v_arg_1414_);
v___y_1273_ = v_a_1185_;
v___y_1274_ = v_a_1186_;
v___y_1275_ = v_a_1187_;
v___y_1276_ = v_a_1188_;
v___y_1277_ = v_a_1189_;
v___y_1278_ = v_a_1190_;
v___y_1279_ = v_a_1191_;
v___y_1280_ = v_a_1192_;
v___y_1281_ = v_a_1193_;
goto v___jp_1272_;
}
else
{
lean_object* v_arg_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; 
v_arg_1418_ = lean_ctor_get(v___x_1415_, 1);
lean_inc_ref(v_arg_1418_);
v___x_1419_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1415_);
lean_dec_ref(v___x_1415_);
v___x_1420_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__27));
v___x_1421_ = l_Lean_Expr_isConstOf(v___x_1419_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; uint8_t v___x_1423_; 
v___x_1422_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__29));
v___x_1423_ = l_Lean_Expr_isConstOf(v___x_1419_, v___x_1422_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1424_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__31));
v___x_1425_ = l_Lean_Expr_isConstOf(v___x_1419_, v___x_1424_);
if (v___x_1425_ == 0)
{
uint8_t v___x_1426_; 
v___x_1426_ = l_Lean_Expr_isApp(v___x_1419_);
if (v___x_1426_ == 0)
{
lean_dec_ref(v___x_1419_);
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v___y_1273_ = v_a_1185_;
v___y_1274_ = v_a_1186_;
v___y_1275_ = v_a_1187_;
v___y_1276_ = v_a_1188_;
v___y_1277_ = v_a_1189_;
v___y_1278_ = v_a_1190_;
v___y_1279_ = v_a_1191_;
v___y_1280_ = v_a_1192_;
v___y_1281_ = v_a_1193_;
goto v___jp_1272_;
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; uint8_t v___x_1429_; 
v___x_1427_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1419_);
v___x_1428_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_1429_ = l_Lean_Expr_isConstOf(v___x_1427_, v___x_1428_);
lean_dec_ref(v___x_1427_);
if (v___x_1429_ == 0)
{
lean_dec_ref(v___x_1419_);
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v___y_1273_ = v_a_1185_;
v___y_1274_ = v_a_1186_;
v___y_1275_ = v_a_1187_;
v___y_1276_ = v_a_1188_;
v___y_1277_ = v_a_1189_;
v___y_1278_ = v_a_1190_;
v___y_1279_ = v_a_1191_;
v___y_1280_ = v_a_1192_;
v___y_1281_ = v_a_1193_;
goto v___jp_1272_;
}
else
{
lean_object* v_arg_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v_arg_1430_ = lean_ctor_get(v___x_1419_, 1);
lean_inc_ref(v_arg_1430_);
lean_dec_ref(v___x_1419_);
v___x_1431_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_1432_ = l_Lean_Expr_isConstOf(v_arg_1430_, v___x_1431_);
lean_dec_ref(v_arg_1430_);
if (v___x_1432_ == 0)
{
lean_object* v___x_1433_; uint8_t v_tag_1434_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
lean_dec_ref(v_arg_1271_);
v___x_1433_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1433_, 0, v___x_1432_);
lean_ctor_set_uint8(v___x_1433_, 1, v___x_1432_);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v___x_1433_, v_tag_1434_};
return _res;
}
else
{
lean_object* v___x_1435_; 
v___x_1435_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_arg_1414_);
if (!lean_is_scalar(v___x_1435_))
{
lean_object* v_val_1452_; uint8_t v___x_1453_; 
lean_dec_ref(v_arg_1414_);
lean_dec_ref(v_arg_1271_);
v_val_1452_ = lean_ctor_get(v___x_1435_, 0);
lean_inc(v_val_1452_);
lean_dec_ref_known(v___x_1435_, 1);
v___x_1453_ = lean_unbox(v_val_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_1418_, v___x_1429_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; uint8_t v___x_1460_; uint8_t v_tag_1461_; 
v___x_1456_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__41, &l_Lean_Meta_Sym_Simp_nnf___closed__41_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__41);
v___x_1457_ = l_Lean_Expr_app___override(v___x_1456_, v_arg_1418_);
v___x_1458_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1458_, 0, v___y_1454_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = lean_unbox(v_val_1452_);
lean_ctor_set_uint8(v___x_1458_, sizeof(void*)*2, v___x_1459_);
v___x_1460_ = lean_unbox(v_val_1452_);
lean_dec(v_val_1452_);
lean_ctor_set_uint8(v___x_1458_, sizeof(void*)*2 + 1, v___x_1460_);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1461_};
return _res;
}
else
{
uint8_t v_tag_1462_; 
lean_dec(v_val_1452_);
lean_dec_ref(v_arg_1418_);
v_tag_1462_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1462_};
return _res;
}
}
else
{
lean_object* v___y_1463_; uint8_t v___y_1464_; 
lean_dec(v_val_1452_);
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_1418_, v___x_1425_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1463_ = _res.v0;
v___y_1464_ = _res.v1;
}
if (v___y_1464_ == 0)
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v_tag_1468_; 
v___x_1465_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__44, &l_Lean_Meta_Sym_Simp_nnf___closed__44_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__44);
v___x_1466_ = l_Lean_Expr_app___override(v___x_1465_, v_arg_1418_);
v___x_1467_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1467_, 0, v___y_1463_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*2, v___x_1425_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*2 + 1, v___x_1425_);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1468_};
return _res;
}
else
{
uint8_t v_tag_1469_; 
lean_dec_ref(v_arg_1418_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1463_, v_tag_1469_};
return _res;
}
}
}
else
{
lean_object* v___x_1436_; 
v___x_1436_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_arg_1418_);
if (!lean_is_scalar(v___x_1436_))
{
lean_object* v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
lean_dec_ref_known(v___x_1436_, 1);
lean_inc_ref(v_arg_1414_);
lean_inc_ref(v_arg_1418_);
v___x_1439_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(v_arg_1418_, v_arg_1414_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_1414_, v_arg_1418_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
if (v___y_1441_ == 0)
{
lean_object* v___y_1442_; uint8_t v___y_1443_; 
lean_inc(v___y_1440_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1440_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v_tag_1449_; 
v___x_1444_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__35, &l_Lean_Meta_Sym_Simp_nnf___closed__35_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__35);
v___x_1445_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__37, &l_Lean_Meta_Sym_Simp_nnf___closed__37_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__37);
v___x_1446_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__38, &l_Lean_Meta_Sym_Simp_nnf___closed__38_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__38);
v___x_1447_ = l_Lean_mkApp6(v___x_1444_, v___x_1445_, v___x_1445_, v_arg_1271_, v___y_1440_, v___x_1446_, v___x_1439_);
v___x_1448_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1448_, 0, v___y_1442_);
lean_ctor_set(v___x_1448_, 1, v___x_1447_);
lean_ctor_set_uint8(v___x_1448_, sizeof(void*)*2, v___x_1425_);
lean_ctor_set_uint8(v___x_1448_, sizeof(void*)*2 + 1, v___x_1425_);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
else
{
uint8_t v_tag_1450_; 
lean_dec(v___y_1440_);
lean_dec_ref(v___x_1439_);
lean_dec_ref(v_arg_1271_);
v_tag_1450_ = 1;
struct lean_results_1 _res = {v___y_1442_, v_tag_1450_};
return _res;
}
}
else
{
uint8_t v_tag_1451_; 
lean_dec_ref(v___x_1439_);
lean_dec_ref(v_arg_1271_);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1440_, v_tag_1451_};
return _res;
}
}
else
{
lean_object* v___x_1437_; uint8_t v_tag_1438_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
lean_dec_ref(v_arg_1271_);
v___x_1437_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1437_, 0, v___x_1425_);
lean_ctor_set_uint8(v___x_1437_, 1, v___x_1425_);
v_tag_1438_ = 0;
struct lean_results_1 _res = {v___x_1437_, v_tag_1438_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_1470_; uint8_t v___y_1471_; 
lean_dec_ref(v___x_1419_);
lean_dec_ref(v_arg_1271_);
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1418_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
if (v___y_1471_ == 0)
{
lean_object* v___y_1472_; uint8_t v___y_1473_; 
lean_inc_ref(v_arg_1414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1414_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
if (v___y_1473_ == 0)
{
lean_object* v___y_1474_; uint8_t v___y_1475_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_1470_, v___y_1472_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v_tag_1479_; 
v___x_1476_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__47, &l_Lean_Meta_Sym_Simp_nnf___closed__47_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__47);
v___x_1477_ = l_Lean_mkAppB(v___x_1476_, v_arg_1418_, v_arg_1414_);
v___x_1478_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1478_, 0, v___y_1474_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
lean_ctor_set_uint8(v___x_1478_, sizeof(void*)*2, v___x_1423_);
lean_ctor_set_uint8(v___x_1478_, sizeof(void*)*2 + 1, v___x_1423_);
v_tag_1479_ = 0;
struct lean_results_1 _res = {v___x_1478_, v_tag_1479_};
return _res;
}
else
{
uint8_t v_tag_1480_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1480_};
return _res;
}
}
else
{
uint8_t v_tag_1481_; 
lean_dec(v___y_1470_);
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1472_, v_tag_1481_};
return _res;
}
}
else
{
uint8_t v_tag_1482_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1470_, v_tag_1482_};
return _res;
}
}
}
else
{
lean_object* v___y_1483_; uint8_t v___y_1484_; 
lean_dec_ref(v___x_1419_);
lean_dec_ref(v_arg_1271_);
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1418_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
lean_inc_ref(v_arg_1414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_arg_1414_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
lean_object* v___y_1487_; uint8_t v___y_1488_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_1483_, v___y_1485_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1487_ = _res.v0;
v___y_1488_ = _res.v1;
}
if (v___y_1488_ == 0)
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v_tag_1492_; 
v___x_1489_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__50, &l_Lean_Meta_Sym_Simp_nnf___closed__50_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__50);
v___x_1490_ = l_Lean_mkAppB(v___x_1489_, v_arg_1418_, v_arg_1414_);
v___x_1491_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1491_, 0, v___y_1487_);
lean_ctor_set(v___x_1491_, 1, v___x_1490_);
lean_ctor_set_uint8(v___x_1491_, sizeof(void*)*2, v___x_1421_);
lean_ctor_set_uint8(v___x_1491_, sizeof(void*)*2 + 1, v___x_1421_);
v_tag_1492_ = 0;
struct lean_results_1 _res = {v___x_1491_, v_tag_1492_};
return _res;
}
else
{
uint8_t v_tag_1493_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1493_ = 1;
struct lean_results_1 _res = {v___y_1487_, v_tag_1493_};
return _res;
}
}
else
{
uint8_t v_tag_1494_; 
lean_dec(v___y_1483_);
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1494_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1494_};
return _res;
}
}
else
{
uint8_t v_tag_1495_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1495_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1495_};
return _res;
}
}
}
else
{
lean_object* v___x_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
lean_dec_ref(v___x_1419_);
lean_dec_ref(v_arg_1271_);
v___x_1496_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v___x_1496_, v_a_1189_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
if (v___y_1498_ == 0)
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___y_1502_; uint8_t v___y_1503_; 
v___x_1499_ = lean_unsigned_to_nat(1u);
v___x_1500_ = lean_mk_empty_array_with_capacity(v___x_1499_);
v___x_1501_ = lean_array_push(v___x_1500_, v___y_1497_);
lean_inc_ref(v_arg_1414_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaS(v_arg_1414_, v___x_1501_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
lean_object* v___y_1504_; uint8_t v___y_1505_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1502_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v___x_1506_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__52));
v___x_1507_ = 0;
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v___x_1506_, v___x_1507_, v_arg_1418_, v___y_1504_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v___y_1510_; uint8_t v___y_1511_; 
lean_inc_ref(v_arg_1418_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_arg_1418_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v___y_1510_ = _res.v0;
v___y_1511_ = _res.v1;
}
if (v___y_1511_ == 0)
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; uint8_t v_tag_1518_; 
v___x_1512_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__54));
v___x_1513_ = lean_box(0);
v___x_1514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___y_1510_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = l_Lean_mkConst(v___x_1512_, v___x_1514_);
v___x_1516_ = l_Lean_mkAppB(v___x_1515_, v_arg_1418_, v_arg_1414_);
v___x_1517_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1517_, 0, v___y_1508_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
lean_ctor_set_uint8(v___x_1517_, sizeof(void*)*2, v___x_1416_);
lean_ctor_set_uint8(v___x_1517_, sizeof(void*)*2 + 1, v___x_1416_);
v_tag_1518_ = 0;
struct lean_results_1 _res = {v___x_1517_, v_tag_1518_};
return _res;
}
else
{
uint8_t v_tag_1519_; 
lean_dec(v___y_1508_);
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1519_ = 1;
struct lean_results_1 _res = {v___y_1510_, v_tag_1519_};
return _res;
}
}
else
{
uint8_t v_tag_1520_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1520_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1520_};
return _res;
}
}
else
{
uint8_t v_tag_1521_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1521_};
return _res;
}
}
else
{
uint8_t v_tag_1522_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1522_ = 1;
struct lean_results_1 _res = {v___y_1502_, v_tag_1522_};
return _res;
}
}
else
{
uint8_t v_tag_1523_; 
lean_dec_ref(v_arg_1418_);
lean_dec_ref(v_arg_1414_);
v_tag_1523_ = 1;
struct lean_results_1 _res = {v___y_1497_, v_tag_1523_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v_tag_1527_; 
lean_dec_ref(v___x_1415_);
lean_dec_ref(v_arg_1271_);
v___x_1524_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__57, &l_Lean_Meta_Sym_Simp_nnf___closed__57_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__57);
lean_inc_ref(v_arg_1414_);
v___x_1525_ = l_Lean_Expr_app___override(v___x_1524_, v_arg_1414_);
v___x_1526_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1526_, 0, v_arg_1414_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
lean_ctor_set_uint8(v___x_1526_, sizeof(void*)*2, v___x_1412_);
lean_ctor_set_uint8(v___x_1526_, sizeof(void*)*2 + 1, v___x_1412_);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___x_1526_, v_tag_1527_};
return _res;
}
}
}
else
{
lean_object* v___y_1528_; uint8_t v___y_1529_; 
lean_dec_ref(v___x_1408_);
lean_dec_ref(v_arg_1271_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_1188_);
v___y_1528_ = _res.v0;
v___y_1529_ = _res.v1;
}
if (v___y_1529_ == 0)
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v_tag_1532_; 
v___x_1530_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__60, &l_Lean_Meta_Sym_Simp_nnf___closed__60_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__60);
v___x_1531_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1531_, 0, v___y_1528_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
lean_ctor_set_uint8(v___x_1531_, sizeof(void*)*2, v___x_1410_);
lean_ctor_set_uint8(v___x_1531_, sizeof(void*)*2 + 1, v___x_1410_);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
else
{
uint8_t v_tag_1533_; 
v_tag_1533_ = 1;
struct lean_results_1 _res = {v___y_1528_, v_tag_1533_};
return _res;
}
}
}
else
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
lean_dec_ref(v___x_1408_);
lean_dec_ref(v_arg_1271_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_1188_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
lean_object* v___x_1536_; uint8_t v___x_1537_; lean_object* v___x_1538_; uint8_t v_tag_1539_; 
v___x_1536_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__63, &l_Lean_Meta_Sym_Simp_nnf___closed__63_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__63);
v___x_1537_ = 0;
v___x_1538_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1538_, 0, v___y_1534_);
lean_ctor_set(v___x_1538_, 1, v___x_1536_);
lean_ctor_set_uint8(v___x_1538_, sizeof(void*)*2, v___x_1537_);
lean_ctor_set_uint8(v___x_1538_, sizeof(void*)*2 + 1, v___x_1537_);
v_tag_1539_ = 0;
struct lean_results_1 _res = {v___x_1538_, v_tag_1539_};
return _res;
}
else
{
uint8_t v_tag_1540_; 
v_tag_1540_ = 1;
struct lean_results_1 _res = {v___y_1534_, v_tag_1540_};
return _res;
}
}
}
else
{
uint8_t v_tag_1541_; 
lean_dec_ref(v_arg_1271_);
v_tag_1541_ = 1;
struct lean_results_1 _res = {v___y_1406_, v_tag_1541_};
return _res;
}
}
v___jp_1272_:
{
if (lean_ptr_tag(v_arg_1271_) == 7)
{
lean_object* v_binderName_1282_; lean_object* v_binderType_1283_; lean_object* v_body_1284_; uint8_t v_binderInfo_1285_; uint8_t v___x_1286_; 
v_binderName_1282_ = lean_ctor_get(v_arg_1271_, 0);
lean_inc(v_binderName_1282_);
v_binderType_1283_ = lean_ctor_get(v_arg_1271_, 1);
lean_inc_ref(v_binderType_1283_);
v_body_1284_ = lean_ctor_get(v_arg_1271_, 2);
lean_inc_ref(v_body_1284_);
v_binderInfo_1285_ = lean_ctor_get_uint8(v_arg_1271_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_arg_1271_, 3);
v___x_1286_ = l_Lean_Expr_hasLooseBVars(v_body_1284_);
if (v___x_1286_ == 0)
{
lean_object* v___y_1287_; uint8_t v___y_1288_; 
lean_inc_ref(v_binderType_1283_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1283_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
if (v___y_1288_ == 0)
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_unbox(v___y_1287_);
if (v___x_1289_ == 0)
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_unbox(v___y_1287_);
lean_dec(v___y_1287_);
v___y_1233_ = v_binderInfo_1285_;
v___y_1234_ = v___y_1277_;
v___y_1235_ = v_binderName_1282_;
v___y_1236_ = v_body_1284_;
v___y_1237_ = v___y_1281_;
v___y_1238_ = v___y_1280_;
v___y_1239_ = v___y_1275_;
v___y_1240_ = v_binderType_1283_;
v___y_1241_ = v___y_1274_;
v___y_1242_ = v___y_1276_;
v___y_1243_ = v___y_1278_;
v___y_1244_ = v___y_1279_;
v___y_1245_ = v___y_1273_;
v_a_1246_ = v___x_1290_;
goto v___jp_1232_;
}
else
{
lean_object* v___x_1291_; uint8_t v_tag_1292_; 
lean_dec(v___y_1287_);
lean_dec_ref(v_body_1284_);
lean_dec_ref(v_binderType_1283_);
lean_dec(v_binderName_1282_);
v___x_1291_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1291_, 0, v___x_1286_);
lean_ctor_set_uint8(v___x_1291_, 1, v___x_1286_);
v_tag_1292_ = 0;
struct lean_results_1 _res = {v___x_1291_, v_tag_1292_};
return _res;
}
}
else
{
uint8_t v_tag_1293_; 
lean_dec_ref(v_body_1284_);
lean_dec_ref(v_binderType_1283_);
lean_dec(v_binderName_1282_);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1287_, v_tag_1293_};
return _res;
}
}
else
{
uint8_t v___x_1294_; 
v___x_1294_ = 0;
v___y_1233_ = v_binderInfo_1285_;
v___y_1234_ = v___y_1277_;
v___y_1235_ = v_binderName_1282_;
v___y_1236_ = v_body_1284_;
v___y_1237_ = v___y_1281_;
v___y_1238_ = v___y_1280_;
v___y_1239_ = v___y_1275_;
v___y_1240_ = v_binderType_1283_;
v___y_1241_ = v___y_1274_;
v___y_1242_ = v___y_1276_;
v___y_1243_ = v___y_1278_;
v___y_1244_ = v___y_1279_;
v___y_1245_ = v___y_1273_;
v_a_1246_ = v___x_1294_;
goto v___jp_1232_;
}
}
else
{
lean_object* v___x_1295_; uint8_t v_tag_1296_; 
lean_dec_ref(v_arg_1271_);
v___x_1295_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v_tag_1296_ = 0;
struct lean_results_1 _res = {v___x_1295_, v_tag_1296_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1542_; 
lean_dec_ref(v_e_1184_);
v_tag_1542_ = 1;
struct lean_results_1 _res = {v___y_1267_, v_tag_1542_};
return _res;
}
v___jp_1195_:
{
lean_object* v___x_1197_; uint8_t v_tag_1198_; 
v___x_1197_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1197_, 0, v_a_1196_);
lean_ctor_set_uint8(v___x_1197_, 1, v_a_1196_);
v_tag_1198_ = 0;
struct lean_results_1 _res = {v___x_1197_, v_tag_1198_};
return _res;
}
v___jp_1199_:
{
if (lean_ptr_tag(v_e_1184_) == 7)
{
lean_object* v_binderType_1206_; lean_object* v_body_1207_; uint8_t v___x_1208_; 
v_binderType_1206_ = lean_ctor_get(v_e_1184_, 1);
lean_inc_ref(v_binderType_1206_);
v_body_1207_ = lean_ctor_get(v_e_1184_, 2);
lean_inc_ref(v_body_1207_);
lean_dec_ref_known(v_e_1184_, 3);
v___x_1208_ = l_Lean_Expr_hasLooseBVars(v_body_1207_);
if (v___x_1208_ == 0)
{
lean_object* v___y_1209_; uint8_t v___y_1210_; 
lean_inc_ref(v_binderType_1206_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1206_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
uint8_t v___x_1211_; 
v___x_1211_ = lean_unbox(v___y_1209_);
if (v___x_1211_ == 0)
{
uint8_t v___x_1212_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v___x_1212_ = lean_unbox(v___y_1209_);
lean_dec(v___y_1209_);
v_a_1196_ = v___x_1212_;
goto v___jp_1195_;
}
else
{
lean_object* v___y_1213_; uint8_t v___y_1214_; 
lean_dec(v___y_1209_);
lean_inc_ref(v_body_1207_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_1207_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_unbox(v___y_1213_);
if (v___x_1215_ == 0)
{
uint8_t v___x_1216_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v___x_1216_ = lean_unbox(v___y_1213_);
lean_dec(v___y_1213_);
v_a_1196_ = v___x_1216_;
goto v___jp_1195_;
}
else
{
lean_object* v___y_1217_; uint8_t v___y_1218_; 
lean_dec(v___y_1213_);
lean_inc_ref(v_binderType_1206_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v_binderType_1206_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1217_ = _res.v0;
v___y_1218_ = _res.v1;
}
if (v___y_1218_ == 0)
{
lean_object* v___y_1219_; uint8_t v___y_1220_; 
lean_inc_ref(v_body_1207_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_1217_, v_body_1207_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
if (v___y_1220_ == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v_tag_1224_; 
v___x_1221_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__2, &l_Lean_Meta_Sym_Simp_nnf___closed__2_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__2);
v___x_1222_ = l_Lean_mkAppB(v___x_1221_, v_binderType_1206_, v_body_1207_);
v___x_1223_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1223_, 0, v___y_1219_);
lean_ctor_set(v___x_1223_, 1, v___x_1222_);
lean_ctor_set_uint8(v___x_1223_, sizeof(void*)*2, v___x_1208_);
lean_ctor_set_uint8(v___x_1223_, sizeof(void*)*2 + 1, v___x_1208_);
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
else
{
uint8_t v_tag_1225_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v_tag_1225_ = 1;
struct lean_results_1 _res = {v___y_1219_, v_tag_1225_};
return _res;
}
}
else
{
uint8_t v_tag_1226_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___y_1217_, v_tag_1226_};
return _res;
}
}
}
else
{
uint8_t v_tag_1227_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v_tag_1227_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1227_};
return _res;
}
}
}
else
{
uint8_t v_tag_1228_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1228_};
return _res;
}
}
else
{
uint8_t v___x_1229_; 
lean_dec_ref(v_body_1207_);
lean_dec_ref(v_binderType_1206_);
v___x_1229_ = 0;
v_a_1196_ = v___x_1229_;
goto v___jp_1195_;
}
}
else
{
lean_object* v___x_1230_; uint8_t v_tag_1231_; 
lean_dec_ref(v_e_1184_);
v___x_1230_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v_tag_1231_ = 0;
struct lean_results_1 _res = {v___x_1230_, v_tag_1231_};
return _res;
}
}
v___jp_1232_:
{
lean_object* v___x_1247_; lean_object* v___y_1248_; uint8_t v___y_1249_; 
lean_inc_ref(v___y_1236_);
lean_inc_ref(v___y_1240_);
lean_inc(v___y_1235_);
v___x_1247_ = l_Lean_mkLambda(v___y_1235_, v___y_1233_, v___y_1240_, v___y_1236_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkNotS(v___y_1236_, v___y_1242_, v___y_1234_, v___y_1243_, v___y_1244_, v___y_1238_, v___y_1237_);
v___y_1248_ = _res.v0;
v___y_1249_ = _res.v1;
}
if (v___y_1249_ == 0)
{
lean_object* v___y_1250_; uint8_t v___y_1251_; 
lean_inc_ref(v___y_1240_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v___y_1235_, v___y_1233_, v___y_1240_, v___y_1248_, v___y_1242_, v___y_1234_, v___y_1243_, v___y_1244_, v___y_1238_, v___y_1237_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v___y_1252_; uint8_t v___y_1253_; 
lean_inc_ref(v___y_1240_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_1240_, v___y_1234_, v___y_1243_, v___y_1244_, v___y_1238_, v___y_1237_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
lean_object* v___y_1254_; uint8_t v___y_1255_; 
lean_inc_ref(v___y_1240_);
lean_inc(v___y_1252_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_1252_, v___y_1240_, v___y_1250_, v___y_1242_, v___y_1234_, v___y_1243_, v___y_1244_, v___y_1238_, v___y_1237_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v_tag_1262_; 
v___x_1256_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__5));
v___x_1257_ = lean_box(0);
v___x_1258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___y_1252_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v___x_1259_ = l_Lean_mkConst(v___x_1256_, v___x_1258_);
v___x_1260_ = l_Lean_mkAppB(v___x_1259_, v___y_1240_, v___x_1247_);
v___x_1261_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1261_, 0, v___y_1254_);
lean_ctor_set(v___x_1261_, 1, v___x_1260_);
lean_ctor_set_uint8(v___x_1261_, sizeof(void*)*2, v_a_1246_);
lean_ctor_set_uint8(v___x_1261_, sizeof(void*)*2 + 1, v_a_1246_);
v_tag_1262_ = 0;
struct lean_results_1 _res = {v___x_1261_, v_tag_1262_};
return _res;
}
else
{
uint8_t v_tag_1263_; 
lean_dec(v___y_1252_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___y_1240_);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v___y_1254_, v_tag_1263_};
return _res;
}
}
else
{
uint8_t v_tag_1264_; 
lean_dec(v___y_1250_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___y_1240_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1252_, v_tag_1264_};
return _res;
}
}
else
{
uint8_t v_tag_1265_; 
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___y_1240_);
v_tag_1265_ = 1;
struct lean_results_1 _res = {v___y_1250_, v_tag_1265_};
return _res;
}
}
else
{
uint8_t v_tag_1266_; 
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1235_);
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___y_1248_, v_tag_1266_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object* v_e_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_){
_start:
{
lean_object* v_res_1554_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_nnf(v_e_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_);
v_res_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1554_, 0, _res.v0);
}
lean_dec(v_a_1552_);
lean_dec_ref(v_a_1551_);
lean_dec(v_a_1550_);
lean_dec_ref(v_a_1549_);
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
return v_res_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(lean_object* v_f_1555_, lean_object* v_a_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_1555_, v_a_1556_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___boxed(lean_object* v_f_1569_, lean_object* v_a_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v_res_1581_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(v_f_1569_, v_a_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v_res_1581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1581_, 0, _res.v0);
}
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v___y_1571_);
return v_res_1581_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_NNF(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_NNF(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_NNF(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_NNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_NNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_NNF(builtin);
}
#ifdef __cplusplus
}
#endif
