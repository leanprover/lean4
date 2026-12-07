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
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkNotS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(lean_object* v_x_1_, uint8_t v_bi_2_, lean_object* v_t_3_, lean_object* v_b_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v___y_13_; lean_object* v___x_16_; uint8_t v_debug_17_; 
v___x_16_ = lean_st_ref_get(v___y_6_);
v_debug_17_ = lean_ctor_get_uint8(v___x_16_, sizeof(void*)*13);
lean_dec(v___x_16_);
if (v_debug_17_ == 0)
{
v___y_13_ = v___y_6_;
goto v___jp_12_;
}
else
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_3_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
if (lean_obj_tag(v___x_18_) == 0)
{
lean_object* v___x_19_; 
lean_dec_ref_known(v___x_18_, 1);
v___x_19_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
if (lean_obj_tag(v___x_19_) == 0)
{
lean_dec_ref_known(v___x_19_, 1);
v___y_13_ = v___y_6_;
goto v___jp_12_;
}
else
{
lean_object* v_a_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_27_; 
lean_dec_ref(v_b_4_);
lean_dec_ref(v_t_3_);
lean_dec(v_x_1_);
v_a_20_ = lean_ctor_get(v___x_19_, 0);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_19_);
if (v_isSharedCheck_27_ == 0)
{
v___x_22_ = v___x_19_;
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_a_20_);
lean_dec(v___x_19_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_a_20_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
}
}
else
{
lean_object* v_a_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_35_; 
lean_dec_ref(v_b_4_);
lean_dec_ref(v_t_3_);
lean_dec(v_x_1_);
v_a_28_ = lean_ctor_get(v___x_18_, 0);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_18_);
if (v_isSharedCheck_35_ == 0)
{
v___x_30_ = v___x_18_;
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_a_28_);
lean_dec(v___x_18_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v___x_33_; 
if (v_isShared_31_ == 0)
{
v___x_33_ = v___x_30_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_a_28_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
}
}
v___jp_12_:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = l_Lean_Expr_forallE___override(v_x_1_, v_t_3_, v_b_4_, v_bi_2_);
v___x_15_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_14_, v___y_13_);
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0___boxed(lean_object* v_x_36_, lean_object* v_bi_37_, lean_object* v_t_38_, lean_object* v_b_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
uint8_t v_bi_boxed_47_; lean_object* v_res_48_; 
v_bi_boxed_47_ = lean_unbox(v_bi_37_);
v_res_48_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(v_x_36_, v_bi_boxed_47_, v_t_38_, v_b_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(lean_object* v_p_49_, lean_object* v_q_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v___x_58_; uint8_t v___x_59_; lean_object* v___x_60_; 
v___x_58_ = lean_box(0);
v___x_59_ = 0;
v___x_60_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS_spec__0(v___x_58_, v___x_59_, v_p_49_, v_q_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS___boxed(lean_object* v_p_61_, lean_object* v_q_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_p_61_, v_q_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(lean_object* v_e_80_){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__2));
v___x_82_ = l_Lean_Expr_isConstOf(v_e_80_, v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; uint8_t v___x_84_; 
v___x_83_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___closed__4));
v___x_84_ = l_Lean_Expr_isConstOf(v_e_80_, v___x_83_);
if (v___x_84_ == 0)
{
lean_object* v___x_85_; 
v___x_85_ = lean_box(0);
return v___x_85_;
}
else
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = lean_box(v___x_82_);
v___x_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_87_, 0, v___x_86_);
return v___x_87_;
}
}
else
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_box(v___x_82_);
v___x_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f___boxed(lean_object* v_e_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_e_90_);
lean_dec_ref(v_e_90_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(lean_object* v_declName_92_, lean_object* v_us_93_, lean_object* v___y_94_){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = l_Lean_Expr_const___override(v_declName_92_, v_us_93_);
v___x_97_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_96_, v___y_94_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg___boxed(lean_object* v_declName_98_, lean_object* v_us_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v_declName_98_, v_us_99_, v___y_100_);
lean_dec(v___y_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(lean_object* v_declName_103_, lean_object* v_us_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v_declName_103_, v_us_104_, v___y_106_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___boxed(lean_object* v_declName_113_, lean_object* v_us_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0(v_declName_113_, v_us_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(lean_object* v_f_123_, lean_object* v_a_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v___y_133_; lean_object* v___x_136_; uint8_t v_debug_137_; 
v___x_136_ = lean_st_ref_get(v___y_126_);
v_debug_137_ = lean_ctor_get_uint8(v___x_136_, sizeof(void*)*13);
lean_dec(v___x_136_);
if (v_debug_137_ == 0)
{
v___y_133_ = v___y_126_;
goto v___jp_132_;
}
else
{
lean_object* v___x_138_; 
v___x_138_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_123_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
if (lean_obj_tag(v___x_138_) == 0)
{
lean_object* v___x_139_; 
lean_dec_ref_known(v___x_138_, 1);
v___x_139_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
if (lean_obj_tag(v___x_139_) == 0)
{
lean_dec_ref_known(v___x_139_, 1);
v___y_133_ = v___y_126_;
goto v___jp_132_;
}
else
{
lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_147_; 
lean_dec_ref(v_a_124_);
lean_dec_ref(v_f_123_);
v_a_140_ = lean_ctor_get(v___x_139_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_139_);
if (v_isSharedCheck_147_ == 0)
{
v___x_142_ = v___x_139_;
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_139_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_145_; 
if (v_isShared_143_ == 0)
{
v___x_145_ = v___x_142_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_a_140_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
lean_dec_ref(v_a_124_);
lean_dec_ref(v_f_123_);
v_a_148_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_155_ == 0)
{
v___x_150_ = v___x_138_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_138_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_148_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
v___jp_132_:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = l_Lean_Expr_app___override(v_f_123_, v_a_124_);
v___x_135_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_134_, v___y_133_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2___boxed(lean_object* v_f_156_, lean_object* v_a_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_f_156_, v_a_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(lean_object* v_f_166_, lean_object* v_a_u2081_167_, lean_object* v_a_u2082_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_f_166_, v_a_u2081_167_, v___y_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
if (lean_obj_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v___x_178_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_176_, 1);
v___x_178_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_a_177_, v_a_u2082_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
return v___x_178_;
}
else
{
lean_dec_ref(v_a_u2082_168_);
return v___x_176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1___boxed(lean_object* v_f_179_, lean_object* v_a_u2081_180_, lean_object* v_a_u2082_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(v_f_179_, v_a_u2081_180_, v_a_u2082_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_183_);
lean_dec_ref(v___y_182_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(lean_object* v_f_190_, lean_object* v_a_u2081_191_, lean_object* v_a_u2082_192_, lean_object* v_a_u2083_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__1(v_f_190_, v_a_u2081_191_, v_a_u2082_192_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
if (lean_obj_tag(v___x_201_) == 0)
{
lean_object* v_a_202_; lean_object* v___x_203_; 
v_a_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc(v_a_202_);
lean_dec_ref_known(v___x_201_, 1);
v___x_203_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1_spec__2(v_a_202_, v_a_u2083_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
return v___x_203_;
}
else
{
lean_dec_ref(v_a_u2083_193_);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1___boxed(lean_object* v_f_204_, lean_object* v_a_u2081_205_, lean_object* v_a_u2082_206_, lean_object* v_a_u2083_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(v_f_204_, v_a_u2081_205_, v_a_u2082_206_, v_a_u2083_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_215_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = l_Lean_Level_ofNat(v___x_219_);
return v___x_220_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_box(0);
v___x_222_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2);
v___x_223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v___x_221_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(lean_object* v_a_226_, lean_object* v_b_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_235_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_236_ = lean_box(0);
v___x_237_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_238_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v___x_235_, v___x_237_, v_a_229_);
if (lean_obj_tag(v___x_238_) == 0)
{
lean_object* v_a_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_239_);
lean_dec_ref_known(v___x_238_, 1);
v___x_240_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_241_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__0___redArg(v___x_240_, v___x_236_, v_a_229_);
if (lean_obj_tag(v___x_241_) == 0)
{
lean_object* v_a_242_; lean_object* v___x_243_; 
v_a_242_ = lean_ctor_get(v___x_241_, 0);
lean_inc(v_a_242_);
lean_dec_ref_known(v___x_241_, 1);
v___x_243_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00__private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS_spec__1(v_a_239_, v_a_242_, v_a_226_, v_b_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_);
return v___x_243_;
}
else
{
lean_dec(v_a_239_);
lean_dec_ref(v_b_227_);
lean_dec_ref(v_a_226_);
return v___x_241_;
}
}
else
{
lean_dec_ref(v_b_227_);
lean_dec_ref(v_a_226_);
return v___x_238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___boxed(lean_object* v_a_244_, lean_object* v_b_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_244_, v_b_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_);
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(lean_object* v_a_254_, uint8_t v_b_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
if (v_b_255_ == 0)
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_256_);
if (lean_obj_tag(v___x_263_) == 0)
{
lean_object* v_a_264_; lean_object* v___x_265_; 
v_a_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_263_, 1);
v___x_265_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_254_, v_a_264_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
return v___x_265_;
}
else
{
lean_dec_ref(v_a_254_);
return v___x_263_;
}
}
else
{
lean_object* v___x_266_; 
v___x_266_ = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_256_);
if (lean_obj_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; lean_object* v___x_268_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v___x_266_, 1);
v___x_268_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_a_254_, v_a_267_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
return v___x_268_;
}
else
{
lean_dec_ref(v_a_254_);
return v___x_266_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS___boxed(lean_object* v_a_269_, lean_object* v_b_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
uint8_t v_b_boxed_278_; lean_object* v_res_279_; 
v_b_boxed_278_ = lean_unbox(v_b_270_);
v_res_279_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_a_269_, v_b_boxed_278_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
return v_res_279_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v_bool_282_; 
v___x_280_ = lean_box(0);
v___x_281_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v_bool_282_ = l_Lean_mkConst(v___x_281_, v___x_280_);
return v_bool_282_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_286_ = lean_box(0);
v___x_287_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2));
v___x_288_ = l_Lean_mkConst(v___x_287_, v___x_286_);
return v___x_288_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_289_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_290_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_291_ = l_Lean_mkConst(v___x_290_, v___x_289_);
return v___x_291_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7(void){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_295_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_296_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__6));
v___x_297_ = l_Lean_mkConst(v___x_296_, v___x_295_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(lean_object* v_a_298_, lean_object* v_b_299_){
_start:
{
lean_object* v_bool_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v_bool_300_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0);
v___x_301_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__3);
v___x_302_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4);
lean_inc_ref_n(v_b_299_, 2);
lean_inc_ref_n(v_a_298_, 2);
v___x_303_ = l_Lean_mkApp3(v___x_302_, v_bool_300_, v_a_298_, v_b_299_);
v___x_304_ = l_Lean_mkApp3(v___x_302_, v_bool_300_, v_b_299_, v_a_298_);
v___x_305_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__7);
v___x_306_ = l_Lean_mkApp3(v___x_305_, v_bool_300_, v_a_298_, v_b_299_);
v___x_307_ = l_Lean_mkApp3(v___x_301_, v___x_303_, v___x_304_, v___x_306_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(lean_object* v___x_308_, lean_object* v_lhs_309_, lean_object* v_rhs_310_, lean_object* v_h_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_312_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__2));
v___x_313_ = l_Lean_mkConst(v___x_312_, v___x_308_);
v___x_314_ = l_Lean_mkApp3(v___x_313_, v_lhs_309_, v_rhs_310_, v_h_311_);
return v___x_314_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_355_ = lean_box(0);
v___x_356_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__22));
v___x_357_ = l_Lean_mkConst(v___x_356_, v___x_355_);
return v___x_357_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_371_ = lean_box(0);
v___x_372_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__31));
v___x_373_ = l_Lean_mkConst(v___x_372_, v___x_371_);
return v___x_373_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_box(0);
v___x_380_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__34));
v___x_381_ = l_Lean_mkConst(v___x_380_, v___x_379_);
return v___x_381_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_386_ = lean_box(0);
v___x_387_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__37));
v___x_388_ = l_Lean_mkConst(v___x_387_, v___x_386_);
return v___x_388_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_box(0);
v___x_394_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__40));
v___x_395_ = l_Lean_mkConst(v___x_394_, v___x_393_);
return v___x_395_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = lean_box(0);
v___x_401_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__43));
v___x_402_ = l_Lean_mkConst(v___x_401_, v___x_400_);
return v___x_402_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = lean_box(0);
v___x_408_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__46));
v___x_409_ = l_Lean_mkConst(v___x_408_, v___x_407_);
return v___x_409_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_box(0);
v___x_414_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__49));
v___x_415_ = l_Lean_mkConst(v___x_414_, v___x_413_);
return v___x_415_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_box(0);
v___x_420_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__52));
v___x_421_ = l_Lean_mkConst(v___x_420_, v___x_419_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(lean_object* v_a_430_, lean_object* v_t_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_t_431_);
if (lean_obj_tag(v___x_442_) == 1)
{
lean_object* v_val_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_1065_; 
v_val_443_ = lean_ctor_get(v___x_442_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_445_ = v___x_442_;
v_isShared_446_ = v_isSharedCheck_1065_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_val_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_1065_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v_lhs_451_; lean_object* v___x_452_; 
v___x_447_ = lean_box(0);
v___x_448_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__4);
v___x_449_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_450_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm___closed__0);
lean_inc_ref(v_t_431_);
lean_inc_ref(v_a_430_);
v_lhs_451_ = l_Lean_mkApp3(v___x_448_, v___x_450_, v_a_430_, v_t_431_);
v___x_452_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_430_, v_a_435_);
if (lean_obj_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_1056_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_455_ = v___x_452_;
v_isShared_456_ = v_isSharedCheck_1056_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_a_453_);
lean_dec(v___x_452_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_1056_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_457_; uint8_t v___x_458_; 
v___x_457_ = l_Lean_Expr_cleanupAnnotations(v_a_453_);
lean_dec(v_a_453_);
v___x_458_ = l_Lean_Expr_isApp(v___x_457_);
if (v___x_458_ == 0)
{
lean_dec_ref(v___x_457_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v_arg_459_; lean_object* v___y_461_; uint8_t v___y_462_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; lean_object* v___y_488_; 
v_arg_459_ = lean_ctor_get(v___x_457_, 1);
lean_inc_ref(v_arg_459_);
v___x_484_ = l_Lean_Expr_appFnCleanup___redArg(v___x_457_);
lean_dec_ref(v___x_457_);
v___x_485_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__2));
v___x_486_ = l_Lean_Expr_isConstOf(v___x_484_, v___x_485_);
if (v___x_486_ == 0)
{
uint8_t v___x_491_; 
v___x_491_ = l_Lean_Expr_isApp(v___x_484_);
if (v___x_491_ == 0)
{
lean_dec_ref(v___x_484_);
lean_dec_ref(v_arg_459_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v_arg_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v_arg_492_ = lean_ctor_get(v___x_484_, 1);
lean_inc_ref(v_arg_492_);
v___x_493_ = l_Lean_Expr_appFnCleanup___redArg(v___x_484_);
lean_dec_ref(v___x_484_);
v___x_494_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__5));
v___x_495_ = l_Lean_Expr_isConstOf(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_496_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__7));
v___x_497_ = l_Lean_Expr_isConstOf(v___x_493_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__9));
v___x_499_ = l_Lean_Expr_isConstOf(v___x_493_, v___x_498_);
if (v___x_499_ == 0)
{
uint8_t v___x_500_; 
v___x_500_ = l_Lean_Expr_isApp(v___x_493_);
if (v___x_500_ == 0)
{
lean_dec_ref(v___x_493_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = l_Lean_Expr_appFnCleanup___redArg(v___x_493_);
v___x_502_ = l_Lean_Expr_isApp(v___x_501_);
if (v___x_502_ == 0)
{
lean_dec_ref(v___x_501_);
lean_dec_ref(v___x_493_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v_arg_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v_arg_503_ = lean_ctor_get(v___x_493_, 1);
lean_inc_ref(v_arg_503_);
lean_dec_ref(v___x_493_);
v___x_504_ = l_Lean_Expr_appFnCleanup___redArg(v___x_501_);
v___x_505_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11));
v___x_506_ = l_Lean_Expr_isConstOf(v___x_504_, v___x_505_);
if (v___x_506_ == 0)
{
lean_object* v_arg_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v_arg_507_ = lean_ctor_get(v___x_501_, 1);
lean_inc_ref(v_arg_507_);
lean_dec_ref(v___x_501_);
v___x_508_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__14));
v___x_509_ = l_Lean_Expr_isConstOf(v___x_504_, v___x_508_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_510_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__16));
v___x_511_ = l_Lean_Expr_isConstOf(v___x_504_, v___x_510_);
if (v___x_511_ == 0)
{
uint8_t v___x_512_; 
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v___x_512_ = l_Lean_Expr_isApp(v___x_504_);
if (v___x_512_ == 0)
{
lean_dec_ref(v_arg_507_);
lean_dec_ref(v___x_504_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_513_ = l_Lean_Expr_appFnCleanup___redArg(v___x_504_);
lean_dec_ref(v___x_504_);
v___x_514_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18));
v___x_515_ = l_Lean_Expr_isConstOf(v___x_513_, v___x_514_);
lean_dec_ref(v___x_513_);
if (v___x_515_ == 0)
{
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
goto v___jp_439_;
}
else
{
lean_object* v___x_516_; 
lean_inc_ref(v_arg_507_);
v___x_516_ = l_Lean_Meta_Sym_mkNotS(v_arg_507_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_516_) == 0)
{
lean_object* v_a_517_; lean_object* v___x_518_; 
v_a_517_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_a_517_);
lean_dec_ref_known(v___x_516_, 1);
lean_inc_ref(v_t_431_);
lean_inc_ref(v_arg_492_);
v___x_518_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_t_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_518_) == 0)
{
lean_object* v_a_519_; lean_object* v___x_520_; 
v_a_519_ = lean_ctor_get(v___x_518_, 0);
lean_inc(v_a_519_);
lean_dec_ref_known(v___x_518_, 1);
v___x_520_ = l_Lean_Meta_Sym_mkOrS(v_a_517_, v_a_519_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_520_) == 0)
{
lean_object* v_a_521_; lean_object* v___x_522_; 
v_a_521_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_a_521_);
lean_dec_ref_known(v___x_520_, 1);
lean_inc_ref(v_t_431_);
lean_inc_ref(v_arg_459_);
v___x_522_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_459_, v_t_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_522_) == 0)
{
lean_object* v_a_523_; lean_object* v___x_524_; 
v_a_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_a_523_);
lean_dec_ref_known(v___x_522_, 1);
lean_inc_ref(v_arg_507_);
v___x_524_ = l_Lean_Meta_Sym_mkOrS(v_arg_507_, v_a_523_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; lean_object* v___x_526_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_a_525_);
lean_dec_ref_known(v___x_524_, 1);
v___x_526_ = l_Lean_Meta_Sym_mkAndS(v_a_521_, v_a_525_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_526_) == 0)
{
lean_object* v_a_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_537_; 
v_a_527_ = lean_ctor_get(v___x_526_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_537_ == 0)
{
v___x_529_ = v___x_526_;
v_isShared_530_ = v_isSharedCheck_537_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_a_527_);
lean_dec(v___x_526_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_537_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_531_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__23);
v___x_532_ = l_Lean_mkApp5(v___x_531_, v_arg_507_, v_arg_503_, v_arg_492_, v_arg_459_, v_t_431_);
v___x_533_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_533_, 0, v_a_527_);
lean_ctor_set(v___x_533_, 1, v___x_532_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*2, v___x_511_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*2 + 1, v___x_511_);
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 0, v___x_533_);
v___x_535_ = v___x_529_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
else
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_545_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_538_ = lean_ctor_get(v___x_526_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_545_ == 0)
{
v___x_540_ = v___x_526_;
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_526_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_543_; 
if (v_isShared_541_ == 0)
{
v___x_543_ = v___x_540_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_a_538_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
else
{
lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_553_; 
lean_dec(v_a_521_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_546_ = lean_ctor_get(v___x_524_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_553_ == 0)
{
v___x_548_ = v___x_524_;
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_dec(v___x_524_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_a_546_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
else
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_561_; 
lean_dec(v_a_521_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_554_ = lean_ctor_get(v___x_522_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_522_);
if (v_isSharedCheck_561_ == 0)
{
v___x_556_ = v___x_522_;
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v___x_522_);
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
else
{
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_569_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_562_ = lean_ctor_get(v___x_520_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_520_);
if (v_isSharedCheck_569_ == 0)
{
v___x_564_ = v___x_520_;
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v___x_520_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_a_562_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
}
else
{
lean_object* v_a_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_577_; 
lean_dec(v_a_517_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_570_ = lean_ctor_get(v___x_518_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_518_);
if (v_isSharedCheck_577_ == 0)
{
v___x_572_ = v___x_518_;
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_a_570_);
lean_dec(v___x_518_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_575_; 
if (v_isShared_573_ == 0)
{
v___x_575_ = v___x_572_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_a_570_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
else
{
lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_585_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_578_ = lean_ctor_get(v___x_516_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_585_ == 0)
{
v___x_580_ = v___x_516_;
v_isShared_581_ = v_isSharedCheck_585_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_dec(v___x_516_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_585_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_a_578_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
return v___x_583_;
}
}
}
}
}
}
else
{
uint8_t v___x_586_; 
lean_dec_ref(v___x_504_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_t_431_);
v___x_586_ = l_Lean_Expr_isConstOf(v_arg_507_, v___x_449_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_589_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v___x_587_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_587_, 0, v___x_586_);
lean_ctor_set_uint8(v___x_587_, 1, v___x_586_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v___x_587_);
v___x_589_ = v___x_455_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
else
{
uint8_t v___x_591_; 
lean_del_object(v___x_455_);
v___x_591_ = lean_unbox(v_val_443_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; 
lean_inc_ref(v_arg_459_);
lean_inc_ref(v_arg_492_);
v___x_592_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_arg_459_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_592_) == 0)
{
lean_object* v_a_593_; lean_object* v___x_594_; lean_object* v___x_596_; 
v_a_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_593_);
lean_dec_ref_known(v___x_592_, 1);
v___x_594_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__25));
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v_arg_507_);
v___x_596_ = v___x_445_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_arg_507_);
v___x_596_ = v_reuseFailAlloc_628_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_597_ = lean_box(0);
v___x_598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_598_, 0, v_arg_492_);
v___x_599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_599_, 0, v_arg_459_);
v___x_600_ = lean_unsigned_to_nat(5u);
v___x_601_ = lean_mk_empty_array_with_capacity(v___x_600_);
v___x_602_ = lean_array_push(v___x_601_, v___x_596_);
v___x_603_ = lean_array_push(v___x_602_, v___x_597_);
v___x_604_ = lean_array_push(v___x_603_, v___x_597_);
v___x_605_ = lean_array_push(v___x_604_, v___x_598_);
v___x_606_ = lean_array_push(v___x_605_, v___x_599_);
v___x_607_ = l_Lean_Meta_mkAppOptM(v___x_594_, v___x_606_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_607_) == 0)
{
lean_object* v_a_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_619_; 
v_a_608_ = lean_ctor_get(v___x_607_, 0);
v_isSharedCheck_619_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_619_ == 0)
{
v___x_610_ = v___x_607_;
v_isShared_611_ = v_isSharedCheck_619_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_a_608_);
lean_dec(v___x_607_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_619_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_612_; lean_object* v___x_613_; uint8_t v___x_614_; uint8_t v___x_615_; lean_object* v___x_617_; 
lean_inc(v_a_593_);
v___x_612_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_593_, v_a_608_);
v___x_613_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_613_, 0, v_a_593_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
v___x_614_ = lean_unbox(v_val_443_);
lean_ctor_set_uint8(v___x_613_, sizeof(void*)*2, v___x_614_);
v___x_615_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
lean_ctor_set_uint8(v___x_613_, sizeof(void*)*2 + 1, v___x_615_);
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 0, v___x_613_);
v___x_617_ = v___x_610_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v___x_613_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
else
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_627_; 
lean_dec(v_a_593_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_620_ = lean_ctor_get(v___x_607_, 0);
v_isSharedCheck_627_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_627_ == 0)
{
v___x_622_ = v___x_607_;
v_isShared_623_ = v_isSharedCheck_627_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v___x_607_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_627_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_625_; 
if (v_isShared_623_ == 0)
{
v___x_625_ = v___x_622_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_a_620_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
return v___x_625_;
}
}
}
}
}
else
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_636_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v_a_629_ = lean_ctor_get(v___x_592_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_636_ == 0)
{
v___x_631_ = v___x_592_;
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v___x_592_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_634_; 
if (v_isShared_632_ == 0)
{
v___x_634_ = v___x_631_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_a_629_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
}
else
{
lean_object* v___x_637_; 
lean_dec(v_val_443_);
lean_inc_ref(v_arg_459_);
lean_inc_ref(v_arg_492_);
v___x_637_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_arg_459_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v___x_639_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
lean_dec_ref_known(v___x_637_, 1);
v___x_639_ = l_Lean_Meta_Sym_mkNotS(v_a_638_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_639_) == 0)
{
lean_object* v_a_640_; lean_object* v___x_641_; lean_object* v___x_643_; 
v_a_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_639_, 1);
v___x_641_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__27));
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v_arg_507_);
v___x_643_ = v___x_445_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_arg_507_);
v___x_643_ = v_reuseFailAlloc_673_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_644_ = lean_box(0);
v___x_645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_645_, 0, v_arg_492_);
v___x_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_646_, 0, v_arg_459_);
v___x_647_ = lean_unsigned_to_nat(5u);
v___x_648_ = lean_mk_empty_array_with_capacity(v___x_647_);
v___x_649_ = lean_array_push(v___x_648_, v___x_643_);
v___x_650_ = lean_array_push(v___x_649_, v___x_644_);
v___x_651_ = lean_array_push(v___x_650_, v___x_644_);
v___x_652_ = lean_array_push(v___x_651_, v___x_645_);
v___x_653_ = lean_array_push(v___x_652_, v___x_646_);
v___x_654_ = l_Lean_Meta_mkAppOptM(v___x_641_, v___x_653_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_664_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_664_ == 0)
{
v___x_657_ = v___x_654_;
v_isShared_658_ = v_isSharedCheck_664_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_654_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_664_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
lean_inc(v_a_640_);
v___x_659_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_640_, v_a_655_);
v___x_660_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_660_, 0, v_a_640_);
lean_ctor_set(v___x_660_, 1, v___x_659_);
lean_ctor_set_uint8(v___x_660_, sizeof(void*)*2, v___x_509_);
lean_ctor_set_uint8(v___x_660_, sizeof(void*)*2 + 1, v___x_509_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 0, v___x_660_);
v___x_662_ = v___x_657_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_660_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
else
{
lean_object* v_a_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_672_; 
lean_dec(v_a_640_);
lean_dec_ref(v_lhs_451_);
v_a_665_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_672_ == 0)
{
v___x_667_ = v___x_654_;
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_a_665_);
lean_dec(v___x_654_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_670_; 
if (v_isShared_668_ == 0)
{
v___x_670_ = v___x_667_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_a_665_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
}
else
{
lean_object* v_a_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_681_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
v_a_674_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_681_ == 0)
{
v___x_676_ = v___x_639_;
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_a_674_);
lean_dec(v___x_639_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_a_674_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
else
{
lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_689_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
v_a_682_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_689_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_689_ == 0)
{
v___x_684_ = v___x_637_;
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_dec(v___x_637_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_687_; 
if (v_isShared_685_ == 0)
{
v___x_687_ = v___x_684_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v_a_682_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_690_; 
lean_dec_ref(v___x_504_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_t_431_);
v___x_690_ = l_Lean_Expr_isConstOf(v_arg_507_, v___x_449_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_693_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v___x_691_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_691_, 0, v___x_690_);
lean_ctor_set_uint8(v___x_691_, 1, v___x_690_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v___x_691_);
v___x_693_ = v___x_455_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
else
{
uint8_t v___x_695_; 
lean_del_object(v___x_455_);
v___x_695_ = lean_unbox(v_val_443_);
if (v___x_695_ == 0)
{
lean_object* v___x_696_; 
lean_inc_ref(v_arg_459_);
lean_inc_ref(v_arg_492_);
v___x_696_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_arg_459_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_696_) == 0)
{
lean_object* v_a_697_; lean_object* v___x_698_; 
v_a_697_ = lean_ctor_get(v___x_696_, 0);
lean_inc(v_a_697_);
lean_dec_ref_known(v___x_696_, 1);
v___x_698_ = l_Lean_Meta_Sym_mkNotS(v_a_697_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_698_) == 0)
{
lean_object* v_a_699_; lean_object* v___x_700_; lean_object* v___x_702_; 
v_a_699_ = lean_ctor_get(v___x_698_, 0);
lean_inc(v_a_699_);
lean_dec_ref_known(v___x_698_, 1);
v___x_700_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__29));
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v_arg_507_);
v___x_702_ = v___x_445_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v_arg_507_);
v___x_702_ = v_reuseFailAlloc_734_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_703_ = lean_box(0);
v___x_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_704_, 0, v_arg_492_);
v___x_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_705_, 0, v_arg_459_);
v___x_706_ = lean_unsigned_to_nat(5u);
v___x_707_ = lean_mk_empty_array_with_capacity(v___x_706_);
v___x_708_ = lean_array_push(v___x_707_, v___x_702_);
v___x_709_ = lean_array_push(v___x_708_, v___x_703_);
v___x_710_ = lean_array_push(v___x_709_, v___x_703_);
v___x_711_ = lean_array_push(v___x_710_, v___x_704_);
v___x_712_ = lean_array_push(v___x_711_, v___x_705_);
v___x_713_ = l_Lean_Meta_mkAppOptM(v___x_700_, v___x_712_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_713_) == 0)
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_725_; 
v_a_714_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_725_ == 0)
{
v___x_716_ = v___x_713_;
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v___x_713_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; uint8_t v___x_721_; lean_object* v___x_723_; 
lean_inc(v_a_699_);
v___x_718_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_699_, v_a_714_);
v___x_719_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_719_, 0, v_a_699_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v___x_720_ = lean_unbox(v_val_443_);
lean_ctor_set_uint8(v___x_719_, sizeof(void*)*2, v___x_720_);
v___x_721_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
lean_ctor_set_uint8(v___x_719_, sizeof(void*)*2 + 1, v___x_721_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_719_);
v___x_723_ = v___x_716_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_719_);
v___x_723_ = v_reuseFailAlloc_724_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
return v___x_723_;
}
}
}
else
{
lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
lean_dec(v_a_699_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_726_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_733_ == 0)
{
v___x_728_ = v___x_713_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___x_713_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_a_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
}
else
{
lean_object* v_a_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_742_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v_a_735_ = lean_ctor_get(v___x_698_, 0);
v_isSharedCheck_742_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_742_ == 0)
{
v___x_737_ = v___x_698_;
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_a_735_);
lean_dec(v___x_698_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_740_; 
if (v_isShared_738_ == 0)
{
v___x_740_ = v___x_737_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_a_735_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
}
else
{
lean_object* v_a_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_750_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
v_a_743_ = lean_ctor_get(v___x_696_, 0);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_696_);
if (v_isSharedCheck_750_ == 0)
{
v___x_745_ = v___x_696_;
v_isShared_746_ = v_isSharedCheck_750_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_a_743_);
lean_dec(v___x_696_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_750_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_748_; 
if (v_isShared_746_ == 0)
{
v___x_748_ = v___x_745_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_a_743_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
else
{
lean_object* v___x_751_; 
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_inc_ref(v_arg_459_);
lean_inc_ref(v_arg_492_);
v___x_751_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_arg_459_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_762_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_762_ == 0)
{
v___x_754_ = v___x_751_;
v_isShared_755_ = v_isSharedCheck_762_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_dec(v___x_751_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_762_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
v___x_756_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__32);
v___x_757_ = l_Lean_mkAppB(v___x_756_, v_arg_492_, v_arg_459_);
v___x_758_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_758_, 0, v_a_752_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*2, v___x_506_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*2 + 1, v___x_506_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 0, v___x_758_);
v___x_760_ = v___x_754_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
else
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_763_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_751_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_751_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_771_; 
lean_dec_ref(v___x_504_);
lean_dec_ref(v___x_501_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_inc_ref(v_arg_503_);
v___x_771_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_503_, v___x_499_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v___x_773_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_772_);
lean_dec_ref_known(v___x_771_, 1);
lean_inc_ref(v_t_431_);
lean_inc_ref(v_arg_492_);
v___x_773_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_492_, v_t_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_773_) == 0)
{
lean_object* v_a_774_; lean_object* v___x_775_; 
v_a_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_a_774_);
lean_dec_ref_known(v___x_773_, 1);
v___x_775_ = l_Lean_Meta_Sym_mkOrS(v_a_772_, v_a_774_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_775_) == 0)
{
lean_object* v_a_776_; lean_object* v___x_777_; 
v_a_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc(v_a_776_);
lean_dec_ref_known(v___x_775_, 1);
lean_inc_ref(v_arg_503_);
v___x_777_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_503_, v___x_506_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_777_) == 0)
{
lean_object* v_a_778_; lean_object* v___x_779_; 
v_a_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_a_778_);
lean_dec_ref_known(v___x_777_, 1);
lean_inc_ref(v_t_431_);
lean_inc_ref(v_arg_459_);
v___x_779_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_459_, v_t_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_779_) == 0)
{
lean_object* v_a_780_; lean_object* v___x_781_; 
v_a_780_ = lean_ctor_get(v___x_779_, 0);
lean_inc(v_a_780_);
lean_dec_ref_known(v___x_779_, 1);
v___x_781_ = l_Lean_Meta_Sym_mkOrS(v_a_778_, v_a_780_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_781_) == 0)
{
lean_object* v_a_782_; lean_object* v___x_783_; 
v_a_782_ = lean_ctor_get(v___x_781_, 0);
lean_inc(v_a_782_);
lean_dec_ref_known(v___x_781_, 1);
v___x_783_ = l_Lean_Meta_Sym_mkAndS(v_a_776_, v_a_782_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_783_) == 0)
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_794_; 
v_a_784_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_794_ == 0)
{
v___x_786_ = v___x_783_;
v_isShared_787_ = v_isSharedCheck_794_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v___x_783_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_794_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_788_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__35);
v___x_789_ = l_Lean_mkApp4(v___x_788_, v_arg_503_, v_arg_492_, v_arg_459_, v_t_431_);
v___x_790_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_790_, 0, v_a_784_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
lean_ctor_set_uint8(v___x_790_, sizeof(void*)*2, v___x_499_);
lean_ctor_set_uint8(v___x_790_, sizeof(void*)*2 + 1, v___x_499_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_790_);
v___x_792_ = v___x_786_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_790_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
else
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_802_; 
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_795_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_802_ == 0)
{
v___x_797_ = v___x_783_;
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_783_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_800_; 
if (v_isShared_798_ == 0)
{
v___x_800_ = v___x_797_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_a_795_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
else
{
lean_object* v_a_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_810_; 
lean_dec(v_a_776_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_803_ = lean_ctor_get(v___x_781_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_810_ == 0)
{
v___x_805_ = v___x_781_;
v_isShared_806_ = v_isSharedCheck_810_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_a_803_);
lean_dec(v___x_781_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_810_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_808_; 
if (v_isShared_806_ == 0)
{
v___x_808_ = v___x_805_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_a_803_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
}
}
else
{
lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
lean_dec(v_a_778_);
lean_dec(v_a_776_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_811_ = lean_ctor_get(v___x_779_, 0);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_818_ == 0)
{
v___x_813_ = v___x_779_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_dec(v___x_779_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_a_811_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
else
{
lean_object* v_a_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_826_; 
lean_dec(v_a_776_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_819_ = lean_ctor_get(v___x_777_, 0);
v_isSharedCheck_826_ = !lean_is_exclusive(v___x_777_);
if (v_isSharedCheck_826_ == 0)
{
v___x_821_ = v___x_777_;
v_isShared_822_ = v_isSharedCheck_826_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_a_819_);
lean_dec(v___x_777_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_826_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v___x_824_; 
if (v_isShared_822_ == 0)
{
v___x_824_ = v___x_821_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_a_819_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
else
{
lean_object* v_a_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_834_; 
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_827_ = lean_ctor_get(v___x_775_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_834_ == 0)
{
v___x_829_ = v___x_775_;
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_a_827_);
lean_dec(v___x_775_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_832_; 
if (v_isShared_830_ == 0)
{
v___x_832_ = v___x_829_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_a_827_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
else
{
lean_object* v_a_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_842_; 
lean_dec(v_a_772_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_835_ = lean_ctor_get(v___x_773_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v___x_773_);
if (v_isSharedCheck_842_ == 0)
{
v___x_837_ = v___x_773_;
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_a_835_);
lean_dec(v___x_773_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
if (v_isShared_838_ == 0)
{
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_a_835_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return v___x_840_;
}
}
}
}
else
{
lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_850_; 
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_t_431_);
v_a_843_ = lean_ctor_get(v___x_771_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_850_ == 0)
{
v___x_845_ = v___x_771_;
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_dec(v___x_771_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_a_843_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_851_; 
lean_dec_ref(v___x_493_);
lean_del_object(v___x_455_);
lean_del_object(v___x_445_);
lean_dec_ref(v_t_431_);
v___x_851_ = lean_unbox(v_val_443_);
if (v___x_851_ == 0)
{
uint8_t v___x_852_; lean_object* v___x_853_; 
v___x_852_ = lean_unbox(v_val_443_);
lean_inc_ref(v_arg_492_);
v___x_853_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_492_, v___x_852_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_853_) == 0)
{
lean_object* v_a_854_; uint8_t v___x_855_; lean_object* v___x_856_; 
v_a_854_ = lean_ctor_get(v___x_853_, 0);
lean_inc(v_a_854_);
lean_dec_ref_known(v___x_853_, 1);
v___x_855_ = lean_unbox(v_val_443_);
lean_inc_ref(v_arg_459_);
v___x_856_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_459_, v___x_855_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_856_) == 0)
{
lean_object* v_a_857_; lean_object* v___x_858_; 
v_a_857_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_a_857_);
lean_dec_ref_known(v___x_856_, 1);
v___x_858_ = l_Lean_Meta_Sym_mkOrS(v_a_854_, v_a_857_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_872_; 
v_a_859_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_872_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_872_ == 0)
{
v___x_861_ = v___x_858_;
v_isShared_862_ = v_isSharedCheck_872_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v___x_858_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_872_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; uint8_t v___x_868_; lean_object* v___x_870_; 
v___x_863_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__38);
v___x_864_ = l_Lean_mkAppB(v___x_863_, v_arg_492_, v_arg_459_);
lean_inc(v_a_859_);
v___x_865_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_859_, v___x_864_);
v___x_866_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_866_, 0, v_a_859_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = lean_unbox(v_val_443_);
lean_ctor_set_uint8(v___x_866_, sizeof(void*)*2, v___x_867_);
v___x_868_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
lean_ctor_set_uint8(v___x_866_, sizeof(void*)*2 + 1, v___x_868_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v___x_866_);
v___x_870_ = v___x_861_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_866_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
else
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_880_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_873_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_880_ == 0)
{
v___x_875_ = v___x_858_;
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_858_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_878_; 
if (v_isShared_876_ == 0)
{
v___x_878_ = v___x_875_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_a_873_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
}
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec(v_a_854_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_881_ = lean_ctor_get(v___x_856_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_856_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_856_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_881_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_889_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_853_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_853_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
else
{
lean_object* v___x_897_; 
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
lean_inc_ref(v_arg_492_);
v___x_897_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_492_, v___x_499_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_897_) == 0)
{
lean_object* v_a_898_; lean_object* v___x_899_; 
v_a_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc(v_a_898_);
lean_dec_ref_known(v___x_897_, 1);
lean_inc_ref(v_arg_459_);
v___x_899_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_459_, v___x_499_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_901_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = l_Lean_Meta_Sym_mkAndS(v_a_898_, v_a_900_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_901_) == 0)
{
lean_object* v_a_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_912_; 
v_a_902_ = lean_ctor_get(v___x_901_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_901_);
if (v_isSharedCheck_912_ == 0)
{
v___x_904_ = v___x_901_;
v_isShared_905_ = v_isSharedCheck_912_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_a_902_);
lean_dec(v___x_901_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_912_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_910_; 
v___x_906_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__41);
v___x_907_ = l_Lean_mkAppB(v___x_906_, v_arg_492_, v_arg_459_);
v___x_908_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_908_, 0, v_a_902_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
lean_ctor_set_uint8(v___x_908_, sizeof(void*)*2, v___x_497_);
lean_ctor_set_uint8(v___x_908_, sizeof(void*)*2 + 1, v___x_497_);
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 0, v___x_908_);
v___x_910_ = v___x_904_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_908_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
else
{
lean_object* v_a_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_920_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_913_ = lean_ctor_get(v___x_901_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v___x_901_);
if (v_isSharedCheck_920_ == 0)
{
v___x_915_ = v___x_901_;
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_a_913_);
lean_dec(v___x_901_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_a_913_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
}
else
{
lean_object* v_a_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_928_; 
lean_dec(v_a_898_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_921_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_928_ == 0)
{
v___x_923_ = v___x_899_;
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_a_921_);
lean_dec(v___x_899_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_926_; 
if (v_isShared_924_ == 0)
{
v___x_926_ = v___x_923_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_a_921_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
}
else
{
lean_object* v_a_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_936_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_929_ = lean_ctor_get(v___x_897_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_936_ == 0)
{
v___x_931_ = v___x_897_;
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_a_929_);
lean_dec(v___x_897_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_934_; 
if (v_isShared_932_ == 0)
{
v___x_934_ = v___x_931_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_a_929_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
}
}
}
else
{
uint8_t v___x_937_; 
lean_dec_ref(v___x_493_);
lean_del_object(v___x_455_);
lean_del_object(v___x_445_);
lean_dec_ref(v_t_431_);
v___x_937_ = lean_unbox(v_val_443_);
if (v___x_937_ == 0)
{
uint8_t v___x_938_; lean_object* v___x_939_; 
v___x_938_ = lean_unbox(v_val_443_);
lean_inc_ref(v_arg_492_);
v___x_939_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_492_, v___x_938_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_939_) == 0)
{
lean_object* v_a_940_; uint8_t v___x_941_; lean_object* v___x_942_; 
v_a_940_ = lean_ctor_get(v___x_939_, 0);
lean_inc(v_a_940_);
lean_dec_ref_known(v___x_939_, 1);
v___x_941_ = lean_unbox(v_val_443_);
lean_inc_ref(v_arg_459_);
v___x_942_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_459_, v___x_941_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_942_) == 0)
{
lean_object* v_a_943_; lean_object* v___x_944_; 
v_a_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_a_943_);
lean_dec_ref_known(v___x_942_, 1);
v___x_944_ = l_Lean_Meta_Sym_mkAndS(v_a_940_, v_a_943_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_944_) == 0)
{
lean_object* v_a_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_958_; 
v_a_945_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_958_ == 0)
{
v___x_947_ = v___x_944_;
v_isShared_948_ = v_isSharedCheck_958_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_a_945_);
lean_dec(v___x_944_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_958_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; uint8_t v___x_954_; lean_object* v___x_956_; 
v___x_949_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__44);
v___x_950_ = l_Lean_mkAppB(v___x_949_, v_arg_492_, v_arg_459_);
lean_inc(v_a_945_);
v___x_951_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_945_, v___x_950_);
v___x_952_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_952_, 0, v_a_945_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = lean_unbox(v_val_443_);
lean_ctor_set_uint8(v___x_952_, sizeof(void*)*2, v___x_953_);
v___x_954_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
lean_ctor_set_uint8(v___x_952_, sizeof(void*)*2 + 1, v___x_954_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 0, v___x_952_);
v___x_956_ = v___x_947_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v___x_952_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
else
{
lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_966_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_959_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_966_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_966_ == 0)
{
v___x_961_ = v___x_944_;
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v___x_944_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_964_; 
if (v_isShared_962_ == 0)
{
v___x_964_ = v___x_961_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_a_959_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
}
}
else
{
lean_object* v_a_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_974_; 
lean_dec(v_a_940_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_967_ = lean_ctor_get(v___x_942_, 0);
v_isSharedCheck_974_ = !lean_is_exclusive(v___x_942_);
if (v_isSharedCheck_974_ == 0)
{
v___x_969_ = v___x_942_;
v_isShared_970_ = v_isSharedCheck_974_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_a_967_);
lean_dec(v___x_942_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_974_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_972_; 
if (v_isShared_970_ == 0)
{
v___x_972_ = v___x_969_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_a_967_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
}
else
{
lean_object* v_a_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_982_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_975_ = lean_ctor_get(v___x_939_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_982_ == 0)
{
v___x_977_ = v___x_939_;
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_a_975_);
lean_dec(v___x_939_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_980_; 
if (v_isShared_978_ == 0)
{
v___x_980_ = v___x_977_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_a_975_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
else
{
lean_object* v___x_983_; 
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
lean_inc_ref(v_arg_492_);
v___x_983_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_492_, v___x_497_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; lean_object* v___x_985_; 
v_a_984_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_a_984_);
lean_dec_ref_known(v___x_983_, 1);
lean_inc_ref(v_arg_459_);
v___x_985_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_459_, v___x_497_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v___x_987_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_985_, 1);
v___x_987_ = l_Lean_Meta_Sym_mkOrS(v_a_984_, v_a_986_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_998_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
v_isSharedCheck_998_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_998_ == 0)
{
v___x_990_ = v___x_987_;
v_isShared_991_ = v_isSharedCheck_998_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_a_988_);
lean_dec(v___x_987_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_998_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_996_; 
v___x_992_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__47);
v___x_993_ = l_Lean_mkAppB(v___x_992_, v_arg_492_, v_arg_459_);
v___x_994_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_994_, 0, v_a_988_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
lean_ctor_set_uint8(v___x_994_, sizeof(void*)*2, v___x_495_);
lean_ctor_set_uint8(v___x_994_, sizeof(void*)*2 + 1, v___x_495_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 0, v___x_994_);
v___x_996_ = v___x_990_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_994_);
v___x_996_ = v_reuseFailAlloc_997_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
return v___x_996_;
}
}
}
else
{
lean_object* v_a_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1006_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_999_ = lean_ctor_get(v___x_987_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_1001_ = v___x_987_;
v_isShared_1002_ = v_isSharedCheck_1006_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_a_999_);
lean_dec(v___x_987_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1006_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v___x_1004_; 
if (v_isShared_1002_ == 0)
{
v___x_1004_ = v___x_1001_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_a_999_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
}
}
else
{
lean_object* v_a_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1014_; 
lean_dec(v_a_984_);
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_1007_ = lean_ctor_get(v___x_985_, 0);
v_isSharedCheck_1014_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1009_ = v___x_985_;
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_a_1007_);
lean_dec(v___x_985_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1012_; 
if (v_isShared_1010_ == 0)
{
v___x_1012_ = v___x_1009_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_a_1007_);
v___x_1012_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
return v___x_1012_;
}
}
}
}
else
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1022_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
v_a_1015_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1017_ = v___x_983_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_983_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_a_1015_);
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
else
{
uint8_t v___x_1023_; 
lean_dec_ref(v___x_493_);
lean_del_object(v___x_445_);
lean_dec_ref(v_t_431_);
v___x_1023_ = lean_unbox(v_val_443_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_del_object(v___x_455_);
lean_inc_ref(v_arg_492_);
v___x_1024_ = l_Lean_Meta_Sym_mkNotS(v_arg_492_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_1024_) == 0)
{
lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1038_; 
v_a_1025_ = lean_ctor_get(v___x_1024_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1024_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1027_ = v___x_1024_;
v_isShared_1028_ = v_isSharedCheck_1038_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_dec(v___x_1024_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1038_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; uint8_t v___x_1034_; lean_object* v___x_1036_; 
v___x_1029_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__50);
v___x_1030_ = l_Lean_mkAppB(v___x_1029_, v_arg_492_, v_arg_459_);
lean_inc(v_a_1025_);
v___x_1031_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___lam__0(v___x_447_, v_lhs_451_, v_a_1025_, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1032_, 0, v_a_1025_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
v___x_1033_ = lean_unbox(v_val_443_);
lean_ctor_set_uint8(v___x_1032_, sizeof(void*)*2, v___x_1033_);
v___x_1034_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
lean_ctor_set_uint8(v___x_1032_, sizeof(void*)*2 + 1, v___x_1034_);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 0, v___x_1032_);
v___x_1036_ = v___x_1027_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1032_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
else
{
lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
lean_dec_ref(v_arg_492_);
lean_dec_ref(v_arg_459_);
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v_a_1039_ = lean_ctor_get(v___x_1024_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1024_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1041_ = v___x_1024_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_dec(v___x_1024_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1039_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
return v___x_1044_;
}
}
}
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1051_; 
lean_dec_ref(v_lhs_451_);
lean_dec(v_val_443_);
v___x_1047_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__53);
lean_inc_ref(v_arg_492_);
v___x_1048_ = l_Lean_mkAppB(v___x_1047_, v_arg_492_, v_arg_459_);
v___x_1049_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1049_, 0, v_arg_492_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
lean_ctor_set_uint8(v___x_1049_, sizeof(void*)*2, v___x_486_);
lean_ctor_set_uint8(v___x_1049_, sizeof(void*)*2 + 1, v___x_486_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v___x_1049_);
v___x_1051_ = v___x_455_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
}
}
else
{
uint8_t v___x_1053_; 
lean_dec_ref(v___x_484_);
lean_del_object(v___x_455_);
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec_ref(v_t_431_);
v___x_1053_ = lean_unbox(v_val_443_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__55));
v___y_488_ = v___x_1054_;
goto v___jp_487_;
}
else
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__57));
v___y_488_ = v___x_1055_;
goto v___jp_487_;
}
}
v___jp_460_:
{
lean_object* v___x_463_; 
lean_inc_ref(v_arg_459_);
v___x_463_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_459_, v___y_462_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_463_) == 0)
{
lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_475_; 
v_a_464_ = lean_ctor_get(v___x_463_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_475_ == 0)
{
v___x_466_ = v___x_463_;
v_isShared_467_ = v_isSharedCheck_475_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_dec(v___x_463_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_475_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; lean_object* v___x_471_; lean_object* v___x_473_; 
lean_inc(v___y_461_);
v___x_468_ = l_Lean_mkConst(v___y_461_, v___x_447_);
v___x_469_ = l_Lean_Expr_app___override(v___x_468_, v_arg_459_);
v___x_470_ = 0;
v___x_471_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_471_, 0, v_a_464_);
lean_ctor_set(v___x_471_, 1, v___x_469_);
lean_ctor_set_uint8(v___x_471_, sizeof(void*)*2, v___x_470_);
lean_ctor_set_uint8(v___x_471_, sizeof(void*)*2 + 1, v___x_470_);
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 0, v___x_471_);
v___x_473_ = v___x_466_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
else
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_483_; 
lean_dec_ref(v_arg_459_);
v_a_476_ = lean_ctor_get(v___x_463_, 0);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_483_ == 0)
{
v___x_478_ = v___x_463_;
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v___x_463_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_479_ == 0)
{
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_a_476_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
v___jp_487_:
{
uint8_t v___x_489_; 
v___x_489_ = lean_unbox(v_val_443_);
lean_dec(v_val_443_);
if (v___x_489_ == 0)
{
v___y_461_ = v___y_488_;
v___y_462_ = v___x_486_;
goto v___jp_460_;
}
else
{
uint8_t v___x_490_; 
v___x_490_ = 0;
v___y_461_ = v___y_488_;
v___y_462_ = v___x_490_;
goto v___jp_460_;
}
}
}
}
}
else
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1064_; 
lean_dec_ref(v_lhs_451_);
lean_del_object(v___x_445_);
lean_dec(v_val_443_);
lean_dec_ref(v_t_431_);
v_a_1057_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1059_ = v___x_452_;
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v___x_452_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_a_1057_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
}
}
else
{
lean_object* v___x_1066_; 
lean_dec(v___x_442_);
v___x_1066_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_a_430_);
if (lean_obj_tag(v___x_1066_) == 0)
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
lean_dec_ref(v_t_431_);
lean_dec_ref(v_a_430_);
v___x_1067_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v___x_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
return v___x_1068_;
}
else
{
lean_object* v___x_1069_; 
lean_dec_ref_known(v___x_1066_, 1);
lean_inc_ref(v_a_430_);
lean_inc_ref(v_t_431_);
v___x_1069_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_t_431_, v_a_430_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
if (lean_obj_tag(v___x_1069_) == 0)
{
lean_object* v_a_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1080_; 
v_a_1070_ = lean_ctor_get(v___x_1069_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1069_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1072_ = v___x_1069_;
v_isShared_1073_ = v_isSharedCheck_1080_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_a_1070_);
lean_dec(v___x_1069_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1080_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1074_; uint8_t v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1078_; 
v___x_1074_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(v_a_430_, v_t_431_);
v___x_1075_ = 0;
v___x_1076_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1076_, 0, v_a_1070_);
lean_ctor_set(v___x_1076_, 1, v___x_1074_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*2, v___x_1075_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*2 + 1, v___x_1075_);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 0, v___x_1076_);
v___x_1078_ = v___x_1072_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1076_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
else
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
lean_dec_ref(v_t_431_);
lean_dec_ref(v_a_430_);
v_a_1081_ = lean_ctor_get(v___x_1069_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1069_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1083_ = v___x_1069_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1069_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1081_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
}
}
v___jp_439_:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v___x_441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
return v___x_441_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___boxed(lean_object* v_a_1089_, lean_object* v_t_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(v_a_1089_, v_t_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec_ref(v_a_1091_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(lean_object* v_x_1099_, uint8_t v_bi_1100_, lean_object* v_t_1101_, lean_object* v_b_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___y_1111_; lean_object* v___x_1114_; uint8_t v_debug_1115_; 
v___x_1114_ = lean_st_ref_get(v___y_1104_);
v_debug_1115_ = lean_ctor_get_uint8(v___x_1114_, sizeof(void*)*13);
lean_dec(v___x_1114_);
if (v_debug_1115_ == 0)
{
v___y_1111_ = v___y_1104_;
goto v___jp_1110_;
}
else
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1101_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
if (lean_obj_tag(v___x_1116_) == 0)
{
lean_object* v___x_1117_; 
lean_dec_ref_known(v___x_1116_, 1);
v___x_1117_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
if (lean_obj_tag(v___x_1117_) == 0)
{
lean_dec_ref_known(v___x_1117_, 1);
v___y_1111_ = v___y_1104_;
goto v___jp_1110_;
}
else
{
lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1125_; 
lean_dec_ref(v_b_1102_);
lean_dec_ref(v_t_1101_);
lean_dec(v_x_1099_);
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
v_isSharedCheck_1125_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1120_ = v___x_1117_;
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_dec(v___x_1117_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1121_ == 0)
{
v___x_1123_ = v___x_1120_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v_a_1118_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
}
}
else
{
lean_object* v_a_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
lean_dec_ref(v_b_1102_);
lean_dec_ref(v_t_1101_);
lean_dec(v_x_1099_);
v_a_1126_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1128_ = v___x_1116_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_a_1126_);
lean_dec(v___x_1116_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_a_1126_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
v___jp_1110_:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1112_ = l_Lean_Expr_lam___override(v_x_1099_, v_t_1101_, v_b_1102_, v_bi_1100_);
v___x_1113_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1112_, v___y_1111_);
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg___boxed(lean_object* v_x_1134_, lean_object* v_bi_1135_, lean_object* v_t_1136_, lean_object* v_b_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
uint8_t v_bi_boxed_1145_; lean_object* v_res_1146_; 
v_bi_boxed_1145_ = lean_unbox(v_bi_1135_);
v_res_1146_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v_x_1134_, v_bi_boxed_1145_, v_t_1136_, v_b_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(lean_object* v_x_1147_, uint8_t v_bi_1148_, lean_object* v_t_1149_, lean_object* v_b_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v_x_1147_, v_bi_1148_, v_t_1149_, v_b_1150_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___boxed(lean_object* v_x_1162_, lean_object* v_bi_1163_, lean_object* v_t_1164_, lean_object* v_b_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
uint8_t v_bi_boxed_1176_; lean_object* v_res_1177_; 
v_bi_boxed_1176_ = lean_unbox(v_bi_1163_);
v_res_1177_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0(v_x_1162_, v_bi_boxed_1176_, v_t_1164_, v_b_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(lean_object* v_declName_1178_, lean_object* v_us_1179_, lean_object* v___y_1180_){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = l_Lean_Expr_const___override(v_declName_1178_, v_us_1179_);
v___x_1183_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1182_, v___y_1180_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg___boxed(lean_object* v_declName_1184_, lean_object* v_us_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v_declName_1184_, v_us_1185_, v___y_1186_);
lean_dec(v___y_1186_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(lean_object* v_declName_1189_, lean_object* v_us_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v_declName_1189_, v_us_1190_, v___y_1195_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___boxed(lean_object* v_declName_1202_, lean_object* v_us_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1(v_declName_1202_, v_us_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(lean_object* v_idx_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = l_Lean_Expr_bvar___override(v_idx_1215_);
v___x_1219_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1218_, v___y_1216_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg___boxed(lean_object* v_idx_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v_idx_1220_, v___y_1221_);
lean_dec(v___y_1221_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(lean_object* v_idx_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v_idx_1224_, v___y_1229_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___boxed(lean_object* v_idx_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3(v_idx_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(lean_object* v_x_1248_, uint8_t v_bi_1249_, lean_object* v_t_1250_, lean_object* v_b_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v___y_1260_; lean_object* v___x_1263_; uint8_t v_debug_1264_; 
v___x_1263_ = lean_st_ref_get(v___y_1253_);
v_debug_1264_ = lean_ctor_get_uint8(v___x_1263_, sizeof(void*)*13);
lean_dec(v___x_1263_);
if (v_debug_1264_ == 0)
{
v___y_1260_ = v___y_1253_;
goto v___jp_1259_;
}
else
{
lean_object* v___x_1265_; 
v___x_1265_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1250_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
if (lean_obj_tag(v___x_1265_) == 0)
{
lean_object* v___x_1266_; 
lean_dec_ref_known(v___x_1265_, 1);
v___x_1266_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
if (lean_obj_tag(v___x_1266_) == 0)
{
lean_dec_ref_known(v___x_1266_, 1);
v___y_1260_ = v___y_1253_;
goto v___jp_1259_;
}
else
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1274_; 
lean_dec_ref(v_b_1251_);
lean_dec_ref(v_t_1250_);
lean_dec(v_x_1248_);
v_a_1267_ = lean_ctor_get(v___x_1266_, 0);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___x_1266_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1269_ = v___x_1266_;
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v___x_1266_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1267_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
else
{
lean_object* v_a_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1282_; 
lean_dec_ref(v_b_1251_);
lean_dec_ref(v_t_1250_);
lean_dec(v_x_1248_);
v_a_1275_ = lean_ctor_get(v___x_1265_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v___x_1265_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1277_ = v___x_1265_;
v_isShared_1278_ = v_isSharedCheck_1282_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_a_1275_);
lean_dec(v___x_1265_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1282_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___x_1280_; 
if (v_isShared_1278_ == 0)
{
v___x_1280_ = v___x_1277_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_a_1275_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
v___jp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = l_Lean_Expr_forallE___override(v_x_1248_, v_t_1250_, v_b_1251_, v_bi_1249_);
v___x_1262_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1261_, v___y_1260_);
return v___x_1262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg___boxed(lean_object* v_x_1283_, lean_object* v_bi_1284_, lean_object* v_t_1285_, lean_object* v_b_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
uint8_t v_bi_boxed_1294_; lean_object* v_res_1295_; 
v_bi_boxed_1294_ = lean_unbox(v_bi_1284_);
v_res_1295_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v_x_1283_, v_bi_boxed_1294_, v_t_1285_, v_b_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec_ref(v___y_1289_);
lean_dec(v___y_1288_);
lean_dec_ref(v___y_1287_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(lean_object* v_x_1296_, uint8_t v_bi_1297_, lean_object* v_t_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
lean_object* v___x_1310_; 
v___x_1310_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v_x_1296_, v_bi_1297_, v_t_1298_, v_b_1299_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___boxed(lean_object* v_x_1311_, lean_object* v_bi_1312_, lean_object* v_t_1313_, lean_object* v_b_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
uint8_t v_bi_boxed_1325_; lean_object* v_res_1326_; 
v_bi_boxed_1325_ = lean_unbox(v_bi_1312_);
v_res_1326_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4(v_x_1311_, v_bi_boxed_1325_, v_t_1313_, v_b_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(lean_object* v_f_1327_, lean_object* v_a_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_){
_start:
{
lean_object* v___y_1337_; lean_object* v___x_1340_; uint8_t v_debug_1341_; 
v___x_1340_ = lean_st_ref_get(v___y_1330_);
v_debug_1341_ = lean_ctor_get_uint8(v___x_1340_, sizeof(void*)*13);
lean_dec(v___x_1340_);
if (v_debug_1341_ == 0)
{
v___y_1337_ = v___y_1330_;
goto v___jp_1336_;
}
else
{
lean_object* v___x_1342_; 
v___x_1342_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1327_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_);
if (lean_obj_tag(v___x_1342_) == 0)
{
lean_object* v___x_1343_; 
lean_dec_ref_known(v___x_1342_, 1);
v___x_1343_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_);
if (lean_obj_tag(v___x_1343_) == 0)
{
lean_dec_ref_known(v___x_1343_, 1);
v___y_1337_ = v___y_1330_;
goto v___jp_1336_;
}
else
{
lean_object* v_a_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1351_; 
lean_dec_ref(v_a_1328_);
lean_dec_ref(v_f_1327_);
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1346_ = v___x_1343_;
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_a_1344_);
lean_dec(v___x_1343_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1349_; 
if (v_isShared_1347_ == 0)
{
v___x_1349_ = v___x_1346_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_a_1344_);
v___x_1349_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
return v___x_1349_;
}
}
}
}
else
{
lean_object* v_a_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1359_; 
lean_dec_ref(v_a_1328_);
lean_dec_ref(v_f_1327_);
v_a_1352_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1354_ = v___x_1342_;
v_isShared_1355_ = v_isSharedCheck_1359_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_a_1352_);
lean_dec(v___x_1342_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1359_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1357_; 
if (v_isShared_1355_ == 0)
{
v___x_1357_ = v___x_1354_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v_a_1352_);
v___x_1357_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
return v___x_1357_;
}
}
}
}
v___jp_1336_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1338_ = l_Lean_Expr_app___override(v_f_1327_, v_a_1328_);
v___x_1339_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1338_, v___y_1337_);
return v___x_1339_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg___boxed(lean_object* v_f_1360_, lean_object* v_a_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
v_res_1369_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_1360_, v_a_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(lean_object* v_f_1370_, lean_object* v_a_u2081_1371_, lean_object* v_a_u2082_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_1370_, v_a_u2081_1371_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
if (lean_obj_tag(v___x_1383_) == 0)
{
lean_object* v_a_1384_; lean_object* v___x_1385_; 
v_a_1384_ = lean_ctor_get(v___x_1383_, 0);
lean_inc(v_a_1384_);
lean_dec_ref_known(v___x_1383_, 1);
v___x_1385_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_a_1384_, v_a_u2082_1372_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
return v___x_1385_;
}
else
{
lean_dec_ref(v_a_u2082_1372_);
return v___x_1383_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2___boxed(lean_object* v_f_1386_, lean_object* v_a_u2081_1387_, lean_object* v_a_u2082_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(v_f_1386_, v_a_u2081_1387_, v_a_u2082_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(lean_object* v_f_1400_, lean_object* v_a_u2081_1401_, lean_object* v_a_u2082_1402_, lean_object* v_a_u2083_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__2(v_f_1400_, v_a_u2081_1401_, v_a_u2082_1402_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
if (lean_obj_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v___x_1416_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_a_1415_);
lean_dec_ref_known(v___x_1414_, 1);
v___x_1416_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_a_1415_, v_a_u2083_1403_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
return v___x_1416_;
}
else
{
lean_dec_ref(v_a_u2083_1403_);
return v___x_1414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2___boxed(lean_object* v_f_1417_, lean_object* v_a_u2081_1418_, lean_object* v_a_u2082_1419_, lean_object* v_a_u2083_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(v_f_1417_, v_a_u2081_1418_, v_a_u2082_1419_, v_a_u2083_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec(v___y_1425_);
lean_dec_ref(v___y_1424_);
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
return v_res_1431_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__2(void){
_start:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1437_ = lean_box(0);
v___x_1438_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__1));
v___x_1439_ = l_Lean_mkConst(v___x_1438_, v___x_1437_);
return v___x_1439_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__12(void){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1457_ = lean_box(0);
v___x_1458_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__11));
v___x_1459_ = l_Lean_mkConst(v___x_1458_, v___x_1457_);
return v___x_1459_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__15(void){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1465_ = lean_box(0);
v___x_1466_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__14));
v___x_1467_ = l_Lean_mkConst(v___x_1466_, v___x_1465_);
return v___x_1467_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__18(void){
_start:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1473_ = lean_box(0);
v___x_1474_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__17));
v___x_1475_ = l_Lean_mkConst(v___x_1474_, v___x_1473_);
return v___x_1475_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__21(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_box(0);
v___x_1482_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__20));
v___x_1483_ = l_Lean_mkConst(v___x_1482_, v___x_1481_);
return v___x_1483_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__34(void){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1502_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_1503_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__2);
v___x_1504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
lean_ctor_set(v___x_1504_, 1, v___x_1502_);
return v___x_1504_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__35(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__34, &l_Lean_Meta_Sym_Simp_nnf___closed__34_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__34);
v___x_1506_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__33));
v___x_1507_ = l_Lean_mkConst(v___x_1506_, v___x_1505_);
return v___x_1507_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__36(void){
_start:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1508_ = lean_unsigned_to_nat(0u);
v___x_1509_ = l_Lean_Level_ofNat(v___x_1508_);
return v___x_1509_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__37(void){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1510_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__36, &l_Lean_Meta_Sym_Simp_nnf___closed__36_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__36);
v___x_1511_ = l_Lean_Expr_sort___override(v___x_1510_);
return v___x_1511_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__38(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1512_ = lean_box(0);
v___x_1513_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__7));
v___x_1514_ = l_Lean_mkConst(v___x_1513_, v___x_1512_);
return v___x_1514_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__41(void){
_start:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1519_ = lean_box(0);
v___x_1520_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__40));
v___x_1521_ = l_Lean_mkConst(v___x_1520_, v___x_1519_);
return v___x_1521_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__44(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_box(0);
v___x_1527_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__43));
v___x_1528_ = l_Lean_mkConst(v___x_1527_, v___x_1526_);
return v___x_1528_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__47(void){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1534_ = lean_box(0);
v___x_1535_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__46));
v___x_1536_ = l_Lean_mkConst(v___x_1535_, v___x_1534_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__50(void){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1542_ = lean_box(0);
v___x_1543_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__49));
v___x_1544_ = l_Lean_mkConst(v___x_1543_, v___x_1542_);
return v___x_1544_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__57(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1558_ = lean_box(0);
v___x_1559_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__56));
v___x_1560_ = l_Lean_mkConst(v___x_1559_, v___x_1558_);
return v___x_1560_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__60(void){
_start:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1566_ = lean_box(0);
v___x_1567_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__59));
v___x_1568_ = l_Lean_mkConst(v___x_1567_, v___x_1566_);
return v___x_1568_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_nnf___closed__63(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1574_ = lean_box(0);
v___x_1575_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__62));
v___x_1576_ = l_Lean_mkConst(v___x_1575_, v___x_1574_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf(lean_object* v_e_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
uint8_t v_a_1589_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; uint8_t v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; uint8_t v_a_1673_; lean_object* v___x_1728_; 
lean_inc_ref(v_e_1577_);
v___x_1728_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1577_, v_a_1584_);
if (lean_obj_tag(v___x_1728_) == 0)
{
lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_2354_; 
v_a_1729_ = lean_ctor_get(v___x_1728_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_1731_ = v___x_1728_;
v_isShared_1732_ = v_isSharedCheck_2354_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_dec(v___x_1728_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_2354_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1733_; uint8_t v___x_1734_; 
v___x_1733_ = l_Lean_Expr_cleanupAnnotations(v_a_1729_);
lean_dec(v_a_1729_);
v___x_1734_ = l_Lean_Expr_isApp(v___x_1733_);
if (v___x_1734_ == 0)
{
lean_dec_ref(v___x_1733_);
lean_del_object(v___x_1731_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v_arg_1735_; lean_object* v___y_1737_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___x_1776_; lean_object* v___x_1777_; uint8_t v___x_1778_; 
v_arg_1735_ = lean_ctor_get(v___x_1733_, 1);
lean_inc_ref(v_arg_1735_);
v___x_1776_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1733_);
lean_dec_ref(v___x_1733_);
v___x_1777_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__7));
v___x_1778_ = l_Lean_Expr_isConstOf(v___x_1776_, v___x_1777_);
if (v___x_1778_ == 0)
{
uint8_t v___x_1779_; 
lean_del_object(v___x_1731_);
v___x_1779_ = l_Lean_Expr_isApp(v___x_1776_);
if (v___x_1779_ == 0)
{
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_arg_1735_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v_arg_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; 
v_arg_1780_ = lean_ctor_get(v___x_1776_, 1);
lean_inc_ref(v_arg_1780_);
v___x_1781_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1776_);
lean_dec_ref(v___x_1776_);
v___x_1782_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__9));
v___x_1783_ = l_Lean_Expr_isConstOf(v___x_1781_, v___x_1782_);
if (v___x_1783_ == 0)
{
uint8_t v___x_1784_; 
v___x_1784_ = l_Lean_Expr_isApp(v___x_1781_);
if (v___x_1784_ == 0)
{
lean_dec_ref(v___x_1781_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v_arg_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; uint8_t v___x_1788_; 
v_arg_1785_ = lean_ctor_get(v___x_1781_, 1);
lean_inc_ref(v_arg_1785_);
v___x_1786_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1781_);
lean_dec_ref(v___x_1781_);
v___x_1787_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_1788_ = l_Lean_Expr_isConstOf(v___x_1786_, v___x_1787_);
if (v___x_1788_ == 0)
{
uint8_t v___x_1789_; 
v___x_1789_ = l_Lean_Expr_isApp(v___x_1786_);
if (v___x_1789_ == 0)
{
lean_dec_ref(v___x_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v_arg_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v_arg_1790_ = lean_ctor_get(v___x_1786_, 1);
lean_inc_ref(v_arg_1790_);
v___x_1791_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1786_);
lean_dec_ref(v___x_1786_);
v___x_1792_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__11));
v___x_1793_ = l_Lean_Expr_isConstOf(v___x_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint8_t v___x_1794_; 
v___x_1794_ = l_Lean_Expr_isApp(v___x_1791_);
if (v___x_1794_ == 0)
{
lean_dec_ref(v___x_1791_);
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1795_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1791_);
v___x_1796_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__18));
v___x_1797_ = l_Lean_Expr_isConstOf(v___x_1795_, v___x_1796_);
lean_dec_ref(v___x_1795_);
if (v___x_1797_ == 0)
{
lean_dec_ref(v___x_1791_);
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___y_1593_ = v_a_1581_;
v___y_1594_ = v_a_1582_;
v___y_1595_ = v_a_1583_;
v___y_1596_ = v_a_1584_;
v___y_1597_ = v_a_1585_;
v___y_1598_ = v_a_1586_;
goto v___jp_1592_;
}
else
{
lean_object* v_arg_1798_; uint8_t v___x_1799_; 
lean_dec_ref(v_e_1577_);
v_arg_1798_ = lean_ctor_get(v___x_1791_, 1);
lean_inc_ref(v_arg_1798_);
lean_dec_ref(v___x_1791_);
v___x_1799_ = l_Lean_Expr_isProp(v_arg_1798_);
lean_dec_ref(v_arg_1798_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___x_1800_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1800_, 0, v___x_1799_);
lean_ctor_set_uint8(v___x_1800_, 1, v___x_1799_);
v___x_1801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
return v___x_1801_;
}
else
{
lean_object* v___x_1802_; 
lean_inc_ref(v_arg_1780_);
lean_inc_ref(v_arg_1790_);
v___x_1802_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1790_, v_arg_1780_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v___x_1804_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1803_);
lean_dec_ref_known(v___x_1802_, 1);
lean_inc_ref(v_arg_1790_);
v___x_1804_ = l_Lean_Meta_Sym_mkNotS(v_arg_1790_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1804_) == 0)
{
lean_object* v_a_1805_; lean_object* v___x_1806_; 
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
lean_inc(v_a_1805_);
lean_dec_ref_known(v___x_1804_, 1);
lean_inc_ref(v_arg_1735_);
v___x_1806_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_a_1805_, v_arg_1735_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1806_) == 0)
{
lean_object* v_a_1807_; lean_object* v___x_1808_; 
v_a_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_a_1807_);
lean_dec_ref_known(v___x_1806_, 1);
v___x_1808_ = l_Lean_Meta_Sym_mkAndS(v_a_1803_, v_a_1807_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1819_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1819_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1819_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1817_; 
v___x_1813_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__12, &l_Lean_Meta_Sym_Simp_nnf___closed__12_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__12);
v___x_1814_ = l_Lean_mkApp4(v___x_1813_, v_arg_1790_, v_arg_1785_, v_arg_1780_, v_arg_1735_);
v___x_1815_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1815_, 0, v_a_1809_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
lean_ctor_set_uint8(v___x_1815_, sizeof(void*)*2, v___x_1793_);
lean_ctor_set_uint8(v___x_1815_, sizeof(void*)*2 + 1, v___x_1793_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v___x_1815_);
v___x_1817_ = v___x_1811_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v___x_1815_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1820_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v___x_1808_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_a_1820_);
lean_dec(v___x_1808_);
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
else
{
lean_object* v_a_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1835_; 
lean_dec(v_a_1803_);
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1828_ = lean_ctor_get(v___x_1806_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1830_ = v___x_1806_;
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_a_1828_);
lean_dec(v___x_1806_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_a_1828_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
return v___x_1833_;
}
}
}
}
else
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1843_; 
lean_dec(v_a_1803_);
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1836_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1838_ = v___x_1804_;
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1804_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1839_ == 0)
{
v___x_1841_ = v___x_1838_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_a_1836_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
}
else
{
lean_object* v_a_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1851_; 
lean_dec_ref(v_arg_1790_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1844_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1846_ = v___x_1802_;
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_a_1844_);
lean_dec(v___x_1802_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1849_; 
if (v_isShared_1847_ == 0)
{
v___x_1849_ = v___x_1846_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_a_1844_);
v___x_1849_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
return v___x_1849_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_1852_; 
lean_dec_ref(v___x_1791_);
lean_dec_ref(v_e_1577_);
v___x_1852_ = l_Lean_Expr_isProp(v_arg_1790_);
lean_dec_ref(v_arg_1790_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___x_1853_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1853_, 0, v___x_1852_);
lean_ctor_set_uint8(v___x_1853_, 1, v___x_1852_);
v___x_1854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1853_);
return v___x_1854_;
}
else
{
lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1855_ = lean_box(0);
v___x_1856_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3, &l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__3);
v___x_1857_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v___x_1787_, v___x_1856_, v_a_1582_);
if (lean_obj_tag(v___x_1857_) == 0)
{
lean_object* v_a_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v_a_1858_ = lean_ctor_get(v___x_1857_, 0);
lean_inc(v_a_1858_);
lean_dec_ref_known(v___x_1857_, 1);
v___x_1859_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_1860_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00Lean_Meta_Sym_Simp_nnf_spec__1___redArg(v___x_1859_, v___x_1855_, v_a_1582_);
if (lean_obj_tag(v___x_1860_) == 0)
{
lean_object* v_a_1861_; lean_object* v___x_1862_; 
v_a_1861_ = lean_ctor_get(v___x_1860_, 0);
lean_inc(v_a_1861_);
lean_dec_ref_known(v___x_1860_, 1);
v___x_1862_ = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_1581_);
if (lean_obj_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v___x_1864_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1862_, 1);
lean_inc_ref(v_arg_1785_);
v___x_1864_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2(v_a_1858_, v_a_1861_, v_arg_1785_, v_a_1863_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1864_) == 0)
{
lean_object* v_a_1865_; lean_object* v___x_1866_; 
v_a_1865_ = lean_ctor_get(v___x_1864_, 0);
lean_inc_n(v_a_1865_, 2);
lean_dec_ref_known(v___x_1864_, 1);
lean_inc_ref(v_arg_1780_);
v___x_1866_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_a_1865_, v_arg_1780_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1866_) == 0)
{
lean_object* v_a_1867_; lean_object* v___x_1868_; 
v_a_1867_ = lean_ctor_get(v___x_1866_, 0);
lean_inc(v_a_1867_);
lean_dec_ref_known(v___x_1866_, 1);
v___x_1868_ = l_Lean_Meta_Sym_mkNotS(v_a_1865_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1868_) == 0)
{
lean_object* v_a_1869_; lean_object* v___x_1870_; 
v_a_1869_ = lean_ctor_get(v___x_1868_, 0);
lean_inc(v_a_1869_);
lean_dec_ref_known(v___x_1868_, 1);
lean_inc_ref(v_arg_1735_);
v___x_1870_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_a_1869_, v_arg_1735_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1870_) == 0)
{
lean_object* v_a_1871_; lean_object* v___x_1872_; 
v_a_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_a_1871_);
lean_dec_ref_known(v___x_1870_, 1);
v___x_1872_ = l_Lean_Meta_Sym_mkAndS(v_a_1867_, v_a_1871_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1872_) == 0)
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1883_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1875_ = v___x_1872_;
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v___x_1872_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1881_; 
v___x_1877_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__15, &l_Lean_Meta_Sym_Simp_nnf___closed__15_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__15);
v___x_1878_ = l_Lean_mkApp3(v___x_1877_, v_arg_1785_, v_arg_1780_, v_arg_1735_);
v___x_1879_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1879_, 0, v_a_1873_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
lean_ctor_set_uint8(v___x_1879_, sizeof(void*)*2, v___x_1788_);
lean_ctor_set_uint8(v___x_1879_, sizeof(void*)*2 + 1, v___x_1788_);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 0, v___x_1879_);
v___x_1881_ = v___x_1875_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v___x_1879_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
else
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1891_; 
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1884_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1886_ = v___x_1872_;
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1872_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1889_; 
if (v_isShared_1887_ == 0)
{
v___x_1889_ = v___x_1886_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_a_1884_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
return v___x_1889_;
}
}
}
}
else
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1899_; 
lean_dec(v_a_1867_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1892_ = lean_ctor_get(v___x_1870_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1870_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1894_ = v___x_1870_;
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1870_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_a_1892_);
v___x_1897_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
return v___x_1897_;
}
}
}
}
else
{
lean_object* v_a_1900_; lean_object* v___x_1902_; uint8_t v_isShared_1903_; uint8_t v_isSharedCheck_1907_; 
lean_dec(v_a_1867_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1900_ = lean_ctor_get(v___x_1868_, 0);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1868_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1902_ = v___x_1868_;
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
else
{
lean_inc(v_a_1900_);
lean_dec(v___x_1868_);
v___x_1902_ = lean_box(0);
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
v_resetjp_1901_:
{
lean_object* v___x_1905_; 
if (v_isShared_1903_ == 0)
{
v___x_1905_ = v___x_1902_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_a_1900_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
}
else
{
lean_object* v_a_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1915_; 
lean_dec(v_a_1865_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1908_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1915_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1910_ = v___x_1866_;
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_a_1908_);
lean_dec(v___x_1866_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1913_; 
if (v_isShared_1911_ == 0)
{
v___x_1913_ = v___x_1910_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_a_1908_);
v___x_1913_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
return v___x_1913_;
}
}
}
}
else
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1923_; 
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1916_ = lean_ctor_get(v___x_1864_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1864_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1918_ = v___x_1864_;
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1864_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
lean_object* v___x_1921_; 
if (v_isShared_1919_ == 0)
{
v___x_1921_ = v___x_1918_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1916_);
v___x_1921_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
return v___x_1921_;
}
}
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1931_; 
lean_dec(v_a_1861_);
lean_dec(v_a_1858_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1924_ = lean_ctor_get(v___x_1862_, 0);
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1931_ == 0)
{
v___x_1926_ = v___x_1862_;
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_a_1924_);
lean_dec(v___x_1862_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_a_1924_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
}
else
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
lean_dec(v_a_1858_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1932_ = lean_ctor_get(v___x_1860_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1860_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1860_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_a_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
}
else
{
lean_object* v_a_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1947_; 
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1940_ = lean_ctor_get(v___x_1857_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1857_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1942_ = v___x_1857_;
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_a_1940_);
lean_dec(v___x_1857_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1945_; 
if (v_isShared_1943_ == 0)
{
v___x_1945_ = v___x_1942_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_a_1940_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1948_; uint8_t v___x_1949_; 
lean_dec_ref(v___x_1786_);
lean_dec_ref(v_e_1577_);
v___x_1948_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_1949_ = l_Lean_Expr_isConstOf(v_arg_1785_, v___x_1948_);
if (v___x_1949_ == 0)
{
uint8_t v___x_1950_; 
v___x_1950_ = l_Lean_Expr_isProp(v_arg_1785_);
lean_dec_ref(v_arg_1785_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; lean_object* v___x_1952_; 
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v___x_1951_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1951_, 0, v___x_1950_);
lean_ctor_set_uint8(v___x_1951_, 1, v___x_1950_);
v___x_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
return v___x_1952_;
}
else
{
lean_object* v___x_1953_; 
lean_inc_ref(v_arg_1735_);
lean_inc_ref(v_arg_1780_);
v___x_1953_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1780_, v_arg_1735_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1953_) == 0)
{
lean_object* v_a_1954_; lean_object* v___x_1955_; 
v_a_1954_ = lean_ctor_get(v___x_1953_, 0);
lean_inc(v_a_1954_);
lean_dec_ref_known(v___x_1953_, 1);
lean_inc_ref(v_arg_1780_);
lean_inc_ref(v_arg_1735_);
v___x_1955_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1735_, v_arg_1780_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v___x_1957_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v___x_1955_, 1);
v___x_1957_ = l_Lean_Meta_Sym_mkAndS(v_a_1954_, v_a_1956_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1968_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1960_ = v___x_1957_;
v_isShared_1961_ = v_isSharedCheck_1968_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_a_1958_);
lean_dec(v___x_1957_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1968_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
v___x_1962_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__18, &l_Lean_Meta_Sym_Simp_nnf___closed__18_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__18);
v___x_1963_ = l_Lean_mkAppB(v___x_1962_, v_arg_1780_, v_arg_1735_);
v___x_1964_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1964_, 0, v_a_1958_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
lean_ctor_set_uint8(v___x_1964_, sizeof(void*)*2, v___x_1949_);
lean_ctor_set_uint8(v___x_1964_, sizeof(void*)*2 + 1, v___x_1949_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 0, v___x_1964_);
v___x_1966_ = v___x_1960_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1964_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
else
{
lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1976_; 
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1969_ = lean_ctor_get(v___x_1957_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1971_ = v___x_1957_;
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_dec(v___x_1957_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1974_; 
if (v_isShared_1972_ == 0)
{
v___x_1974_ = v___x_1971_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v_a_1969_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
return v___x_1974_;
}
}
}
}
else
{
lean_object* v_a_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_1984_; 
lean_dec(v_a_1954_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1977_ = lean_ctor_get(v___x_1955_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1979_ = v___x_1955_;
v_isShared_1980_ = v_isSharedCheck_1984_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_a_1977_);
lean_dec(v___x_1955_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_1984_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v___x_1982_; 
if (v_isShared_1980_ == 0)
{
v___x_1982_ = v___x_1979_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v_a_1977_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
return v___x_1982_;
}
}
}
}
else
{
lean_object* v_a_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1992_; 
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_1985_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1992_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1992_ == 0)
{
v___x_1987_ = v___x_1953_;
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_a_1985_);
lean_dec(v___x_1953_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_a_1985_);
v___x_1990_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
return v___x_1990_;
}
}
}
}
}
else
{
lean_object* v___x_1993_; 
lean_dec_ref(v_arg_1785_);
v___x_1993_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq(v_arg_1780_, v_arg_1735_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
return v___x_1993_;
}
}
}
}
else
{
lean_object* v___x_1994_; 
lean_dec_ref(v___x_1781_);
lean_dec_ref(v_e_1577_);
lean_inc_ref(v_arg_1735_);
lean_inc_ref(v_arg_1780_);
v___x_1994_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1780_, v_arg_1735_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1994_) == 0)
{
lean_object* v_a_1995_; lean_object* v___x_1996_; 
v_a_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc(v_a_1995_);
lean_dec_ref_known(v___x_1994_, 1);
lean_inc_ref(v_arg_1780_);
lean_inc_ref(v_arg_1735_);
v___x_1996_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkArrowS(v_arg_1735_, v_arg_1780_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1996_) == 0)
{
lean_object* v_a_1997_; lean_object* v___x_1998_; 
v_a_1997_ = lean_ctor_get(v___x_1996_, 0);
lean_inc(v_a_1997_);
lean_dec_ref_known(v___x_1996_, 1);
v___x_1998_ = l_Lean_Meta_Sym_mkAndS(v_a_1995_, v_a_1997_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_1998_) == 0)
{
lean_object* v_a_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2009_; 
v_a_1999_ = lean_ctor_get(v___x_1998_, 0);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1998_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2001_ = v___x_1998_;
v_isShared_2002_ = v_isSharedCheck_2009_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_a_1999_);
lean_dec(v___x_1998_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2009_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2003_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__21, &l_Lean_Meta_Sym_Simp_nnf___closed__21_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__21);
v___x_2004_ = l_Lean_mkAppB(v___x_2003_, v_arg_1780_, v_arg_1735_);
v___x_2005_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2005_, 0, v_a_1999_);
lean_ctor_set(v___x_2005_, 1, v___x_2004_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*2, v___x_1778_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*2 + 1, v___x_1778_);
if (v_isShared_2002_ == 0)
{
lean_ctor_set(v___x_2001_, 0, v___x_2005_);
v___x_2007_ = v___x_2001_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v___x_2005_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
return v___x_2007_;
}
}
}
else
{
lean_object* v_a_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2017_; 
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_2010_ = lean_ctor_get(v___x_1998_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v___x_1998_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2012_ = v___x_1998_;
v_isShared_2013_ = v_isSharedCheck_2017_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_1998_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2017_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2015_; 
if (v_isShared_2013_ == 0)
{
v___x_2015_ = v___x_2012_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_a_2010_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
}
}
else
{
lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2025_; 
lean_dec(v_a_1995_);
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_2018_ = lean_ctor_get(v___x_1996_, 0);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_1996_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2020_ = v___x_1996_;
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v___x_1996_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_a_2018_);
v___x_2023_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
return v___x_2023_;
}
}
}
}
else
{
lean_object* v_a_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2033_; 
lean_dec_ref(v_arg_1780_);
lean_dec_ref(v_arg_1735_);
v_a_2026_ = lean_ctor_get(v___x_1994_, 0);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_1994_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2028_ = v___x_1994_;
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_a_2026_);
lean_dec(v___x_1994_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2031_; 
if (v_isShared_2029_ == 0)
{
v___x_2031_ = v___x_2028_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_a_2026_);
v___x_2031_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
return v___x_2031_;
}
}
}
}
}
}
else
{
lean_object* v___x_2034_; 
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_e_1577_);
lean_inc_ref(v_arg_1735_);
v___x_2034_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_1735_, v_a_1584_);
if (lean_obj_tag(v___x_2034_) == 0)
{
lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2345_; 
v_a_2035_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2037_ = v___x_2034_;
v_isShared_2038_ = v_isSharedCheck_2345_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_dec(v___x_2034_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2345_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2039_ = l_Lean_Expr_cleanupAnnotations(v_a_2035_);
lean_dec(v_a_2035_);
v___x_2040_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__23));
v___x_2041_ = l_Lean_Expr_isConstOf(v___x_2039_, v___x_2040_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__25));
v___x_2043_ = l_Lean_Expr_isConstOf(v___x_2039_, v___x_2042_);
if (v___x_2043_ == 0)
{
uint8_t v___x_2044_; 
v___x_2044_ = l_Lean_Expr_isApp(v___x_2039_);
if (v___x_2044_ == 0)
{
lean_dec_ref(v___x_2039_);
lean_del_object(v___x_2037_);
v___y_1737_ = v_a_1578_;
v___y_1738_ = v_a_1579_;
v___y_1739_ = v_a_1580_;
v___y_1740_ = v_a_1581_;
v___y_1741_ = v_a_1582_;
v___y_1742_ = v_a_1583_;
v___y_1743_ = v_a_1584_;
v___y_1744_ = v_a_1585_;
v___y_1745_ = v_a_1586_;
goto v___jp_1736_;
}
else
{
lean_object* v_arg_2045_; lean_object* v___x_2046_; uint8_t v___x_2047_; 
v_arg_2045_ = lean_ctor_get(v___x_2039_, 1);
lean_inc_ref(v_arg_2045_);
v___x_2046_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2039_);
lean_dec_ref(v___x_2039_);
v___x_2047_ = l_Lean_Expr_isConstOf(v___x_2046_, v___x_1777_);
if (v___x_2047_ == 0)
{
uint8_t v___x_2048_; 
v___x_2048_ = l_Lean_Expr_isApp(v___x_2046_);
if (v___x_2048_ == 0)
{
lean_dec_ref(v___x_2046_);
lean_dec_ref(v_arg_2045_);
lean_del_object(v___x_2037_);
v___y_1737_ = v_a_1578_;
v___y_1738_ = v_a_1579_;
v___y_1739_ = v_a_1580_;
v___y_1740_ = v_a_1581_;
v___y_1741_ = v_a_1582_;
v___y_1742_ = v_a_1583_;
v___y_1743_ = v_a_1584_;
v___y_1744_ = v_a_1585_;
v___y_1745_ = v_a_1586_;
goto v___jp_1736_;
}
else
{
lean_object* v_arg_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; uint8_t v___x_2052_; 
v_arg_2049_ = lean_ctor_get(v___x_2046_, 1);
lean_inc_ref(v_arg_2049_);
v___x_2050_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2046_);
lean_dec_ref(v___x_2046_);
v___x_2051_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__27));
v___x_2052_ = l_Lean_Expr_isConstOf(v___x_2050_, v___x_2051_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2053_; uint8_t v___x_2054_; 
v___x_2053_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__29));
v___x_2054_ = l_Lean_Expr_isConstOf(v___x_2050_, v___x_2053_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__31));
v___x_2056_ = l_Lean_Expr_isConstOf(v___x_2050_, v___x_2055_);
if (v___x_2056_ == 0)
{
uint8_t v___x_2057_; 
v___x_2057_ = l_Lean_Expr_isApp(v___x_2050_);
if (v___x_2057_ == 0)
{
lean_dec_ref(v___x_2050_);
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
lean_del_object(v___x_2037_);
v___y_1737_ = v_a_1578_;
v___y_1738_ = v_a_1579_;
v___y_1739_ = v_a_1580_;
v___y_1740_ = v_a_1581_;
v___y_1741_ = v_a_1582_;
v___y_1742_ = v_a_1583_;
v___y_1743_ = v_a_1584_;
v___y_1744_ = v_a_1585_;
v___y_1745_ = v_a_1586_;
goto v___jp_1736_;
}
else
{
lean_object* v___x_2058_; lean_object* v___x_2059_; uint8_t v___x_2060_; 
v___x_2058_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2050_);
v___x_2059_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__1));
v___x_2060_ = l_Lean_Expr_isConstOf(v___x_2058_, v___x_2059_);
lean_dec_ref(v___x_2058_);
if (v___x_2060_ == 0)
{
lean_dec_ref(v___x_2050_);
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
lean_del_object(v___x_2037_);
v___y_1737_ = v_a_1578_;
v___y_1738_ = v_a_1579_;
v___y_1739_ = v_a_1580_;
v___y_1740_ = v_a_1581_;
v___y_1741_ = v_a_1582_;
v___y_1742_ = v_a_1583_;
v___y_1743_ = v_a_1584_;
v___y_1744_ = v_a_1585_;
v___y_1745_ = v_a_1586_;
goto v___jp_1736_;
}
else
{
lean_object* v_arg_2061_; lean_object* v___x_2062_; uint8_t v___x_2063_; 
lean_del_object(v___x_1731_);
v_arg_2061_ = lean_ctor_get(v___x_2050_, 1);
lean_inc_ref(v_arg_2061_);
lean_dec_ref(v___x_2050_);
v___x_2062_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS___closed__4));
v___x_2063_ = l_Lean_Expr_isConstOf(v_arg_2061_, v___x_2062_);
lean_dec_ref(v_arg_2061_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2066_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
lean_dec_ref(v_arg_1735_);
v___x_2064_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2064_, 0, v___x_2063_);
lean_ctor_set_uint8(v___x_2064_, 1, v___x_2063_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v___x_2064_);
v___x_2066_ = v___x_2037_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v___x_2064_);
v___x_2066_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
return v___x_2066_;
}
}
else
{
lean_object* v___x_2068_; 
v___x_2068_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_arg_2045_);
if (lean_obj_tag(v___x_2068_) == 0)
{
lean_object* v___x_2069_; 
v___x_2069_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolLit_x3f(v_arg_2049_);
if (lean_obj_tag(v___x_2069_) == 0)
{
lean_object* v___x_2070_; lean_object* v___x_2072_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
lean_dec_ref(v_arg_1735_);
v___x_2070_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2070_, 0, v___x_2056_);
lean_ctor_set_uint8(v___x_2070_, 1, v___x_2056_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v___x_2070_);
v___x_2072_ = v___x_2037_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2070_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
return v___x_2072_;
}
}
else
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
lean_dec_ref_known(v___x_2069_, 1);
lean_del_object(v___x_2037_);
lean_inc_ref(v_arg_2045_);
lean_inc_ref(v_arg_2049_);
v___x_2074_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEqComm(v_arg_2049_, v_arg_2045_);
v___x_2075_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkEqS(v_arg_2045_, v_arg_2049_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2075_) == 0)
{
lean_object* v_a_2076_; lean_object* v___x_2077_; 
v_a_2076_ = lean_ctor_get(v___x_2075_, 0);
lean_inc_n(v_a_2076_, 2);
lean_dec_ref_known(v___x_2075_, 1);
v___x_2077_ = l_Lean_Meta_Sym_mkNotS(v_a_2076_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2077_) == 0)
{
lean_object* v_a_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2090_; 
v_a_2078_ = lean_ctor_get(v___x_2077_, 0);
v_isSharedCheck_2090_ = !lean_is_exclusive(v___x_2077_);
if (v_isSharedCheck_2090_ == 0)
{
v___x_2080_ = v___x_2077_;
v_isShared_2081_ = v_isSharedCheck_2090_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_a_2078_);
lean_dec(v___x_2077_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2090_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2088_; 
v___x_2082_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__35, &l_Lean_Meta_Sym_Simp_nnf___closed__35_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__35);
v___x_2083_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__37, &l_Lean_Meta_Sym_Simp_nnf___closed__37_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__37);
v___x_2084_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__38, &l_Lean_Meta_Sym_Simp_nnf___closed__38_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__38);
v___x_2085_ = l_Lean_mkApp6(v___x_2082_, v___x_2083_, v___x_2083_, v_arg_1735_, v_a_2076_, v___x_2084_, v___x_2074_);
v___x_2086_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2086_, 0, v_a_2078_);
lean_ctor_set(v___x_2086_, 1, v___x_2085_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*2, v___x_2056_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*2 + 1, v___x_2056_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v___x_2086_);
v___x_2088_ = v___x_2080_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v___x_2086_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
return v___x_2088_;
}
}
}
else
{
lean_object* v_a_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2098_; 
lean_dec(v_a_2076_);
lean_dec_ref(v___x_2074_);
lean_dec_ref(v_arg_1735_);
v_a_2091_ = lean_ctor_get(v___x_2077_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_2077_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2093_ = v___x_2077_;
v_isShared_2094_ = v_isSharedCheck_2098_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_a_2091_);
lean_dec(v___x_2077_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2098_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v___x_2096_; 
if (v_isShared_2094_ == 0)
{
v___x_2096_ = v___x_2093_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_a_2091_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
else
{
lean_object* v_a_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2106_; 
lean_dec_ref(v___x_2074_);
lean_dec_ref(v_arg_1735_);
v_a_2099_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2101_ = v___x_2075_;
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_a_2099_);
lean_dec(v___x_2075_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2102_ == 0)
{
v___x_2104_ = v___x_2101_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_a_2099_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
}
}
else
{
lean_object* v_val_2107_; uint8_t v___x_2108_; 
lean_dec_ref(v_arg_2045_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
v_val_2107_ = lean_ctor_get(v___x_2068_, 0);
lean_inc(v_val_2107_);
lean_dec_ref_known(v___x_2068_, 1);
v___x_2108_ = lean_unbox(v_val_2107_);
if (v___x_2108_ == 0)
{
lean_object* v___x_2109_; 
lean_inc_ref(v_arg_2049_);
v___x_2109_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_2049_, v___x_2060_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2122_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2112_ = v___x_2109_;
v_isShared_2113_ = v_isSharedCheck_2122_;
goto v_resetjp_2111_;
}
else
{
lean_inc(v_a_2110_);
lean_dec(v___x_2109_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2122_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; uint8_t v___x_2117_; uint8_t v___x_2118_; lean_object* v___x_2120_; 
v___x_2114_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__41, &l_Lean_Meta_Sym_Simp_nnf___closed__41_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__41);
v___x_2115_ = l_Lean_Expr_app___override(v___x_2114_, v_arg_2049_);
v___x_2116_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2116_, 0, v_a_2110_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v___x_2117_ = lean_unbox(v_val_2107_);
lean_ctor_set_uint8(v___x_2116_, sizeof(void*)*2, v___x_2117_);
v___x_2118_ = lean_unbox(v_val_2107_);
lean_dec(v_val_2107_);
lean_ctor_set_uint8(v___x_2116_, sizeof(void*)*2 + 1, v___x_2118_);
if (v_isShared_2113_ == 0)
{
lean_ctor_set(v___x_2112_, 0, v___x_2116_);
v___x_2120_ = v___x_2112_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2116_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
else
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2130_; 
lean_dec(v_val_2107_);
lean_dec_ref(v_arg_2049_);
v_a_2123_ = lean_ctor_get(v___x_2109_, 0);
v_isSharedCheck_2130_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2125_ = v___x_2109_;
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2109_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_a_2123_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
}
}
else
{
lean_object* v___x_2131_; 
lean_dec(v_val_2107_);
lean_inc_ref(v_arg_2049_);
v___x_2131_ = l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_mkBoolEqS(v_arg_2049_, v___x_2056_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2131_) == 0)
{
lean_object* v_a_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2142_; 
v_a_2132_ = lean_ctor_get(v___x_2131_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2131_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2134_ = v___x_2131_;
v_isShared_2135_ = v_isSharedCheck_2142_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_a_2132_);
lean_dec(v___x_2131_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2142_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2136_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__44, &l_Lean_Meta_Sym_Simp_nnf___closed__44_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__44);
v___x_2137_ = l_Lean_Expr_app___override(v___x_2136_, v_arg_2049_);
v___x_2138_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2138_, 0, v_a_2132_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
lean_ctor_set_uint8(v___x_2138_, sizeof(void*)*2, v___x_2056_);
lean_ctor_set_uint8(v___x_2138_, sizeof(void*)*2 + 1, v___x_2056_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 0, v___x_2138_);
v___x_2140_ = v___x_2134_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
return v___x_2140_;
}
}
}
else
{
lean_object* v_a_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2150_; 
lean_dec_ref(v_arg_2049_);
v_a_2143_ = lean_ctor_get(v___x_2131_, 0);
v_isSharedCheck_2150_ = !lean_is_exclusive(v___x_2131_);
if (v_isSharedCheck_2150_ == 0)
{
v___x_2145_ = v___x_2131_;
v_isShared_2146_ = v_isSharedCheck_2150_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_a_2143_);
lean_dec(v___x_2131_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2150_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v___x_2148_; 
if (v_isShared_2146_ == 0)
{
v___x_2148_ = v___x_2145_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_a_2143_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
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
lean_object* v___x_2151_; 
lean_dec_ref(v___x_2050_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
lean_inc_ref(v_arg_2049_);
v___x_2151_ = l_Lean_Meta_Sym_mkNotS(v_arg_2049_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2151_) == 0)
{
lean_object* v_a_2152_; lean_object* v___x_2153_; 
v_a_2152_ = lean_ctor_get(v___x_2151_, 0);
lean_inc(v_a_2152_);
lean_dec_ref_known(v___x_2151_, 1);
lean_inc_ref(v_arg_2045_);
v___x_2153_ = l_Lean_Meta_Sym_mkNotS(v_arg_2045_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2153_) == 0)
{
lean_object* v_a_2154_; lean_object* v___x_2155_; 
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
lean_inc(v_a_2154_);
lean_dec_ref_known(v___x_2153_, 1);
v___x_2155_ = l_Lean_Meta_Sym_mkOrS(v_a_2152_, v_a_2154_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2155_) == 0)
{
lean_object* v_a_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2166_; 
v_a_2156_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2166_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2158_ = v___x_2155_;
v_isShared_2159_ = v_isSharedCheck_2166_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_a_2156_);
lean_dec(v___x_2155_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2166_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2164_; 
v___x_2160_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__47, &l_Lean_Meta_Sym_Simp_nnf___closed__47_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__47);
v___x_2161_ = l_Lean_mkAppB(v___x_2160_, v_arg_2049_, v_arg_2045_);
v___x_2162_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2162_, 0, v_a_2156_);
lean_ctor_set(v___x_2162_, 1, v___x_2161_);
lean_ctor_set_uint8(v___x_2162_, sizeof(void*)*2, v___x_2054_);
lean_ctor_set_uint8(v___x_2162_, sizeof(void*)*2 + 1, v___x_2054_);
if (v_isShared_2159_ == 0)
{
lean_ctor_set(v___x_2158_, 0, v___x_2162_);
v___x_2164_ = v___x_2158_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
else
{
lean_object* v_a_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2174_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2167_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2174_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2174_ == 0)
{
v___x_2169_ = v___x_2155_;
v_isShared_2170_ = v_isSharedCheck_2174_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_a_2167_);
lean_dec(v___x_2155_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2174_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2172_; 
if (v_isShared_2170_ == 0)
{
v___x_2172_ = v___x_2169_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_a_2167_);
v___x_2172_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
return v___x_2172_;
}
}
}
}
else
{
lean_object* v_a_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2182_; 
lean_dec(v_a_2152_);
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2175_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2182_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2177_ = v___x_2153_;
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_a_2175_);
lean_dec(v___x_2153_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2180_; 
if (v_isShared_2178_ == 0)
{
v___x_2180_ = v___x_2177_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_a_2175_);
v___x_2180_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
return v___x_2180_;
}
}
}
}
else
{
lean_object* v_a_2183_; lean_object* v___x_2185_; uint8_t v_isShared_2186_; uint8_t v_isSharedCheck_2190_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2183_ = lean_ctor_get(v___x_2151_, 0);
v_isSharedCheck_2190_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2185_ = v___x_2151_;
v_isShared_2186_ = v_isSharedCheck_2190_;
goto v_resetjp_2184_;
}
else
{
lean_inc(v_a_2183_);
lean_dec(v___x_2151_);
v___x_2185_ = lean_box(0);
v_isShared_2186_ = v_isSharedCheck_2190_;
goto v_resetjp_2184_;
}
v_resetjp_2184_:
{
lean_object* v___x_2188_; 
if (v_isShared_2186_ == 0)
{
v___x_2188_ = v___x_2185_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_a_2183_);
v___x_2188_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
return v___x_2188_;
}
}
}
}
}
else
{
lean_object* v___x_2191_; 
lean_dec_ref(v___x_2050_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
lean_inc_ref(v_arg_2049_);
v___x_2191_ = l_Lean_Meta_Sym_mkNotS(v_arg_2049_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2191_) == 0)
{
lean_object* v_a_2192_; lean_object* v___x_2193_; 
v_a_2192_ = lean_ctor_get(v___x_2191_, 0);
lean_inc(v_a_2192_);
lean_dec_ref_known(v___x_2191_, 1);
lean_inc_ref(v_arg_2045_);
v___x_2193_ = l_Lean_Meta_Sym_mkNotS(v_arg_2045_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2193_) == 0)
{
lean_object* v_a_2194_; lean_object* v___x_2195_; 
v_a_2194_ = lean_ctor_get(v___x_2193_, 0);
lean_inc(v_a_2194_);
lean_dec_ref_known(v___x_2193_, 1);
v___x_2195_ = l_Lean_Meta_Sym_mkAndS(v_a_2192_, v_a_2194_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2195_) == 0)
{
lean_object* v_a_2196_; lean_object* v___x_2198_; uint8_t v_isShared_2199_; uint8_t v_isSharedCheck_2206_; 
v_a_2196_ = lean_ctor_get(v___x_2195_, 0);
v_isSharedCheck_2206_ = !lean_is_exclusive(v___x_2195_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2198_ = v___x_2195_;
v_isShared_2199_ = v_isSharedCheck_2206_;
goto v_resetjp_2197_;
}
else
{
lean_inc(v_a_2196_);
lean_dec(v___x_2195_);
v___x_2198_ = lean_box(0);
v_isShared_2199_ = v_isSharedCheck_2206_;
goto v_resetjp_2197_;
}
v_resetjp_2197_:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2200_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__50, &l_Lean_Meta_Sym_Simp_nnf___closed__50_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__50);
v___x_2201_ = l_Lean_mkAppB(v___x_2200_, v_arg_2049_, v_arg_2045_);
v___x_2202_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2202_, 0, v_a_2196_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
lean_ctor_set_uint8(v___x_2202_, sizeof(void*)*2, v___x_2052_);
lean_ctor_set_uint8(v___x_2202_, sizeof(void*)*2 + 1, v___x_2052_);
if (v_isShared_2199_ == 0)
{
lean_ctor_set(v___x_2198_, 0, v___x_2202_);
v___x_2204_ = v___x_2198_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2202_);
v___x_2204_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
return v___x_2204_;
}
}
}
else
{
lean_object* v_a_2207_; lean_object* v___x_2209_; uint8_t v_isShared_2210_; uint8_t v_isSharedCheck_2214_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2207_ = lean_ctor_get(v___x_2195_, 0);
v_isSharedCheck_2214_ = !lean_is_exclusive(v___x_2195_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2209_ = v___x_2195_;
v_isShared_2210_ = v_isSharedCheck_2214_;
goto v_resetjp_2208_;
}
else
{
lean_inc(v_a_2207_);
lean_dec(v___x_2195_);
v___x_2209_ = lean_box(0);
v_isShared_2210_ = v_isSharedCheck_2214_;
goto v_resetjp_2208_;
}
v_resetjp_2208_:
{
lean_object* v___x_2212_; 
if (v_isShared_2210_ == 0)
{
v___x_2212_ = v___x_2209_;
goto v_reusejp_2211_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_a_2207_);
v___x_2212_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2211_;
}
v_reusejp_2211_:
{
return v___x_2212_;
}
}
}
}
else
{
lean_object* v_a_2215_; lean_object* v___x_2217_; uint8_t v_isShared_2218_; uint8_t v_isSharedCheck_2222_; 
lean_dec(v_a_2192_);
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2215_ = lean_ctor_get(v___x_2193_, 0);
v_isSharedCheck_2222_ = !lean_is_exclusive(v___x_2193_);
if (v_isSharedCheck_2222_ == 0)
{
v___x_2217_ = v___x_2193_;
v_isShared_2218_ = v_isSharedCheck_2222_;
goto v_resetjp_2216_;
}
else
{
lean_inc(v_a_2215_);
lean_dec(v___x_2193_);
v___x_2217_ = lean_box(0);
v_isShared_2218_ = v_isSharedCheck_2222_;
goto v_resetjp_2216_;
}
v_resetjp_2216_:
{
lean_object* v___x_2220_; 
if (v_isShared_2218_ == 0)
{
v___x_2220_ = v___x_2217_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2221_; 
v_reuseFailAlloc_2221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2221_, 0, v_a_2215_);
v___x_2220_ = v_reuseFailAlloc_2221_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
return v___x_2220_;
}
}
}
}
else
{
lean_object* v_a_2223_; lean_object* v___x_2225_; uint8_t v_isShared_2226_; uint8_t v_isSharedCheck_2230_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2223_ = lean_ctor_get(v___x_2191_, 0);
v_isSharedCheck_2230_ = !lean_is_exclusive(v___x_2191_);
if (v_isSharedCheck_2230_ == 0)
{
v___x_2225_ = v___x_2191_;
v_isShared_2226_ = v_isSharedCheck_2230_;
goto v_resetjp_2224_;
}
else
{
lean_inc(v_a_2223_);
lean_dec(v___x_2191_);
v___x_2225_ = lean_box(0);
v_isShared_2226_ = v_isSharedCheck_2230_;
goto v_resetjp_2224_;
}
v_resetjp_2224_:
{
lean_object* v___x_2228_; 
if (v_isShared_2226_ == 0)
{
v___x_2228_ = v___x_2225_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v_a_2223_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
}
}
else
{
lean_object* v___x_2231_; lean_object* v___x_2232_; 
lean_dec_ref(v___x_2050_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_Simp_nnf_spec__3___redArg(v___x_2231_, v_a_1582_);
if (lean_obj_tag(v___x_2232_) == 0)
{
lean_object* v_a_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v_a_2233_ = lean_ctor_get(v___x_2232_, 0);
lean_inc(v_a_2233_);
lean_dec_ref_known(v___x_2232_, 1);
v___x_2234_ = lean_unsigned_to_nat(1u);
v___x_2235_ = lean_mk_empty_array_with_capacity(v___x_2234_);
v___x_2236_ = lean_array_push(v___x_2235_, v_a_2233_);
lean_inc_ref(v_arg_2045_);
v___x_2237_ = l_Lean_Meta_Sym_betaS(v_arg_2045_, v___x_2236_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2237_) == 0)
{
lean_object* v_a_2238_; lean_object* v___x_2239_; 
v_a_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_a_2238_);
lean_dec_ref_known(v___x_2237_, 1);
v___x_2239_ = l_Lean_Meta_Sym_mkNotS(v_a_2238_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2239_) == 0)
{
lean_object* v_a_2240_; lean_object* v___x_2241_; uint8_t v___x_2242_; lean_object* v___x_2243_; 
v_a_2240_ = lean_ctor_get(v___x_2239_, 0);
lean_inc(v_a_2240_);
lean_dec_ref_known(v___x_2239_, 1);
v___x_2241_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__52));
v___x_2242_ = 0;
lean_inc_ref(v_arg_2049_);
v___x_2243_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_nnf_spec__4___redArg(v___x_2241_, v___x_2242_, v_arg_2049_, v_a_2240_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2243_) == 0)
{
lean_object* v_a_2244_; lean_object* v___x_2245_; 
v_a_2244_ = lean_ctor_get(v___x_2243_, 0);
lean_inc(v_a_2244_);
lean_dec_ref_known(v___x_2243_, 1);
lean_inc_ref(v_arg_2049_);
v___x_2245_ = l_Lean_Meta_Sym_getLevel___redArg(v_arg_2049_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
if (lean_obj_tag(v___x_2245_) == 0)
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2259_; 
v_a_2246_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2248_ = v___x_2245_;
v_isShared_2249_ = v_isSharedCheck_2259_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v___x_2245_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2259_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2257_; 
v___x_2250_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__54));
v___x_2251_ = lean_box(0);
v___x_2252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2252_, 0, v_a_2246_);
lean_ctor_set(v___x_2252_, 1, v___x_2251_);
v___x_2253_ = l_Lean_mkConst(v___x_2250_, v___x_2252_);
v___x_2254_ = l_Lean_mkAppB(v___x_2253_, v_arg_2049_, v_arg_2045_);
v___x_2255_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2255_, 0, v_a_2244_);
lean_ctor_set(v___x_2255_, 1, v___x_2254_);
lean_ctor_set_uint8(v___x_2255_, sizeof(void*)*2, v___x_2047_);
lean_ctor_set_uint8(v___x_2255_, sizeof(void*)*2 + 1, v___x_2047_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v___x_2255_);
v___x_2257_ = v___x_2248_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v___x_2255_);
v___x_2257_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
return v___x_2257_;
}
}
}
else
{
lean_object* v_a_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2267_; 
lean_dec(v_a_2244_);
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2260_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2262_ = v___x_2245_;
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_a_2260_);
lean_dec(v___x_2245_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v___x_2265_; 
if (v_isShared_2263_ == 0)
{
v___x_2265_ = v___x_2262_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_a_2260_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
else
{
lean_object* v_a_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2275_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2268_ = lean_ctor_get(v___x_2243_, 0);
v_isSharedCheck_2275_ = !lean_is_exclusive(v___x_2243_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2270_ = v___x_2243_;
v_isShared_2271_ = v_isSharedCheck_2275_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_a_2268_);
lean_dec(v___x_2243_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2275_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
lean_object* v___x_2273_; 
if (v_isShared_2271_ == 0)
{
v___x_2273_ = v___x_2270_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_a_2268_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
else
{
lean_object* v_a_2276_; lean_object* v___x_2278_; uint8_t v_isShared_2279_; uint8_t v_isSharedCheck_2283_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2276_ = lean_ctor_get(v___x_2239_, 0);
v_isSharedCheck_2283_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2283_ == 0)
{
v___x_2278_ = v___x_2239_;
v_isShared_2279_ = v_isSharedCheck_2283_;
goto v_resetjp_2277_;
}
else
{
lean_inc(v_a_2276_);
lean_dec(v___x_2239_);
v___x_2278_ = lean_box(0);
v_isShared_2279_ = v_isSharedCheck_2283_;
goto v_resetjp_2277_;
}
v_resetjp_2277_:
{
lean_object* v___x_2281_; 
if (v_isShared_2279_ == 0)
{
v___x_2281_ = v___x_2278_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v_a_2276_);
v___x_2281_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
return v___x_2281_;
}
}
}
}
else
{
lean_object* v_a_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2291_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2284_ = lean_ctor_get(v___x_2237_, 0);
v_isSharedCheck_2291_ = !lean_is_exclusive(v___x_2237_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2286_ = v___x_2237_;
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_a_2284_);
lean_dec(v___x_2237_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2289_; 
if (v_isShared_2287_ == 0)
{
v___x_2289_ = v___x_2286_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_a_2284_);
v___x_2289_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
return v___x_2289_;
}
}
}
}
else
{
lean_object* v_a_2292_; lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2299_; 
lean_dec_ref(v_arg_2049_);
lean_dec_ref(v_arg_2045_);
v_a_2292_ = lean_ctor_get(v___x_2232_, 0);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___x_2232_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2294_ = v___x_2232_;
v_isShared_2295_ = v_isSharedCheck_2299_;
goto v_resetjp_2293_;
}
else
{
lean_inc(v_a_2292_);
lean_dec(v___x_2232_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2299_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v___x_2297_; 
if (v_isShared_2295_ == 0)
{
v___x_2297_ = v___x_2294_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v_a_2292_);
v___x_2297_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
return v___x_2297_;
}
}
}
}
}
}
else
{
lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2304_; 
lean_dec_ref(v___x_2046_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
v___x_2300_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__57, &l_Lean_Meta_Sym_Simp_nnf___closed__57_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__57);
lean_inc_ref(v_arg_2045_);
v___x_2301_ = l_Lean_Expr_app___override(v___x_2300_, v_arg_2045_);
v___x_2302_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2302_, 0, v_arg_2045_);
lean_ctor_set(v___x_2302_, 1, v___x_2301_);
lean_ctor_set_uint8(v___x_2302_, sizeof(void*)*2, v___x_2043_);
lean_ctor_set_uint8(v___x_2302_, sizeof(void*)*2 + 1, v___x_2043_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v___x_2302_);
v___x_2304_ = v___x_2037_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v___x_2302_);
v___x_2304_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
return v___x_2304_;
}
}
}
}
else
{
lean_object* v___x_2306_; 
lean_dec_ref(v___x_2039_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
v___x_2306_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_1581_);
if (lean_obj_tag(v___x_2306_) == 0)
{
lean_object* v_a_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2316_; 
v_a_2307_ = lean_ctor_get(v___x_2306_, 0);
v_isSharedCheck_2316_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2316_ == 0)
{
v___x_2309_ = v___x_2306_;
v_isShared_2310_ = v_isSharedCheck_2316_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_a_2307_);
lean_dec(v___x_2306_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2316_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2314_; 
v___x_2311_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__60, &l_Lean_Meta_Sym_Simp_nnf___closed__60_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__60);
v___x_2312_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2312_, 0, v_a_2307_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
lean_ctor_set_uint8(v___x_2312_, sizeof(void*)*2, v___x_2041_);
lean_ctor_set_uint8(v___x_2312_, sizeof(void*)*2 + 1, v___x_2041_);
if (v_isShared_2310_ == 0)
{
lean_ctor_set(v___x_2309_, 0, v___x_2312_);
v___x_2314_ = v___x_2309_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v___x_2312_);
v___x_2314_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
return v___x_2314_;
}
}
}
else
{
lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2324_; 
v_a_2317_ = lean_ctor_get(v___x_2306_, 0);
v_isSharedCheck_2324_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2319_ = v___x_2306_;
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_dec(v___x_2306_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2322_; 
if (v_isShared_2320_ == 0)
{
v___x_2322_ = v___x_2319_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_a_2317_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
}
else
{
lean_object* v___x_2325_; 
lean_dec_ref(v___x_2039_);
lean_del_object(v___x_2037_);
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
v___x_2325_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_1581_);
if (lean_obj_tag(v___x_2325_) == 0)
{
lean_object* v_a_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2336_; 
v_a_2326_ = lean_ctor_get(v___x_2325_, 0);
v_isSharedCheck_2336_ = !lean_is_exclusive(v___x_2325_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2328_ = v___x_2325_;
v_isShared_2329_ = v_isSharedCheck_2336_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_a_2326_);
lean_dec(v___x_2325_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2336_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2330_; uint8_t v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2330_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__63, &l_Lean_Meta_Sym_Simp_nnf___closed__63_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__63);
v___x_2331_ = 0;
v___x_2332_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2332_, 0, v_a_2326_);
lean_ctor_set(v___x_2332_, 1, v___x_2330_);
lean_ctor_set_uint8(v___x_2332_, sizeof(void*)*2, v___x_2331_);
lean_ctor_set_uint8(v___x_2332_, sizeof(void*)*2 + 1, v___x_2331_);
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 0, v___x_2332_);
v___x_2334_ = v___x_2328_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
return v___x_2334_;
}
}
}
else
{
lean_object* v_a_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2344_; 
v_a_2337_ = lean_ctor_get(v___x_2325_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___x_2325_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2339_ = v___x_2325_;
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_a_2337_);
lean_dec(v___x_2325_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2342_; 
if (v_isShared_2340_ == 0)
{
v___x_2342_ = v___x_2339_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_a_2337_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
}
}
}
else
{
lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2353_; 
lean_dec_ref(v_arg_1735_);
lean_del_object(v___x_1731_);
v_a_2346_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2348_ = v___x_2034_;
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_dec(v___x_2034_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_a_2346_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
v___jp_1736_:
{
if (lean_obj_tag(v_arg_1735_) == 7)
{
lean_object* v_binderName_1746_; lean_object* v_binderType_1747_; lean_object* v_body_1748_; uint8_t v_binderInfo_1749_; uint8_t v___x_1750_; 
lean_del_object(v___x_1731_);
v_binderName_1746_ = lean_ctor_get(v_arg_1735_, 0);
lean_inc(v_binderName_1746_);
v_binderType_1747_ = lean_ctor_get(v_arg_1735_, 1);
lean_inc_ref(v_binderType_1747_);
v_body_1748_ = lean_ctor_get(v_arg_1735_, 2);
lean_inc_ref(v_body_1748_);
v_binderInfo_1749_ = lean_ctor_get_uint8(v_arg_1735_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_arg_1735_, 3);
v___x_1750_ = l_Lean_Expr_hasLooseBVars(v_body_1748_);
if (v___x_1750_ == 0)
{
lean_object* v___x_1751_; 
lean_inc_ref(v_binderType_1747_);
v___x_1751_ = l_Lean_Meta_isProp(v_binderType_1747_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
if (lean_obj_tag(v___x_1751_) == 0)
{
lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1762_; 
v_a_1752_ = lean_ctor_get(v___x_1751_, 0);
v_isSharedCheck_1762_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1754_ = v___x_1751_;
v_isShared_1755_ = v_isSharedCheck_1762_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_dec(v___x_1751_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1762_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_unbox(v_a_1752_);
if (v___x_1756_ == 0)
{
uint8_t v___x_1757_; 
lean_del_object(v___x_1754_);
v___x_1757_ = lean_unbox(v_a_1752_);
lean_dec(v_a_1752_);
v___y_1660_ = v_body_1748_;
v___y_1661_ = v_binderType_1747_;
v___y_1662_ = v___y_1740_;
v___y_1663_ = v_binderInfo_1749_;
v___y_1664_ = v___y_1744_;
v___y_1665_ = v___y_1741_;
v___y_1666_ = v___y_1737_;
v___y_1667_ = v_binderName_1746_;
v___y_1668_ = v___y_1745_;
v___y_1669_ = v___y_1739_;
v___y_1670_ = v___y_1743_;
v___y_1671_ = v___y_1738_;
v___y_1672_ = v___y_1742_;
v_a_1673_ = v___x_1757_;
goto v___jp_1659_;
}
else
{
lean_object* v___x_1758_; lean_object* v___x_1760_; 
lean_dec(v_a_1752_);
lean_dec_ref(v_body_1748_);
lean_dec_ref(v_binderType_1747_);
lean_dec(v_binderName_1746_);
v___x_1758_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1758_, 0, v___x_1750_);
lean_ctor_set_uint8(v___x_1758_, 1, v___x_1750_);
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 0, v___x_1758_);
v___x_1760_ = v___x_1754_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
}
}
else
{
lean_object* v_a_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1770_; 
lean_dec_ref(v_body_1748_);
lean_dec_ref(v_binderType_1747_);
lean_dec(v_binderName_1746_);
v_a_1763_ = lean_ctor_get(v___x_1751_, 0);
v_isSharedCheck_1770_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1765_ = v___x_1751_;
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_a_1763_);
lean_dec(v___x_1751_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1768_; 
if (v_isShared_1766_ == 0)
{
v___x_1768_ = v___x_1765_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_a_1763_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
}
else
{
uint8_t v___x_1771_; 
v___x_1771_ = 0;
v___y_1660_ = v_body_1748_;
v___y_1661_ = v_binderType_1747_;
v___y_1662_ = v___y_1740_;
v___y_1663_ = v_binderInfo_1749_;
v___y_1664_ = v___y_1744_;
v___y_1665_ = v___y_1741_;
v___y_1666_ = v___y_1737_;
v___y_1667_ = v_binderName_1746_;
v___y_1668_ = v___y_1745_;
v___y_1669_ = v___y_1739_;
v___y_1670_ = v___y_1743_;
v___y_1671_ = v___y_1738_;
v___y_1672_ = v___y_1742_;
v_a_1673_ = v___x_1771_;
goto v___jp_1659_;
}
}
else
{
lean_object* v___x_1772_; lean_object* v___x_1774_; 
lean_dec_ref(v_arg_1735_);
v___x_1772_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 0, v___x_1772_);
v___x_1774_ = v___x_1731_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v___x_1772_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
}
}
else
{
lean_object* v_a_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2362_; 
lean_dec_ref(v_e_1577_);
v_a_2355_ = lean_ctor_get(v___x_1728_, 0);
v_isSharedCheck_2362_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_2362_ == 0)
{
v___x_2357_ = v___x_1728_;
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_a_2355_);
lean_dec(v___x_1728_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___x_2360_; 
if (v_isShared_2358_ == 0)
{
v___x_2360_ = v___x_2357_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_a_2355_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
v___jp_1588_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1590_, 0, v_a_1589_);
lean_ctor_set_uint8(v___x_1590_, 1, v_a_1589_);
v___x_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
return v___x_1591_;
}
v___jp_1592_:
{
if (lean_obj_tag(v_e_1577_) == 7)
{
lean_object* v_binderType_1599_; lean_object* v_body_1600_; uint8_t v___x_1601_; 
v_binderType_1599_ = lean_ctor_get(v_e_1577_, 1);
lean_inc_ref(v_binderType_1599_);
v_body_1600_ = lean_ctor_get(v_e_1577_, 2);
lean_inc_ref(v_body_1600_);
lean_dec_ref_known(v_e_1577_, 3);
v___x_1601_ = l_Lean_Expr_hasLooseBVars(v_body_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; 
lean_inc_ref(v_binderType_1599_);
v___x_1602_ = l_Lean_Meta_isProp(v_binderType_1599_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; uint8_t v___x_1604_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v___x_1604_ = lean_unbox(v_a_1603_);
if (v___x_1604_ == 0)
{
uint8_t v___x_1605_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v___x_1605_ = lean_unbox(v_a_1603_);
lean_dec(v_a_1603_);
v_a_1589_ = v___x_1605_;
goto v___jp_1588_;
}
else
{
lean_object* v___x_1606_; 
lean_dec(v_a_1603_);
lean_inc_ref(v_body_1600_);
v___x_1606_ = l_Lean_Meta_isProp(v_body_1600_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1606_) == 0)
{
lean_object* v_a_1607_; uint8_t v___x_1608_; 
v_a_1607_ = lean_ctor_get(v___x_1606_, 0);
lean_inc(v_a_1607_);
lean_dec_ref_known(v___x_1606_, 1);
v___x_1608_ = lean_unbox(v_a_1607_);
if (v___x_1608_ == 0)
{
uint8_t v___x_1609_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v___x_1609_ = lean_unbox(v_a_1607_);
lean_dec(v_a_1607_);
v_a_1589_ = v___x_1609_;
goto v___jp_1588_;
}
else
{
lean_object* v___x_1610_; 
lean_dec(v_a_1607_);
lean_inc_ref(v_binderType_1599_);
v___x_1610_ = l_Lean_Meta_Sym_mkNotS(v_binderType_1599_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1610_) == 0)
{
lean_object* v_a_1611_; lean_object* v___x_1612_; 
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_a_1611_);
lean_dec_ref_known(v___x_1610_, 1);
lean_inc_ref(v_body_1600_);
v___x_1612_ = l_Lean_Meta_Sym_mkOrS(v_a_1611_, v_body_1600_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1612_) == 0)
{
lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1623_; 
v_a_1613_ = lean_ctor_get(v___x_1612_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1615_ = v___x_1612_;
v_isShared_1616_ = v_isSharedCheck_1623_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_dec(v___x_1612_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1623_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
v___x_1617_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_nnf___closed__2, &l_Lean_Meta_Sym_Simp_nnf___closed__2_once, _init_l_Lean_Meta_Sym_Simp_nnf___closed__2);
v___x_1618_ = l_Lean_mkAppB(v___x_1617_, v_binderType_1599_, v_body_1600_);
v___x_1619_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1619_, 0, v_a_1613_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*2, v___x_1601_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*2 + 1, v___x_1601_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v___x_1619_);
v___x_1621_ = v___x_1615_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
else
{
lean_object* v_a_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1631_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v_a_1624_ = lean_ctor_get(v___x_1612_, 0);
v_isSharedCheck_1631_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1626_ = v___x_1612_;
v_isShared_1627_ = v_isSharedCheck_1631_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_a_1624_);
lean_dec(v___x_1612_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1631_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1629_; 
if (v_isShared_1627_ == 0)
{
v___x_1629_ = v___x_1626_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_a_1624_);
v___x_1629_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
return v___x_1629_;
}
}
}
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v_a_1632_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v___x_1610_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v___x_1610_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
}
else
{
lean_object* v_a_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1647_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v_a_1640_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1647_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1642_ = v___x_1606_;
v_isShared_1643_ = v_isSharedCheck_1647_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_a_1640_);
lean_dec(v___x_1606_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1647_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1645_; 
if (v_isShared_1643_ == 0)
{
v___x_1645_ = v___x_1642_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_a_1640_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
}
}
else
{
lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v_a_1648_ = lean_ctor_get(v___x_1602_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1650_ = v___x_1602_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1602_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1648_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
else
{
uint8_t v___x_1656_; 
lean_dec_ref(v_body_1600_);
lean_dec_ref(v_binderType_1599_);
v___x_1656_ = 0;
v_a_1589_ = v___x_1656_;
goto v___jp_1588_;
}
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; 
lean_dec_ref(v_e_1577_);
v___x_1657_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_NNF_0__Lean_Meta_Sym_Simp_nnf_boolEq___closed__0));
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
return v___x_1658_;
}
}
v___jp_1659_:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_inc_ref(v___y_1660_);
lean_inc_ref(v___y_1661_);
lean_inc(v___y_1667_);
v___x_1674_ = l_Lean_mkLambda(v___y_1667_, v___y_1663_, v___y_1661_, v___y_1660_);
v___x_1675_ = l_Lean_Meta_Sym_mkNotS(v___y_1660_, v___y_1662_, v___y_1665_, v___y_1672_, v___y_1670_, v___y_1664_, v___y_1668_);
if (lean_obj_tag(v___x_1675_) == 0)
{
lean_object* v_a_1676_; lean_object* v___x_1677_; 
v_a_1676_ = lean_ctor_get(v___x_1675_, 0);
lean_inc(v_a_1676_);
lean_dec_ref_known(v___x_1675_, 1);
lean_inc_ref(v___y_1661_);
v___x_1677_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_nnf_spec__0___redArg(v___y_1667_, v___y_1663_, v___y_1661_, v_a_1676_, v___y_1662_, v___y_1665_, v___y_1672_, v___y_1670_, v___y_1664_, v___y_1668_);
if (lean_obj_tag(v___x_1677_) == 0)
{
lean_object* v_a_1678_; lean_object* v___x_1679_; 
v_a_1678_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_a_1678_);
lean_dec_ref_known(v___x_1677_, 1);
lean_inc_ref(v___y_1661_);
v___x_1679_ = l_Lean_Meta_Sym_getLevel___redArg(v___y_1661_, v___y_1665_, v___y_1672_, v___y_1670_, v___y_1664_, v___y_1668_);
if (lean_obj_tag(v___x_1679_) == 0)
{
lean_object* v_a_1680_; lean_object* v___x_1681_; 
v_a_1680_ = lean_ctor_get(v___x_1679_, 0);
lean_inc_n(v_a_1680_, 2);
lean_dec_ref_known(v___x_1679_, 1);
lean_inc_ref(v___y_1661_);
v___x_1681_ = l_Lean_Meta_Sym_mkExistsS(v_a_1680_, v___y_1661_, v_a_1678_, v___y_1662_, v___y_1665_, v___y_1672_, v___y_1670_, v___y_1664_, v___y_1668_);
if (lean_obj_tag(v___x_1681_) == 0)
{
lean_object* v_a_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1695_; 
v_a_1682_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1695_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1684_ = v___x_1681_;
v_isShared_1685_ = v_isSharedCheck_1695_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_a_1682_);
lean_dec(v___x_1681_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1695_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1686_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_nnf___closed__5));
v___x_1687_ = lean_box(0);
v___x_1688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1688_, 0, v_a_1680_);
lean_ctor_set(v___x_1688_, 1, v___x_1687_);
v___x_1689_ = l_Lean_mkConst(v___x_1686_, v___x_1688_);
v___x_1690_ = l_Lean_mkAppB(v___x_1689_, v___y_1661_, v___x_1674_);
v___x_1691_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1691_, 0, v_a_1682_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
lean_ctor_set_uint8(v___x_1691_, sizeof(void*)*2, v_a_1673_);
lean_ctor_set_uint8(v___x_1691_, sizeof(void*)*2 + 1, v_a_1673_);
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 0, v___x_1691_);
v___x_1693_ = v___x_1684_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___x_1691_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1703_; 
lean_dec(v_a_1680_);
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___y_1661_);
v_a_1696_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1698_ = v___x_1681_;
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___x_1681_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_a_1696_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
else
{
lean_object* v_a_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1711_; 
lean_dec(v_a_1678_);
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___y_1661_);
v_a_1704_ = lean_ctor_get(v___x_1679_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1679_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1706_ = v___x_1679_;
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_a_1704_);
lean_dec(v___x_1679_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1711_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1709_; 
if (v_isShared_1707_ == 0)
{
v___x_1709_ = v___x_1706_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_a_1704_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
}
}
}
}
else
{
lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1719_; 
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___y_1661_);
v_a_1712_ = lean_ctor_get(v___x_1677_, 0);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1714_ = v___x_1677_;
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_dec(v___x_1677_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_a_1712_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
}
}
else
{
lean_object* v_a_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1727_; 
lean_dec_ref(v___x_1674_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1661_);
v_a_1720_ = lean_ctor_get(v___x_1675_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1722_ = v___x_1675_;
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_a_1720_);
lean_dec(v___x_1675_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1725_; 
if (v_isShared_1723_ == 0)
{
v___x_1725_ = v___x_1722_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_a_1720_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_nnf___boxed(lean_object* v_e_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_){
_start:
{
lean_object* v_res_2374_; 
v_res_2374_ = l_Lean_Meta_Sym_Simp_nnf(v_e_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_, v_a_2372_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
lean_dec(v_a_2370_);
lean_dec_ref(v_a_2369_);
lean_dec(v_a_2368_);
lean_dec_ref(v_a_2367_);
lean_dec(v_a_2366_);
lean_dec_ref(v_a_2365_);
lean_dec(v_a_2364_);
return v_res_2374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(lean_object* v_f_2375_, lean_object* v_a_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_){
_start:
{
lean_object* v___x_2387_; 
v___x_2387_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___redArg(v_f_2375_, v_a_2376_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_);
return v___x_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3___boxed(lean_object* v_f_2388_, lean_object* v_a_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Simp_nnf_spec__2_spec__3(v_f_2388_, v_a_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
lean_dec(v___y_2398_);
lean_dec_ref(v___y_2397_);
lean_dec(v___y_2396_);
lean_dec_ref(v___y_2395_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
return v_res_2400_;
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
