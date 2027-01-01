// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Prenex
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.Util import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.InferType import Lean.Meta.Sym.SynthInstance import Init.Sym.Lemmas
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
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(220, 149, 144, 59, 77, 93, 25, 217)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_minscope___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "forall_and_forall_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 13, 103, 95, 21, 122, 58, 227)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "and_forall_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__4_value),LEAN_SCALAR_PTR_LITERAL(36, 172, 61, 141, 8, 129, 196, 171)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "forall_and_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__6_value),LEAN_SCALAR_PTR_LITERAL(244, 166, 170, 16, 44, 93, 62, 234)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__9_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_minscope___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__11;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_const"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__12_value),LEAN_SCALAR_PTR_LITERAL(116, 91, 233, 165, 33, 177, 5, 191)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__13 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__13_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__14 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__14_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__15 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__15_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__16 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__16_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__17 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__17_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_or_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__18 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__18_value),LEAN_SCALAR_PTR_LITERAL(242, 206, 182, 190, 146, 92, 103, 33)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__19 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__19_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "or_forall_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__20 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__20_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__21_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__21_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__20_value),LEAN_SCALAR_PTR_LITERAL(122, 37, 30, 223, 229, 251, 153, 12)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__21 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__21_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__22 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__22_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__23 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__23_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "exists_or_exists_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__24 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__25_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__24_value),LEAN_SCALAR_PTR_LITERAL(224, 71, 207, 181, 43, 97, 114, 221)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__25 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__25_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "or_exists_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__26 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__26_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__27_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__27_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__26_value),LEAN_SCALAR_PTR_LITERAL(26, 6, 136, 197, 141, 230, 130, 72)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__27 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__27_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "exists_or_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__28 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__28_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__29_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__29_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__29_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__28_value),LEAN_SCALAR_PTR_LITERAL(157, 130, 6, 245, 143, 255, 150, 25)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__29 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__29_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "exists_and_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__30 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__31_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__30_value),LEAN_SCALAR_PTR_LITERAL(61, 88, 124, 21, 166, 60, 66, 142)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__31 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__31_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_minscope___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "and_exists_eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__32 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__32_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__33_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__33_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__1_value),LEAN_SCALAR_PTR_LITERAL(31, 147, 176, 82, 87, 65, 127, 52)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_minscope___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__33_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__32_value),LEAN_SCALAR_PTR_LITERAL(68, 181, 148, 151, 123, 45, 23, 181)}};
static const lean_object* l_Lean_Meta_Sym_Simp_minscope___closed__33 = (const lean_object*)&l_Lean_Meta_Sym_Simp_minscope___closed__33_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_minscope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullExists___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullExists(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(lean_object* v_declName_1_, lean_object* v_us_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_Lean_Expr_const___override(v_declName_1_, v_us_2_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_5_, v___y_3_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg___boxed(lean_object* v_declName_8_, lean_object* v_us_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v_declName_8_, v_us_9_, v___y_10_);
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
lean_dec(v___y_10_);
return v_res_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(lean_object* v_declName_13_, lean_object* v_us_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v_declName_13_, v_us_14_, v___y_16_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___boxed(lean_object* v_declName_24_, lean_object* v_us_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(v_declName_24_, v_us_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(lean_object* v_f_34_, lean_object* v_a_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___y_44_; lean_object* v___x_48_; uint8_t v_debug_49_; 
v___x_48_ = lean_st_ref_get(v___y_37_);
v_debug_49_ = lean_ctor_get_uint8(v___x_48_, sizeof(void*)*13);
lean_dec(v___x_48_);
if (v_debug_49_ == 0)
{
v___y_44_ = v___y_37_;
goto v___jp_43_;
}
else
{
lean_object* v___y_50_; uint8_t v___y_51_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_34_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
lean_object* v___y_52_; uint8_t v___y_53_; 
lean_dec(v___y_50_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
lean_dec(v___y_52_);
v___y_44_ = v___y_37_;
goto v___jp_43_;
}
else
{
uint8_t v_tag_54_; 
lean_dec_ref(v_a_35_);
lean_dec_ref(v_f_34_);
v_tag_54_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_54_};
return _res;
}
}
else
{
uint8_t v_tag_55_; 
lean_dec_ref(v_a_35_);
lean_dec_ref(v_f_34_);
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_50_, v_tag_55_};
return _res;
}
}
v___jp_43_:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Expr_app___override(v_f_34_, v_a_35_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_45_, v___y_44_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1___boxed(lean_object* v_f_56_, lean_object* v_a_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(v_f_56_, v_a_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(lean_object* v_00_u03b1_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v___y_77_; uint8_t v___y_78_; 
lean_inc_ref(v_00_u03b1_69_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_00_u03b1_69_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___y_82_; uint8_t v___y_83_; 
v___x_79_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1));
v___x_80_ = lean_box(0);
v___x_81_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_81_, 0, v___y_77_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v___x_79_, v___x_81_, v_a_71_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___y_84_; uint8_t v___y_85_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(v___y_82_, v_00_u03b1_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_84_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_);
}
else
{
uint8_t v_tag_88_; 
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_88_};
return _res;
}
}
else
{
uint8_t v_tag_89_; 
lean_dec_ref(v_00_u03b1_69_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_89_};
return _res;
}
}
else
{
uint8_t v_tag_90_; 
lean_dec_ref(v_00_u03b1_69_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_90_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___boxed(lean_object* v_00_u03b1_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_00_u03b1_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_99_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3(void){
_start:
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = l_Lean_Level_ofNat(v___x_105_);
return v___x_106_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_107_ = lean_box(0);
v___x_108_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3);
v___x_109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v___x_107_);
return v___x_109_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4);
v___x_111_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2));
v___x_112_ = l_Lean_mkConst(v___x_111_, v___x_110_);
return v___x_112_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_unsigned_to_nat(0u);
v___x_114_ = l_Lean_Level_ofNat(v___x_113_);
return v___x_114_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6);
v___x_116_ = l_Lean_mkSort(v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(lean_object* v_lhs_117_, lean_object* v_rhs_118_, lean_object* v_h_119_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_120_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5);
v___x_121_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7);
v___x_122_ = l_Lean_mkApp4(v___x_120_, v___x_121_, v_rhs_118_, v_lhs_117_, v_h_119_);
return v___x_122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(lean_object* v_x_123_, uint8_t v_bi_124_, lean_object* v_t_125_, lean_object* v_b_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v___y_135_; lean_object* v___x_139_; uint8_t v_debug_140_; 
v___x_139_ = lean_st_ref_get(v___y_128_);
v_debug_140_ = lean_ctor_get_uint8(v___x_139_, sizeof(void*)*13);
lean_dec(v___x_139_);
if (v_debug_140_ == 0)
{
v___y_135_ = v___y_128_;
goto v___jp_134_;
}
else
{
lean_object* v___y_141_; uint8_t v___y_142_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_125_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v___y_141_ = _res.v0;
v___y_142_ = _res.v1;
}
if (v___y_142_ == 0)
{
lean_object* v___y_143_; uint8_t v___y_144_; 
lean_dec(v___y_141_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_dec(v___y_143_);
v___y_135_ = v___y_128_;
goto v___jp_134_;
}
else
{
uint8_t v_tag_145_; 
lean_dec_ref(v_b_126_);
lean_dec_ref(v_t_125_);
lean_dec(v_x_123_);
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_145_};
return _res;
}
}
else
{
uint8_t v_tag_146_; 
lean_dec_ref(v_b_126_);
lean_dec_ref(v_t_125_);
lean_dec(v_x_123_);
v_tag_146_ = 1;
struct lean_results_1 _res = {v___y_141_, v_tag_146_};
return _res;
}
}
v___jp_134_:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Expr_forallE___override(v_x_123_, v_t_125_, v_b_126_, v_bi_124_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_136_, v___y_135_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg___boxed(lean_object* v_x_147_, lean_object* v_bi_148_, lean_object* v_t_149_, lean_object* v_b_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
uint8_t v_bi_boxed_158_; lean_object* v_res_159_; 
v_bi_boxed_158_ = lean_unbox(v_bi_148_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_x_147_, v_bi_boxed_158_, v_t_149_, v_b_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(lean_object* v_x_160_, uint8_t v_bi_161_, lean_object* v_t_162_, lean_object* v_b_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_x_160_, v_bi_161_, v_t_162_, v_b_163_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___boxed(lean_object* v_x_176_, lean_object* v_bi_177_, lean_object* v_t_178_, lean_object* v_b_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
uint8_t v_bi_boxed_190_; lean_object* v_res_191_; 
v_bi_boxed_190_ = lean_unbox(v_bi_177_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(v_x_176_, v_bi_boxed_190_, v_t_178_, v_b_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
return v_res_191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(lean_object* v_x_192_, uint8_t v_bi_193_, lean_object* v_t_194_, lean_object* v_b_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v___y_204_; lean_object* v___x_208_; uint8_t v_debug_209_; 
v___x_208_ = lean_st_ref_get(v___y_197_);
v_debug_209_ = lean_ctor_get_uint8(v___x_208_, sizeof(void*)*13);
lean_dec(v___x_208_);
if (v_debug_209_ == 0)
{
v___y_204_ = v___y_197_;
goto v___jp_203_;
}
else
{
lean_object* v___y_210_; uint8_t v___y_211_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_194_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_object* v___y_212_; uint8_t v___y_213_; 
lean_dec(v___y_210_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_212_ = _res.v0;
v___y_213_ = _res.v1;
}
if (v___y_213_ == 0)
{
lean_dec(v___y_212_);
v___y_204_ = v___y_197_;
goto v___jp_203_;
}
else
{
uint8_t v_tag_214_; 
lean_dec_ref(v_b_195_);
lean_dec_ref(v_t_194_);
lean_dec(v_x_192_);
v_tag_214_ = 1;
struct lean_results_1 _res = {v___y_212_, v_tag_214_};
return _res;
}
}
else
{
uint8_t v_tag_215_; 
lean_dec_ref(v_b_195_);
lean_dec_ref(v_t_194_);
lean_dec(v_x_192_);
v_tag_215_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_215_};
return _res;
}
}
v___jp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = l_Lean_Expr_lam___override(v_x_192_, v_t_194_, v_b_195_, v_bi_193_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_205_, v___y_204_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1___boxed(lean_object* v_x_216_, lean_object* v_bi_217_, lean_object* v_t_218_, lean_object* v_b_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
uint8_t v_bi_boxed_227_; lean_object* v_res_228_; 
v_bi_boxed_227_ = lean_unbox(v_bi_217_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_x_216_, v_bi_boxed_227_, v_t_218_, v_b_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_minscope___lam__0(lean_object* v_binderName_229_, uint8_t v_binderInfo_230_, lean_object* v_binderType_231_, lean_object* v_a_232_, lean_object* v_p_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v___y_241_; uint8_t v___y_242_; 
lean_inc_ref(v_binderType_231_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_binderName_229_, v_binderInfo_230_, v_binderType_231_, v_p_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
return l_Lean_Meta_Sym_mkExistsS(v_a_232_, v_binderType_231_, v___y_241_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
}
else
{
lean_dec(v_a_232_);
lean_dec_ref(v_binderType_231_);
struct lean_results_1 _res = {v___y_241_, v___y_242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___lam__0___boxed(lean_object* v_binderName_245_, lean_object* v_binderInfo_246_, lean_object* v_binderType_247_, lean_object* v_a_248_, lean_object* v_p_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
uint8_t v_binderInfo_66501__boxed_257_; lean_object* v_res_258_; 
v_binderInfo_66501__boxed_257_ = lean_unbox(v_binderInfo_246_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_245_, v_binderInfo_66501__boxed_257_, v_binderType_247_, v_a_248_, v_p_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
return v_res_258_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_minscope___closed__11(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_281_ = lean_box(0);
v___x_282_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__10));
v___x_283_ = l_Lean_mkConst(v___x_282_, v___x_281_);
return v___x_283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_minscope(lean_object* v_e_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_){
_start:
{
lean_object* v___y_343_; lean_object* v___y_344_; uint8_t v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v___y_348_; uint8_t v___y_349_; lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_376_; lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___y_381_; uint8_t v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; uint8_t v___y_386_; lean_object* v___y_387_; uint8_t v___y_388_; lean_object* v___y_389_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_530_; uint8_t v___y_531_; 
lean_inc_ref(v_e_331_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_331_, v_a_338_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_532_ = l_Lean_Expr_cleanupAnnotations(v___y_530_);
lean_dec(v___y_530_);
v___x_533_ = l_Lean_Expr_isApp(v___x_532_);
if (v___x_533_ == 0)
{
lean_dec_ref(v___x_532_);
v___y_435_ = v_a_335_;
v___y_436_ = v_a_336_;
v___y_437_ = v_a_337_;
v___y_438_ = v_a_338_;
v___y_439_ = v_a_339_;
v___y_440_ = v_a_340_;
goto v___jp_434_;
}
else
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = l_Lean_Expr_appFnCleanup___redArg(v___x_532_);
v___x_535_ = l_Lean_Expr_isApp(v___x_534_);
if (v___x_535_ == 0)
{
lean_dec_ref(v___x_534_);
lean_dec_ref(v___x_532_);
v___y_435_ = v_a_335_;
v___y_436_ = v_a_336_;
v___y_437_ = v_a_337_;
v___y_438_ = v_a_338_;
v___y_439_ = v_a_339_;
v___y_440_ = v_a_340_;
goto v___jp_434_;
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_536_ = l_Lean_Expr_appFnCleanup___redArg(v___x_534_);
lean_dec_ref(v___x_534_);
v___x_537_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__23));
v___x_538_ = l_Lean_Expr_isConstOf(v___x_536_, v___x_537_);
lean_dec_ref(v___x_536_);
if (v___x_538_ == 0)
{
lean_dec_ref(v___x_532_);
v___y_435_ = v_a_335_;
v___y_436_ = v_a_336_;
v___y_437_ = v_a_337_;
v___y_438_ = v_a_338_;
v___y_439_ = v_a_339_;
v___y_440_ = v_a_340_;
goto v___jp_434_;
}
else
{
lean_object* v_arg_539_; 
v_arg_539_ = lean_ctor_get(v___x_532_, 1);
lean_inc_ref(v_arg_539_);
lean_dec_ref(v___x_532_);
if (lean_ptr_tag(v_arg_539_) == 6)
{
lean_object* v_binderName_540_; lean_object* v_binderType_541_; lean_object* v_body_542_; uint8_t v_binderInfo_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
v_binderName_540_ = lean_ctor_get(v_arg_539_, 0);
lean_inc(v_binderName_540_);
v_binderType_541_ = lean_ctor_get(v_arg_539_, 1);
lean_inc_ref_n(v_binderType_541_, 2);
v_body_542_ = lean_ctor_get(v_arg_539_, 2);
lean_inc_ref(v_body_542_);
v_binderInfo_543_ = lean_ctor_get_uint8(v_arg_539_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_arg_539_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_541_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
lean_object* v___y_546_; uint8_t v___y_547_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_542_, v_a_338_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_548_ = l_Lean_Expr_cleanupAnnotations(v___y_546_);
lean_dec(v___y_546_);
v___x_549_ = l_Lean_Expr_isApp(v___x_548_);
if (v___x_549_ == 0)
{
lean_dec_ref(v___x_548_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
goto v___jp_527_;
}
else
{
lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_550_ = l_Lean_Expr_appFnCleanup___redArg(v___x_548_);
v___x_551_ = l_Lean_Expr_isApp(v___x_550_);
if (v___x_551_ == 0)
{
lean_dec_ref(v___x_550_);
lean_dec_ref(v___x_548_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
goto v___jp_527_;
}
else
{
lean_object* v_arg_552_; lean_object* v_arg_553_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; lean_object* v___y_559_; lean_object* v___y_560_; uint8_t v___y_582_; lean_object* v___x_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v_arg_552_ = lean_ctor_get(v___x_548_, 1);
lean_inc_ref(v_arg_552_);
lean_dec_ref(v___x_548_);
v_arg_553_ = lean_ctor_get(v___x_550_, 1);
lean_inc_ref(v_arg_553_);
v___x_619_ = l_Lean_Expr_appFnCleanup___redArg(v___x_550_);
lean_dec_ref(v___x_550_);
v___x_620_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_621_ = l_Lean_Expr_isConstOf(v___x_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_622_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_623_ = l_Lean_Expr_isConstOf(v___x_619_, v___x_622_);
lean_dec_ref(v___x_619_);
if (v___x_623_ == 0)
{
lean_dec_ref(v_arg_553_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
goto v___jp_527_;
}
else
{
uint8_t v___x_624_; 
v___x_624_ = l_Lean_Expr_hasLooseBVars(v_arg_552_);
if (v___x_624_ == 0)
{
lean_object* v___y_625_; uint8_t v___y_626_; 
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_553_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_627_; uint8_t v___y_628_; 
lean_inc_ref(v_arg_552_);
lean_inc(v___y_625_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_625_, v_arg_552_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v_tag_637_; 
v___x_629_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__31));
v___x_630_ = lean_box(0);
v___x_631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_631_, 0, v___y_544_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
v___x_632_ = l_Lean_mkConst(v___x_629_, v___x_631_);
v___x_633_ = l_Lean_Expr_appArg_x21(v___y_625_);
lean_dec(v___y_625_);
v___x_634_ = l_Lean_mkApp3(v___x_632_, v_binderType_541_, v___x_633_, v_arg_552_);
lean_inc(v___y_627_);
v___x_635_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_627_, v___x_634_);
v___x_636_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_636_, 0, v___y_627_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2, v___x_621_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*2 + 1, v___x_621_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_637_};
return _res;
}
else
{
uint8_t v_tag_638_; 
lean_dec(v___y_625_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_638_};
return _res;
}
}
else
{
uint8_t v_tag_639_; 
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_639_};
return _res;
}
}
else
{
uint8_t v___x_640_; 
v___x_640_ = l_Lean_Expr_hasLooseBVars(v_arg_553_);
if (v___x_640_ == 0)
{
lean_object* v___y_641_; uint8_t v___y_642_; 
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_552_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
lean_object* v___y_643_; uint8_t v___y_644_; 
lean_inc(v___y_641_);
lean_inc_ref(v_arg_553_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_arg_553_, v___y_641_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v_tag_653_; 
v___x_645_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__33));
v___x_646_ = lean_box(0);
v___x_647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_647_, 0, v___y_544_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = l_Lean_mkConst(v___x_645_, v___x_647_);
v___x_649_ = l_Lean_Expr_appArg_x21(v___y_641_);
lean_dec(v___y_641_);
v___x_650_ = l_Lean_mkApp3(v___x_648_, v_binderType_541_, v_arg_553_, v___x_649_);
lean_inc(v___y_643_);
v___x_651_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_643_, v___x_650_);
v___x_652_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_652_, 0, v___y_643_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
lean_ctor_set_uint8(v___x_652_, sizeof(void*)*2, v___x_621_);
lean_ctor_set_uint8(v___x_652_, sizeof(void*)*2 + 1, v___x_621_);
v_tag_653_ = 0;
struct lean_results_1 _res = {v___x_652_, v_tag_653_};
return _res;
}
else
{
uint8_t v_tag_654_; 
lean_dec(v___y_641_);
lean_dec_ref(v_arg_553_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_654_};
return _res;
}
}
else
{
uint8_t v_tag_655_; 
lean_dec_ref(v_arg_553_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_655_};
return _res;
}
}
else
{
lean_object* v___x_656_; uint8_t v_tag_657_; 
lean_dec_ref(v_arg_553_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
v___x_656_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_656_, 0, v___x_621_);
lean_ctor_set_uint8(v___x_656_, 1, v___x_621_);
v_tag_657_ = 0;
struct lean_results_1 _res = {v___x_656_, v_tag_657_};
return _res;
}
}
}
}
else
{
uint8_t v___x_658_; 
lean_dec_ref(v___x_619_);
v___x_658_ = l_Lean_Expr_hasLooseBVars(v_arg_552_);
if (v___x_658_ == 0)
{
v___y_582_ = v___x_621_;
goto v___jp_581_;
}
else
{
uint8_t v___x_659_; 
v___x_659_ = l_Lean_Expr_hasLooseBVars(v_arg_553_);
if (v___x_659_ == 0)
{
v___y_582_ = v___x_659_;
goto v___jp_581_;
}
else
{
v___y_555_ = v_a_335_;
v___y_556_ = v_a_336_;
v___y_557_ = v_a_337_;
v___y_558_ = v_a_338_;
v___y_559_ = v_a_339_;
v___y_560_ = v_a_340_;
goto v___jp_554_;
}
}
}
v___jp_554_:
{
lean_object* v___y_561_; uint8_t v___y_562_; 
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
lean_inc(v_binderName_540_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_553_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
lean_object* v___y_563_; uint8_t v___y_564_; 
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_552_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
lean_object* v___y_565_; uint8_t v___y_566_; 
lean_inc(v___y_563_);
lean_inc(v___y_561_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_561_, v___y_563_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; uint8_t v___x_575_; lean_object* v___x_576_; uint8_t v_tag_577_; 
v___x_567_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__25));
v___x_568_ = lean_box(0);
v___x_569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_569_, 0, v___y_544_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v___x_570_ = l_Lean_mkConst(v___x_567_, v___x_569_);
v___x_571_ = l_Lean_Expr_appArg_x21(v___y_561_);
lean_dec(v___y_561_);
v___x_572_ = l_Lean_Expr_appArg_x21(v___y_563_);
lean_dec(v___y_563_);
v___x_573_ = l_Lean_mkApp3(v___x_570_, v_binderType_541_, v___x_571_, v___x_572_);
lean_inc(v___y_565_);
v___x_574_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_565_, v___x_573_);
v___x_575_ = 0;
v___x_576_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_576_, 0, v___y_565_);
lean_ctor_set(v___x_576_, 1, v___x_574_);
lean_ctor_set_uint8(v___x_576_, sizeof(void*)*2, v___x_575_);
lean_ctor_set_uint8(v___x_576_, sizeof(void*)*2 + 1, v___x_575_);
v_tag_577_ = 0;
struct lean_results_1 _res = {v___x_576_, v_tag_577_};
return _res;
}
else
{
uint8_t v_tag_578_; 
lean_dec(v___y_563_);
lean_dec(v___y_561_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_578_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_578_};
return _res;
}
}
else
{
uint8_t v_tag_579_; 
lean_dec(v___y_561_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_579_};
return _res;
}
}
else
{
uint8_t v_tag_580_; 
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
v_tag_580_ = 1;
struct lean_results_1 _res = {v___y_561_, v_tag_580_};
return _res;
}
}
v___jp_581_:
{
lean_object* v___y_583_; uint8_t v___y_584_; 
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_binderType_541_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
if (lean_obj_tag(v___y_583_) == 1)
{
if (v___y_582_ == 0)
{
lean_object* v_val_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v_val_585_ = lean_ctor_get(v___y_583_, 0);
lean_inc(v_val_585_);
lean_dec_ref_known(v___y_583_, 1);
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_552_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
lean_object* v___y_588_; uint8_t v___y_589_; 
lean_inc(v___y_586_);
lean_inc_ref(v_arg_553_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_553_, v___y_586_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_588_ = _res.v0;
v___y_589_ = _res.v1;
}
if (v___y_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v_tag_598_; 
v___x_590_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__27));
v___x_591_ = lean_box(0);
v___x_592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_592_, 0, v___y_544_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
v___x_593_ = l_Lean_mkConst(v___x_590_, v___x_592_);
v___x_594_ = l_Lean_Expr_appArg_x21(v___y_586_);
lean_dec(v___y_586_);
v___x_595_ = l_Lean_mkApp4(v___x_593_, v_binderType_541_, v_val_585_, v_arg_553_, v___x_594_);
lean_inc(v___y_588_);
v___x_596_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_588_, v___x_595_);
v___x_597_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_597_, 0, v___y_588_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
lean_ctor_set_uint8(v___x_597_, sizeof(void*)*2, v___y_582_);
lean_ctor_set_uint8(v___x_597_, sizeof(void*)*2 + 1, v___y_582_);
v_tag_598_ = 0;
struct lean_results_1 _res = {v___x_597_, v_tag_598_};
return _res;
}
else
{
uint8_t v_tag_599_; 
lean_dec(v___y_586_);
lean_dec(v_val_585_);
lean_dec_ref(v_arg_553_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_599_ = 1;
struct lean_results_1 _res = {v___y_588_, v_tag_599_};
return _res;
}
}
else
{
uint8_t v_tag_600_; 
lean_dec(v_val_585_);
lean_dec_ref(v_arg_553_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_600_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_600_};
return _res;
}
}
else
{
lean_object* v_val_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v_val_601_ = lean_ctor_get(v___y_583_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v___y_583_, 1);
lean_inc(v___y_544_);
lean_inc_ref(v_binderType_541_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_540_, v_binderInfo_543_, v_binderType_541_, v___y_544_, v_arg_553_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v___y_604_; uint8_t v___y_605_; 
lean_inc_ref(v_arg_552_);
lean_inc(v___y_602_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_602_, v_arg_552_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; uint8_t v___x_613_; lean_object* v___x_614_; uint8_t v_tag_615_; 
v___x_606_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__29));
v___x_607_ = lean_box(0);
v___x_608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_608_, 0, v___y_544_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
v___x_609_ = l_Lean_mkConst(v___x_606_, v___x_608_);
v___x_610_ = l_Lean_Expr_appArg_x21(v___y_602_);
lean_dec(v___y_602_);
v___x_611_ = l_Lean_mkApp4(v___x_609_, v_binderType_541_, v_val_601_, v___x_610_, v_arg_552_);
lean_inc(v___y_604_);
v___x_612_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_604_, v___x_611_);
v___x_613_ = 0;
v___x_614_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_614_, 0, v___y_604_);
lean_ctor_set(v___x_614_, 1, v___x_612_);
lean_ctor_set_uint8(v___x_614_, sizeof(void*)*2, v___x_613_);
lean_ctor_set_uint8(v___x_614_, sizeof(void*)*2 + 1, v___x_613_);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_614_, v_tag_615_};
return _res;
}
else
{
uint8_t v_tag_616_; 
lean_dec(v___y_602_);
lean_dec(v_val_601_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_616_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_616_};
return _res;
}
}
else
{
uint8_t v_tag_617_; 
lean_dec(v_val_601_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec_ref(v_e_331_);
v_tag_617_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_617_};
return _res;
}
}
}
else
{
lean_dec(v___y_583_);
v___y_555_ = v_a_335_;
v___y_556_ = v_a_336_;
v___y_557_ = v_a_337_;
v___y_558_ = v_a_338_;
v___y_559_ = v_a_339_;
v___y_560_ = v_a_340_;
goto v___jp_554_;
}
}
else
{
uint8_t v_tag_618_; 
lean_dec_ref(v_arg_553_);
lean_dec_ref(v_arg_552_);
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
v_tag_618_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_618_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_660_; 
lean_dec(v___y_544_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_660_};
return _res;
}
}
else
{
uint8_t v_tag_661_; 
lean_dec_ref(v_body_542_);
lean_dec_ref(v_binderType_541_);
lean_dec(v_binderName_540_);
lean_dec_ref(v_e_331_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_544_, v_tag_661_};
return _res;
}
}
else
{
lean_object* v___x_662_; uint8_t v_tag_663_; 
lean_dec_ref(v_arg_539_);
lean_dec_ref(v_e_331_);
v___x_662_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_664_; 
lean_dec_ref(v_e_331_);
v_tag_664_ = 1;
struct lean_results_1 _res = {v___y_530_, v_tag_664_};
return _res;
}
v___jp_342_:
{
lean_object* v___y_356_; uint8_t v___y_357_; 
lean_inc_ref(v___y_348_);
lean_inc_ref(v___y_344_);
lean_inc(v___y_343_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_343_, v___y_345_, v___y_344_, v___y_348_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_object* v___y_358_; uint8_t v___y_359_; 
lean_inc_ref(v___y_347_);
lean_inc_ref(v___y_344_);
lean_inc(v___y_343_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_343_, v___y_345_, v___y_344_, v___y_347_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_358_ = _res.v0;
v___y_359_ = _res.v1;
}
if (v___y_359_ == 0)
{
lean_object* v___y_360_; uint8_t v___y_361_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_356_, v___y_358_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v_tag_371_; 
v___x_362_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__3));
v___x_363_ = lean_box(0);
v___x_364_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_364_, 0, v___y_346_);
lean_ctor_set(v___x_364_, 1, v___x_363_);
v___x_365_ = l_Lean_mkConst(v___x_362_, v___x_364_);
lean_inc_ref_n(v___y_344_, 2);
lean_inc(v___y_343_);
v___x_366_ = l_Lean_mkLambda(v___y_343_, v___y_345_, v___y_344_, v___y_348_);
v___x_367_ = l_Lean_mkLambda(v___y_343_, v___y_345_, v___y_344_, v___y_347_);
v___x_368_ = l_Lean_mkApp3(v___x_365_, v___y_344_, v___x_366_, v___x_367_);
lean_inc(v___y_360_);
v___x_369_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_360_, v___x_368_);
v___x_370_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_370_, 0, v___y_360_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
lean_ctor_set_uint8(v___x_370_, sizeof(void*)*2, v___y_349_);
lean_ctor_set_uint8(v___x_370_, sizeof(void*)*2 + 1, v___y_349_);
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
else
{
uint8_t v_tag_372_; 
lean_dec_ref(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v_e_331_);
v_tag_372_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_372_};
return _res;
}
}
else
{
uint8_t v_tag_373_; 
lean_dec(v___y_356_);
lean_dec_ref(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v_e_331_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_358_, v_tag_373_};
return _res;
}
}
else
{
uint8_t v_tag_374_; 
lean_dec_ref(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v_e_331_);
v_tag_374_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_374_};
return _res;
}
}
v___jp_375_:
{
lean_object* v___y_390_; uint8_t v___y_391_; 
lean_inc_ref(v___y_384_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v___y_384_, v___y_385_, v___y_378_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
if (lean_obj_tag(v___y_390_) == 1)
{
if (v___y_388_ == 0)
{
lean_object* v_val_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
v_val_392_ = lean_ctor_get(v___y_390_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v___y_390_, 1);
lean_inc_ref(v___y_380_);
lean_inc_ref(v___y_384_);
lean_inc(v___y_377_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_377_, v___y_386_, v___y_384_, v___y_380_, v___y_385_, v___y_378_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
lean_object* v___y_395_; uint8_t v___y_396_; 
lean_inc_ref(v___y_389_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_389_, v___y_393_, v___y_385_, v___y_378_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
if (v___y_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v_tag_405_; 
v___x_397_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__5));
v___x_398_ = lean_box(0);
v___x_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_399_, 0, v___y_387_);
lean_ctor_set(v___x_399_, 1, v___x_398_);
v___x_400_ = l_Lean_mkConst(v___x_397_, v___x_399_);
lean_inc_ref(v___y_384_);
v___x_401_ = l_Lean_mkLambda(v___y_377_, v___y_386_, v___y_384_, v___y_380_);
v___x_402_ = l_Lean_mkApp4(v___x_400_, v___y_384_, v_val_392_, v___y_389_, v___x_401_);
lean_inc(v___y_395_);
v___x_403_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_395_, v___x_402_);
v___x_404_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_404_, 0, v___y_395_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*2, v___y_388_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*2 + 1, v___y_388_);
v_tag_405_ = 0;
struct lean_results_1 _res = {v___x_404_, v_tag_405_};
return _res;
}
else
{
uint8_t v_tag_406_; 
lean_dec(v_val_392_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_395_, v_tag_406_};
return _res;
}
}
else
{
uint8_t v_tag_407_; 
lean_dec(v_val_392_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_407_ = 1;
struct lean_results_1 _res = {v___y_393_, v_tag_407_};
return _res;
}
}
else
{
lean_object* v_val_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
v_val_408_ = lean_ctor_get(v___y_390_, 0);
lean_inc(v_val_408_);
lean_dec_ref_known(v___y_390_, 1);
lean_inc_ref(v___y_389_);
lean_inc_ref(v___y_384_);
lean_inc(v___y_377_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_377_, v___y_386_, v___y_384_, v___y_389_, v___y_385_, v___y_378_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___y_411_; uint8_t v___y_412_; 
lean_inc_ref(v___y_380_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_409_, v___y_380_, v___y_385_, v___y_378_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v_tag_421_; 
v___x_413_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__7));
v___x_414_ = lean_box(0);
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v___y_387_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
v___x_416_ = l_Lean_mkConst(v___x_413_, v___x_415_);
lean_inc_ref(v___y_384_);
v___x_417_ = l_Lean_mkLambda(v___y_377_, v___y_386_, v___y_384_, v___y_389_);
v___x_418_ = l_Lean_mkApp4(v___x_416_, v___y_384_, v_val_408_, v___x_417_, v___y_380_);
lean_inc(v___y_411_);
v___x_419_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_411_, v___x_418_);
v___x_420_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_420_, 0, v___y_411_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*2, v___y_382_);
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*2 + 1, v___y_382_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
else
{
uint8_t v_tag_422_; 
lean_dec(v_val_408_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_411_, v_tag_422_};
return _res;
}
}
else
{
uint8_t v_tag_423_; 
lean_dec(v_val_408_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_423_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_423_};
return _res;
}
}
}
else
{
lean_object* v___y_424_; uint8_t v___y_425_; 
lean_dec(v___y_390_);
lean_inc_ref(v___y_384_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_384_, v___y_379_, v___y_383_, v___y_376_, v___y_381_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
if (v___y_425_ == 0)
{
uint8_t v___x_426_; 
v___x_426_ = lean_unbox(v___y_424_);
lean_dec(v___y_424_);
if (v___x_426_ == 0)
{
v___y_343_ = v___y_377_;
v___y_344_ = v___y_384_;
v___y_345_ = v___y_386_;
v___y_346_ = v___y_387_;
v___y_347_ = v___y_380_;
v___y_348_ = v___y_389_;
v___y_349_ = v___y_382_;
v___y_350_ = v___y_385_;
v___y_351_ = v___y_378_;
v___y_352_ = v___y_379_;
v___y_353_ = v___y_383_;
v___y_354_ = v___y_376_;
v___y_355_ = v___y_381_;
goto v___jp_342_;
}
else
{
lean_object* v___x_427_; uint8_t v_tag_428_; 
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v___x_427_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_427_, 0, v___y_382_);
lean_ctor_set_uint8(v___x_427_, 1, v___y_382_);
v_tag_428_ = 0;
struct lean_results_1 _res = {v___x_427_, v_tag_428_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_424_, v_tag_429_};
return _res;
}
}
}
else
{
uint8_t v_tag_430_; 
lean_dec_ref(v___y_389_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_377_);
lean_dec_ref(v_e_331_);
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_430_};
return _res;
}
}
v___jp_431_:
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_432_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
v___jp_434_:
{
if (lean_ptr_tag(v_e_331_) == 7)
{
lean_object* v_binderName_441_; lean_object* v_binderType_442_; lean_object* v_body_443_; uint8_t v_binderInfo_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
v_binderName_441_ = lean_ctor_get(v_e_331_, 0);
v_binderType_442_ = lean_ctor_get(v_e_331_, 1);
v_body_443_ = lean_ctor_get(v_e_331_, 2);
v_binderInfo_444_ = lean_ctor_get_uint8(v_e_331_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_442_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
uint8_t v___x_447_; 
v___x_447_ = l_Lean_Expr_hasLooseBVars(v_body_443_);
if (v___x_447_ == 0)
{
lean_object* v___y_448_; uint8_t v___y_449_; 
lean_inc_ref(v_body_443_);
lean_inc_ref(v_binderType_442_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_442_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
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
lean_inc_ref(v_binderType_442_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_binderType_442_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
if (lean_obj_tag(v___y_451_) == 1)
{
lean_object* v_val_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; uint8_t v___x_463_; uint8_t v_tag_464_; 
v_val_453_ = lean_ctor_get(v___y_451_, 0);
lean_inc(v_val_453_);
lean_dec_ref_known(v___y_451_, 1);
v___x_454_ = lean_box(0);
v___x_455_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_minscope___closed__11, &l_Lean_Meta_Sym_Simp_minscope___closed__11_once, _init_l_Lean_Meta_Sym_Simp_minscope___closed__11);
v___x_456_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__13));
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v___y_445_);
lean_ctor_set(v___x_457_, 1, v___x_454_);
v___x_458_ = l_Lean_mkConst(v___x_456_, v___x_457_);
lean_inc_ref(v_binderType_442_);
lean_inc_ref_n(v_body_443_, 2);
v___x_459_ = l_Lean_mkApp3(v___x_458_, v_body_443_, v_binderType_442_, v_val_453_);
v___x_460_ = l_Lean_mkApp3(v___x_455_, v_e_331_, v_body_443_, v___x_459_);
v___x_461_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_461_, 0, v_body_443_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
v___x_462_ = lean_unbox(v___y_448_);
lean_ctor_set_uint8(v___x_461_, sizeof(void*)*2, v___x_462_);
v___x_463_ = lean_unbox(v___y_448_);
lean_dec(v___y_448_);
lean_ctor_set_uint8(v___x_461_, sizeof(void*)*2 + 1, v___x_463_);
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_464_};
return _res;
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; uint8_t v___x_467_; uint8_t v_tag_468_; 
lean_dec(v___y_451_);
lean_dec(v___y_445_);
lean_dec_ref(v_body_443_);
lean_dec_ref_known(v_e_331_, 3);
v___x_465_ = lean_alloc_ctor(0, 0, 2);
v___x_466_ = lean_unbox(v___y_448_);
lean_ctor_set_uint8(v___x_465_, 0, v___x_466_);
v___x_467_ = lean_unbox(v___y_448_);
lean_dec(v___y_448_);
lean_ctor_set_uint8(v___x_465_, 1, v___x_467_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_468_};
return _res;
}
}
else
{
uint8_t v_tag_469_; 
lean_dec(v___y_448_);
lean_dec(v___y_445_);
lean_dec_ref(v_body_443_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_469_};
return _res;
}
}
else
{
lean_object* v___x_470_; uint8_t v_tag_471_; 
lean_dec(v___y_448_);
lean_dec(v___y_445_);
lean_dec_ref(v_body_443_);
lean_dec_ref_known(v_e_331_, 3);
v___x_470_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_470_, 0, v___x_447_);
lean_ctor_set_uint8(v___x_470_, 1, v___x_447_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v___x_470_, v_tag_471_};
return _res;
}
}
else
{
uint8_t v_tag_472_; 
lean_dec(v___y_445_);
lean_dec_ref(v_body_443_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_472_};
return _res;
}
}
else
{
lean_object* v___y_473_; uint8_t v___y_474_; 
lean_inc_ref(v_body_443_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_443_, v___y_438_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = l_Lean_Expr_cleanupAnnotations(v___y_473_);
lean_dec(v___y_473_);
v___x_476_ = l_Lean_Expr_isApp(v___x_475_);
if (v___x_476_ == 0)
{
lean_dec_ref(v___x_475_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
goto v___jp_431_;
}
else
{
lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_477_ = l_Lean_Expr_appFnCleanup___redArg(v___x_475_);
v___x_478_ = l_Lean_Expr_isApp(v___x_477_);
if (v___x_478_ == 0)
{
lean_dec_ref(v___x_477_);
lean_dec_ref(v___x_475_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
goto v___jp_431_;
}
else
{
lean_object* v_arg_479_; lean_object* v_arg_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; 
v_arg_479_ = lean_ctor_get(v___x_475_, 1);
lean_inc_ref(v_arg_479_);
lean_dec_ref(v___x_475_);
v_arg_480_ = lean_ctor_get(v___x_477_, 1);
lean_inc_ref(v_arg_480_);
v___x_481_ = l_Lean_Expr_appFnCleanup___redArg(v___x_477_);
lean_dec_ref(v___x_477_);
v___x_482_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_483_ = l_Lean_Expr_isConstOf(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_485_ = l_Lean_Expr_isConstOf(v___x_481_, v___x_484_);
lean_dec_ref(v___x_481_);
if (v___x_485_ == 0)
{
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
goto v___jp_431_;
}
else
{
uint8_t v___x_486_; 
v___x_486_ = l_Lean_Expr_hasLooseBVars(v_arg_479_);
if (v___x_486_ == 0)
{
lean_inc_ref(v_binderType_442_);
lean_inc(v_binderName_441_);
v___y_376_ = v___y_439_;
v___y_377_ = v_binderName_441_;
v___y_378_ = v___y_436_;
v___y_379_ = v___y_437_;
v___y_380_ = v_arg_479_;
v___y_381_ = v___y_440_;
v___y_382_ = v___x_483_;
v___y_383_ = v___y_438_;
v___y_384_ = v_binderType_442_;
v___y_385_ = v___y_435_;
v___y_386_ = v_binderInfo_444_;
v___y_387_ = v___y_445_;
v___y_388_ = v___x_447_;
v___y_389_ = v_arg_480_;
goto v___jp_375_;
}
else
{
uint8_t v___x_487_; 
v___x_487_ = l_Lean_Expr_hasLooseBVars(v_arg_480_);
if (v___x_487_ == 0)
{
lean_inc_ref(v_binderType_442_);
lean_inc(v_binderName_441_);
v___y_376_ = v___y_439_;
v___y_377_ = v_binderName_441_;
v___y_378_ = v___y_436_;
v___y_379_ = v___y_437_;
v___y_380_ = v_arg_479_;
v___y_381_ = v___y_440_;
v___y_382_ = v___x_483_;
v___y_383_ = v___y_438_;
v___y_384_ = v_binderType_442_;
v___y_385_ = v___y_435_;
v___y_386_ = v_binderInfo_444_;
v___y_387_ = v___y_445_;
v___y_388_ = v___x_483_;
v___y_389_ = v_arg_480_;
goto v___jp_375_;
}
else
{
lean_inc_ref(v_binderType_442_);
lean_inc(v_binderName_441_);
v___y_343_ = v_binderName_441_;
v___y_344_ = v_binderType_442_;
v___y_345_ = v_binderInfo_444_;
v___y_346_ = v___y_445_;
v___y_347_ = v_arg_479_;
v___y_348_ = v_arg_480_;
v___y_349_ = v___x_483_;
v___y_350_ = v___y_435_;
v___y_351_ = v___y_436_;
v___y_352_ = v___y_437_;
v___y_353_ = v___y_438_;
v___y_354_ = v___y_439_;
v___y_355_ = v___y_440_;
goto v___jp_342_;
}
}
}
}
else
{
uint8_t v___x_488_; 
lean_dec_ref(v___x_481_);
v___x_488_ = l_Lean_Expr_hasLooseBVars(v_arg_479_);
if (v___x_488_ == 0)
{
lean_object* v___y_489_; uint8_t v___y_490_; 
lean_inc_ref(v_arg_480_);
lean_inc_ref(v_binderType_442_);
lean_inc(v_binderName_441_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_binderName_441_, v_binderInfo_444_, v_binderType_442_, v_arg_480_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
if (v___y_490_ == 0)
{
lean_object* v___y_491_; uint8_t v___y_492_; 
lean_inc_ref(v_arg_479_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_489_, v_arg_479_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v_tag_501_; 
v___x_493_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__19));
v___x_494_ = lean_box(0);
v___x_495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_495_, 0, v___y_445_);
lean_ctor_set(v___x_495_, 1, v___x_494_);
v___x_496_ = l_Lean_mkConst(v___x_493_, v___x_495_);
lean_inc_ref_n(v_binderType_442_, 2);
lean_inc(v_binderName_441_);
v___x_497_ = l_Lean_mkLambda(v_binderName_441_, v_binderInfo_444_, v_binderType_442_, v_arg_480_);
v___x_498_ = l_Lean_mkApp3(v___x_496_, v_binderType_442_, v___x_497_, v_arg_479_);
lean_inc(v___y_491_);
v___x_499_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_491_, v___x_498_);
v___x_500_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_500_, 0, v___y_491_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*2, v___x_488_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*2 + 1, v___x_488_);
v_tag_501_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
else
{
uint8_t v_tag_502_; 
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_502_};
return _res;
}
}
else
{
uint8_t v_tag_503_; 
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_489_, v_tag_503_};
return _res;
}
}
else
{
uint8_t v___x_504_; uint8_t v___x_505_; 
v___x_504_ = 0;
v___x_505_ = l_Lean_Expr_hasLooseBVars(v_arg_480_);
if (v___x_505_ == 0)
{
lean_object* v___y_506_; uint8_t v___y_507_; 
lean_inc_ref(v_arg_479_);
lean_inc_ref(v_binderType_442_);
lean_inc(v_binderName_441_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_binderName_441_, v_binderInfo_444_, v_binderType_442_, v_arg_479_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
if (v___y_507_ == 0)
{
lean_object* v___y_508_; uint8_t v___y_509_; 
lean_inc_ref(v_arg_480_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_480_, v___y_506_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
if (v___y_509_ == 0)
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v_tag_518_; 
v___x_510_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__21));
v___x_511_ = lean_box(0);
v___x_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_512_, 0, v___y_445_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
v___x_513_ = l_Lean_mkConst(v___x_510_, v___x_512_);
lean_inc_ref_n(v_binderType_442_, 2);
lean_inc(v_binderName_441_);
v___x_514_ = l_Lean_mkLambda(v_binderName_441_, v_binderInfo_444_, v_binderType_442_, v_arg_479_);
v___x_515_ = l_Lean_mkApp3(v___x_513_, v_binderType_442_, v_arg_480_, v___x_514_);
lean_inc(v___y_508_);
v___x_516_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_331_, v___y_508_, v___x_515_);
v___x_517_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_517_, 0, v___y_508_);
lean_ctor_set(v___x_517_, 1, v___x_516_);
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*2, v___x_504_);
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*2 + 1, v___x_504_);
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
else
{
uint8_t v_tag_519_; 
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_519_ = 1;
struct lean_results_1 _res = {v___y_508_, v_tag_519_};
return _res;
}
}
else
{
uint8_t v_tag_520_; 
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_520_ = 1;
struct lean_results_1 _res = {v___y_506_, v_tag_520_};
return _res;
}
}
else
{
lean_object* v___x_521_; uint8_t v_tag_522_; 
lean_dec_ref(v_arg_480_);
lean_dec_ref(v_arg_479_);
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v___x_521_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_522_ = 0;
struct lean_results_1 _res = {v___x_521_, v_tag_522_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_523_; 
lean_dec(v___y_445_);
lean_dec_ref_known(v_e_331_, 3);
v_tag_523_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_523_};
return _res;
}
}
}
else
{
uint8_t v_tag_524_; 
lean_dec_ref_known(v_e_331_, 3);
v_tag_524_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_524_};
return _res;
}
}
else
{
lean_object* v___x_525_; uint8_t v_tag_526_; 
lean_dec_ref(v_e_331_);
v___x_525_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_526_ = 0;
struct lean_results_1 _res = {v___x_525_, v_tag_526_};
return _res;
}
}
v___jp_527_:
{
lean_object* v___x_528_; uint8_t v_tag_529_; 
v___x_528_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_529_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object* v_e_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_minscope(v_e_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v_a_674_);
lean_dec_ref(v_a_673_);
lean_dec(v_a_672_);
lean_dec_ref(v_a_671_);
lean_dec(v_a_670_);
lean_dec_ref(v_a_669_);
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(lean_object* v_idx_677_, lean_object* v___y_678_){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = l_Lean_Expr_bvar___override(v_idx_677_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_680_, v___y_678_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg___boxed(lean_object* v_idx_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_res_686_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v_idx_683_, v___y_684_);
v_res_686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_686_, 0, _res.v0);
}
lean_dec(v___y_684_);
return v_res_686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(lean_object* v_idx_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v_idx_687_, v___y_689_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___boxed(lean_object* v_idx_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_){
_start:
{
lean_object* v_res_705_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(v_idx_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_);
v_res_705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_705_, 0, _res.v0);
}
lean_dec(v___y_703_);
lean_dec_ref(v___y_702_);
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
return v_res_705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(lean_object* v_e_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_){
_start:
{
lean_object* v___x_714_; lean_object* v___y_715_; uint8_t v___y_716_; 
v___x_714_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v___x_714_, v_a_708_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
if (v___y_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_717_ = lean_unsigned_to_nat(1u);
v___x_718_ = lean_mk_empty_array_with_capacity(v___x_717_);
v___x_719_ = lean_array_push(v___x_718_, v___y_715_);
return l_Lean_Meta_Sym_betaS(v_e_706_, v___x_719_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
}
else
{
lean_dec_ref(v_e_706_);
struct lean_results_1 _res = {v___y_715_, v___y_716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0___boxed(lean_object* v_e_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_e_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(lean_object* v_e_731_){
_start:
{
lean_object* v___x_736_; uint8_t v___x_737_; 
v___x_736_ = l_Lean_Expr_cleanupAnnotations(v_e_731_);
v___x_737_ = l_Lean_Expr_isApp(v___x_736_);
if (v___x_737_ == 0)
{
lean_dec_ref(v___x_736_);
goto v___jp_733_;
}
else
{
lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_738_ = l_Lean_Expr_appFnCleanup___redArg(v___x_736_);
v___x_739_ = l_Lean_Expr_isApp(v___x_738_);
if (v___x_739_ == 0)
{
lean_dec_ref(v___x_738_);
lean_dec_ref(v___x_736_);
goto v___jp_733_;
}
else
{
lean_object* v___x_740_; lean_object* v___x_741_; uint8_t v___x_742_; 
v___x_740_ = l_Lean_Expr_appFnCleanup___redArg(v___x_738_);
v___x_741_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__23));
v___x_742_ = l_Lean_Expr_isConstOf(v___x_740_, v___x_741_);
lean_dec_ref(v___x_740_);
if (v___x_742_ == 0)
{
lean_dec_ref(v___x_738_);
lean_dec_ref(v___x_736_);
goto v___jp_733_;
}
else
{
lean_object* v_arg_743_; lean_object* v_arg_744_; lean_object* v___y_746_; 
v_arg_743_ = lean_ctor_get(v___x_736_, 1);
lean_inc_ref(v_arg_743_);
lean_dec_ref(v___x_736_);
v_arg_744_ = lean_ctor_get(v___x_738_, 1);
lean_inc_ref(v_arg_744_);
lean_dec_ref(v___x_738_);
if (lean_ptr_tag(v_arg_743_) == 6)
{
lean_object* v_binderName_751_; 
v_binderName_751_ = lean_ctor_get(v_arg_743_, 0);
lean_inc(v_binderName_751_);
v___y_746_ = v_binderName_751_;
goto v___jp_745_;
}
else
{
lean_object* v___x_752_; 
v___x_752_ = lean_box(0);
v___y_746_ = v___x_752_;
goto v___jp_745_;
}
v___jp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; uint8_t v_tag_750_; 
v___x_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_747_, 0, v_arg_743_);
lean_ctor_set(v___x_747_, 1, v___y_746_);
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v_arg_744_);
lean_ctor_set(v___x_748_, 1, v___x_747_);
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_749_, v_tag_750_};
return _res;
}
}
}
}
v___jp_733_:
{
lean_object* v___x_734_; uint8_t v_tag_735_; 
v___x_734_ = lean_box(0);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg___boxed(lean_object* v_e_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_e_753_);
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
lean_dec_ref(v_e_753_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(lean_object* v_e_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_e_756_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___boxed(lean_object* v_e_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
lean_object* v_res_774_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(v_e_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_);
v_res_774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_774_, 0, _res.v0);
}
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec_ref(v_e_766_);
return v_res_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(lean_object* v_x_775_, uint8_t v_bi_776_, lean_object* v_t_777_, lean_object* v_b_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
lean_object* v___y_787_; lean_object* v___x_791_; uint8_t v_debug_792_; 
v___x_791_ = lean_st_ref_get(v___y_780_);
v_debug_792_ = lean_ctor_get_uint8(v___x_791_, sizeof(void*)*13);
lean_dec(v___x_791_);
if (v_debug_792_ == 0)
{
v___y_787_ = v___y_780_;
goto v___jp_786_;
}
else
{
lean_object* v___y_793_; uint8_t v___y_794_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_777_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
lean_object* v___y_795_; uint8_t v___y_796_; 
lean_dec(v___y_793_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
lean_dec(v___y_795_);
v___y_787_ = v___y_780_;
goto v___jp_786_;
}
else
{
uint8_t v_tag_797_; 
lean_dec_ref(v_b_778_);
lean_dec_ref(v_t_777_);
lean_dec(v_x_775_);
v_tag_797_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_797_};
return _res;
}
}
else
{
uint8_t v_tag_798_; 
lean_dec_ref(v_b_778_);
lean_dec_ref(v_t_777_);
lean_dec(v_x_775_);
v_tag_798_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_798_};
return _res;
}
}
v___jp_786_:
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_Expr_lam___override(v_x_775_, v_t_777_, v_b_778_, v_bi_776_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_788_, v___y_787_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg___boxed(lean_object* v_x_799_, lean_object* v_bi_800_, lean_object* v_t_801_, lean_object* v_b_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
uint8_t v_bi_boxed_810_; lean_object* v_res_811_; 
v_bi_boxed_810_ = lean_unbox(v_bi_800_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_x_799_, v_bi_boxed_810_, v_t_801_, v_b_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
return v_res_811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(lean_object* v_x_812_, uint8_t v_bi_813_, lean_object* v_t_814_, lean_object* v_b_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_x_812_, v_bi_813_, v_t_814_, v_b_815_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___boxed(lean_object* v_x_828_, lean_object* v_bi_829_, lean_object* v_t_830_, lean_object* v_b_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
uint8_t v_bi_boxed_842_; lean_object* v_res_843_; 
v_bi_boxed_842_ = lean_unbox(v_bi_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(v_x_828_, v_bi_boxed_842_, v_t_830_, v_b_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
v_res_843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_843_, 0, _res.v0);
}
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
return v_res_843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullExists___lam__0(lean_object* v_arg_844_, lean_object* v_q_u03b1_845_, lean_object* v_qb_846_, lean_object* v_qBinderName_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
lean_object* v___y_855_; uint8_t v___y_856_; 
lean_inc_ref(v_q_u03b1_845_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_q_u03b1_845_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_855_ = _res.v0;
v___y_856_ = _res.v1;
}
if (v___y_856_ == 0)
{
if (lean_obj_tag(v___y_855_) == 1)
{
lean_object* v_val_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
v_val_857_ = lean_ctor_get(v___y_855_, 0);
lean_inc(v_val_857_);
lean_dec_ref_known(v___y_855_, 1);
lean_inc_ref(v_q_u03b1_845_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_q_u03b1_845_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
lean_object* v___y_860_; uint8_t v___y_861_; 
lean_inc_ref(v_qb_846_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_qb_846_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
if (v___y_861_ == 0)
{
lean_object* v___y_862_; uint8_t v___y_863_; 
lean_inc_ref(v_arg_844_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_860_, v_arg_844_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_862_ = _res.v0;
v___y_863_ = _res.v1;
}
if (v___y_863_ == 0)
{
uint8_t v___x_864_; lean_object* v___y_865_; uint8_t v___y_866_; 
v___x_864_ = 0;
lean_inc_ref(v_q_u03b1_845_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_qBinderName_847_, v___x_864_, v_q_u03b1_845_, v___y_862_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_object* v___y_867_; uint8_t v___y_868_; 
lean_inc_ref(v_q_u03b1_845_);
lean_inc(v___y_858_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_858_, v_q_u03b1_845_, v___y_865_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v___x_874_; lean_object* v___x_875_; uint8_t v_tag_876_; 
v___x_869_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__29));
v___x_870_ = lean_box(0);
v___x_871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_871_, 0, v___y_858_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v___x_872_ = l_Lean_mkConst(v___x_869_, v___x_871_);
v___x_873_ = l_Lean_mkApp4(v___x_872_, v_q_u03b1_845_, v_val_857_, v_qb_846_, v_arg_844_);
v___x_874_ = 0;
v___x_875_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_875_, 0, v___y_867_);
lean_ctor_set(v___x_875_, 1, v___x_873_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*2, v___x_874_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*2 + 1, v___x_874_);
v_tag_876_ = 0;
struct lean_results_1 _res = {v___x_875_, v_tag_876_};
return _res;
}
else
{
uint8_t v_tag_877_; 
lean_dec(v___y_858_);
lean_dec(v_val_857_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_867_, v_tag_877_};
return _res;
}
}
else
{
uint8_t v_tag_878_; 
lean_dec(v___y_858_);
lean_dec(v_val_857_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_878_ = 1;
struct lean_results_1 _res = {v___y_865_, v_tag_878_};
return _res;
}
}
else
{
uint8_t v_tag_879_; 
lean_dec(v___y_858_);
lean_dec(v_val_857_);
lean_dec(v_qBinderName_847_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_879_ = 1;
struct lean_results_1 _res = {v___y_862_, v_tag_879_};
return _res;
}
}
else
{
uint8_t v_tag_880_; 
lean_dec(v___y_858_);
lean_dec(v_val_857_);
lean_dec(v_qBinderName_847_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_880_ = 1;
struct lean_results_1 _res = {v___y_860_, v_tag_880_};
return _res;
}
}
else
{
uint8_t v_tag_881_; 
lean_dec(v_val_857_);
lean_dec(v_qBinderName_847_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_881_ = 1;
struct lean_results_1 _res = {v___y_858_, v_tag_881_};
return _res;
}
}
else
{
lean_object* v___x_882_; uint8_t v_tag_883_; 
lean_dec(v___y_855_);
lean_dec(v_qBinderName_847_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v___x_882_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_883_ = 0;
struct lean_results_1 _res = {v___x_882_, v_tag_883_};
return _res;
}
}
else
{
uint8_t v_tag_884_; 
lean_dec(v_qBinderName_847_);
lean_dec_ref(v_qb_846_);
lean_dec_ref(v_q_u03b1_845_);
lean_dec_ref(v_arg_844_);
v_tag_884_ = 1;
struct lean_results_1 _res = {v___y_855_, v_tag_884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0___boxed(lean_object* v_arg_885_, lean_object* v_q_u03b1_886_, lean_object* v_qb_887_, lean_object* v_qBinderName_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
lean_object* v_res_896_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_885_, v_q_u03b1_886_, v_qb_887_, v_qBinderName_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
return v_res_896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullExists(lean_object* v_e_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v___y_911_; uint8_t v___y_912_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_897_, v_a_904_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_913_ = l_Lean_Expr_cleanupAnnotations(v___y_911_);
lean_dec(v___y_911_);
v___x_914_ = l_Lean_Expr_isApp(v___x_913_);
if (v___x_914_ == 0)
{
lean_dec_ref(v___x_913_);
goto v___jp_908_;
}
else
{
lean_object* v___x_915_; uint8_t v___x_916_; 
v___x_915_ = l_Lean_Expr_appFnCleanup___redArg(v___x_913_);
v___x_916_ = l_Lean_Expr_isApp(v___x_915_);
if (v___x_916_ == 0)
{
lean_dec_ref(v___x_915_);
lean_dec_ref(v___x_913_);
goto v___jp_908_;
}
else
{
lean_object* v_arg_917_; lean_object* v_arg_918_; lean_object* v_r_u03b1_920_; lean_object* v_rb_921_; lean_object* v_rBinderName_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v___x_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v_arg_917_ = lean_ctor_get(v___x_913_, 1);
lean_inc_ref(v_arg_917_);
lean_dec_ref(v___x_913_);
v_arg_918_ = lean_ctor_get(v___x_915_, 1);
lean_inc_ref(v_arg_918_);
v___x_959_ = l_Lean_Expr_appFnCleanup___redArg(v___x_915_);
lean_dec_ref(v___x_915_);
v___x_960_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_961_ = l_Lean_Expr_isConstOf(v___x_959_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_962_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_963_ = l_Lean_Expr_isConstOf(v___x_959_, v___x_962_);
lean_dec_ref(v___x_959_);
if (v___x_963_ == 0)
{
lean_dec_ref(v_arg_918_);
lean_dec_ref(v_arg_917_);
goto v___jp_908_;
}
else
{
lean_object* v___y_964_; uint8_t v___y_965_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_918_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (lean_obj_tag(v___y_964_) == 1)
{
lean_object* v_val_966_; lean_object* v_snd_967_; lean_object* v_fst_968_; lean_object* v_fst_969_; lean_object* v_snd_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_999_; 
lean_dec_ref(v_arg_918_);
v_val_966_ = lean_ctor_get(v___y_964_, 0);
lean_inc(v_val_966_);
lean_dec_ref_known(v___y_964_, 1);
v_snd_967_ = lean_ctor_get(v_val_966_, 1);
lean_inc(v_snd_967_);
v_fst_968_ = lean_ctor_get(v_val_966_, 0);
lean_inc(v_fst_968_);
lean_dec(v_val_966_);
v_fst_969_ = lean_ctor_get(v_snd_967_, 0);
v_snd_970_ = lean_ctor_get(v_snd_967_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v_snd_967_);
if (v_isSharedCheck_999_ == 0)
{
v___x_972_ = v_snd_967_;
v_isShared_973_ = v_isSharedCheck_999_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_snd_970_);
lean_inc(v_fst_969_);
lean_dec(v_snd_967_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_999_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___y_974_; uint8_t v___y_975_; 
lean_inc(v_fst_968_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_968_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
lean_object* v___y_976_; uint8_t v___y_977_; 
lean_inc(v_fst_969_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_969_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_object* v___y_978_; uint8_t v___y_979_; 
lean_inc_ref(v_arg_917_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v___y_976_, v_arg_917_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
if (v___y_979_ == 0)
{
uint8_t v___x_980_; lean_object* v___y_981_; uint8_t v___y_982_; 
v___x_980_ = 0;
lean_inc(v_fst_968_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_970_, v___x_980_, v_fst_968_, v___y_978_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
if (v___y_982_ == 0)
{
lean_object* v___y_983_; uint8_t v___y_984_; 
lean_inc(v_fst_968_);
lean_inc(v___y_974_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_974_, v_fst_968_, v___y_981_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_988_; 
v___x_985_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__31));
v___x_986_ = lean_box(0);
if (v_isShared_973_ == 0)
{
lean_ctor_set_tag(v___x_972_, 1);
lean_ctor_set(v___x_972_, 1, v___x_986_);
lean_ctor_set(v___x_972_, 0, v___y_974_);
v___x_988_ = v___x_972_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v___y_974_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___x_986_);
v___x_988_ = v_reuseFailAlloc_993_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v_tag_992_; 
v___x_989_ = l_Lean_mkConst(v___x_985_, v___x_988_);
v___x_990_ = l_Lean_mkApp3(v___x_989_, v_fst_968_, v_fst_969_, v_arg_917_);
v___x_991_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_991_, 0, v___y_983_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
lean_ctor_set_uint8(v___x_991_, sizeof(void*)*2, v___x_961_);
lean_ctor_set_uint8(v___x_991_, sizeof(void*)*2 + 1, v___x_961_);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
else
{
uint8_t v_tag_994_; 
lean_dec(v___y_974_);
lean_del_object(v___x_972_);
lean_dec(v_fst_969_);
lean_dec(v_fst_968_);
lean_dec_ref(v_arg_917_);
v_tag_994_ = 1;
struct lean_results_1 _res = {v___y_983_, v_tag_994_};
return _res;
}
}
else
{
uint8_t v_tag_995_; 
lean_dec(v___y_974_);
lean_del_object(v___x_972_);
lean_dec(v_fst_969_);
lean_dec(v_fst_968_);
lean_dec_ref(v_arg_917_);
v_tag_995_ = 1;
struct lean_results_1 _res = {v___y_981_, v_tag_995_};
return _res;
}
}
else
{
uint8_t v_tag_996_; 
lean_dec(v___y_974_);
lean_del_object(v___x_972_);
lean_dec(v_snd_970_);
lean_dec(v_fst_969_);
lean_dec(v_fst_968_);
lean_dec_ref(v_arg_917_);
v_tag_996_ = 1;
struct lean_results_1 _res = {v___y_978_, v_tag_996_};
return _res;
}
}
else
{
uint8_t v_tag_997_; 
lean_dec(v___y_974_);
lean_del_object(v___x_972_);
lean_dec(v_snd_970_);
lean_dec(v_fst_969_);
lean_dec(v_fst_968_);
lean_dec_ref(v_arg_917_);
v_tag_997_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_997_};
return _res;
}
}
else
{
uint8_t v_tag_998_; 
lean_del_object(v___x_972_);
lean_dec(v_snd_970_);
lean_dec(v_fst_969_);
lean_dec(v_fst_968_);
lean_dec_ref(v_arg_917_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_974_, v_tag_998_};
return _res;
}
}
}
else
{
lean_object* v___y_1000_; uint8_t v___y_1001_; 
lean_dec(v___y_964_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_917_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
lean_dec_ref(v_arg_917_);
if (lean_obj_tag(v___y_1000_) == 1)
{
lean_object* v_val_1002_; lean_object* v_snd_1003_; lean_object* v_fst_1004_; lean_object* v_fst_1005_; lean_object* v_snd_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1035_; 
v_val_1002_ = lean_ctor_get(v___y_1000_, 0);
lean_inc(v_val_1002_);
lean_dec_ref_known(v___y_1000_, 1);
v_snd_1003_ = lean_ctor_get(v_val_1002_, 1);
lean_inc(v_snd_1003_);
v_fst_1004_ = lean_ctor_get(v_val_1002_, 0);
lean_inc(v_fst_1004_);
lean_dec(v_val_1002_);
v_fst_1005_ = lean_ctor_get(v_snd_1003_, 0);
v_snd_1006_ = lean_ctor_get(v_snd_1003_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_snd_1003_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1008_ = v_snd_1003_;
v_isShared_1009_ = v_isSharedCheck_1035_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_snd_1006_);
lean_inc(v_fst_1005_);
lean_dec(v_snd_1003_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1035_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___y_1010_; uint8_t v___y_1011_; 
lean_inc(v_fst_1004_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1004_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
if (v___y_1011_ == 0)
{
lean_object* v___y_1012_; uint8_t v___y_1013_; 
lean_inc(v_fst_1005_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1005_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
if (v___y_1013_ == 0)
{
lean_object* v___y_1014_; uint8_t v___y_1015_; 
lean_inc_ref(v_arg_918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_arg_918_, v___y_1012_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1014_ = _res.v0;
v___y_1015_ = _res.v1;
}
if (v___y_1015_ == 0)
{
uint8_t v___x_1016_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
v___x_1016_ = 0;
lean_inc(v_fst_1004_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_1006_, v___x_1016_, v_fst_1004_, v___y_1014_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
if (v___y_1018_ == 0)
{
lean_object* v___y_1019_; uint8_t v___y_1020_; 
lean_inc(v_fst_1004_);
lean_inc(v___y_1010_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_1010_, v_fst_1004_, v___y_1017_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
if (v___y_1020_ == 0)
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1024_; 
v___x_1021_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__33));
v___x_1022_ = lean_box(0);
if (v_isShared_1009_ == 0)
{
lean_ctor_set_tag(v___x_1008_, 1);
lean_ctor_set(v___x_1008_, 1, v___x_1022_);
lean_ctor_set(v___x_1008_, 0, v___y_1010_);
v___x_1024_ = v___x_1008_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___y_1010_);
lean_ctor_set(v_reuseFailAlloc_1029_, 1, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v_tag_1028_; 
v___x_1025_ = l_Lean_mkConst(v___x_1021_, v___x_1024_);
v___x_1026_ = l_Lean_mkApp3(v___x_1025_, v_fst_1004_, v_arg_918_, v_fst_1005_);
v___x_1027_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1027_, 0, v___y_1019_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*2, v___x_961_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*2 + 1, v___x_961_);
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
}
else
{
uint8_t v_tag_1030_; 
lean_dec(v___y_1010_);
lean_del_object(v___x_1008_);
lean_dec(v_fst_1005_);
lean_dec(v_fst_1004_);
lean_dec_ref(v_arg_918_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_1019_, v_tag_1030_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
lean_dec(v___y_1010_);
lean_del_object(v___x_1008_);
lean_dec(v_fst_1005_);
lean_dec(v_fst_1004_);
lean_dec_ref(v_arg_918_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1017_, v_tag_1031_};
return _res;
}
}
else
{
uint8_t v_tag_1032_; 
lean_dec(v___y_1010_);
lean_del_object(v___x_1008_);
lean_dec(v_snd_1006_);
lean_dec(v_fst_1005_);
lean_dec(v_fst_1004_);
lean_dec_ref(v_arg_918_);
v_tag_1032_ = 1;
struct lean_results_1 _res = {v___y_1014_, v_tag_1032_};
return _res;
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec(v___y_1010_);
lean_del_object(v___x_1008_);
lean_dec(v_snd_1006_);
lean_dec(v_fst_1005_);
lean_dec(v_fst_1004_);
lean_dec_ref(v_arg_918_);
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_1012_, v_tag_1033_};
return _res;
}
}
else
{
uint8_t v_tag_1034_; 
lean_del_object(v___x_1008_);
lean_dec(v_snd_1006_);
lean_dec(v_fst_1005_);
lean_dec(v_fst_1004_);
lean_dec_ref(v_arg_918_);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1010_, v_tag_1034_};
return _res;
}
}
}
else
{
lean_object* v___x_1036_; uint8_t v_tag_1037_; 
lean_dec(v___y_1000_);
lean_dec_ref(v_arg_918_);
v___x_1036_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1036_, 0, v___x_961_);
lean_ctor_set_uint8(v___x_1036_, 1, v___x_961_);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___x_1036_, v_tag_1037_};
return _res;
}
}
}
}
else
{
lean_object* v___y_1038_; uint8_t v___y_1039_; lean_object* v___y_1040_; uint8_t v___y_1041_; 
lean_dec_ref(v___x_959_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_918_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_917_);
v___y_1040_ = _res.v0;
v___y_1041_ = _res.v1;
}
if (!lean_is_scalar(v___y_1038_))
{
lean_object* v_val_1049_; lean_object* v_snd_1050_; 
v_val_1049_ = lean_ctor_get(v___y_1038_, 0);
lean_inc(v_val_1049_);
lean_dec_ref_known(v___y_1038_, 1);
v_snd_1050_ = lean_ctor_get(v_val_1049_, 1);
lean_inc(v_snd_1050_);
if (!lean_is_scalar(v___y_1040_))
{
lean_object* v_val_1056_; lean_object* v_snd_1057_; lean_object* v_fst_1058_; lean_object* v_fst_1059_; lean_object* v_snd_1060_; lean_object* v_fst_1061_; lean_object* v_fst_1062_; lean_object* v_snd_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1099_; 
v_val_1056_ = lean_ctor_get(v___y_1040_, 0);
lean_inc(v_val_1056_);
lean_dec_ref_known(v___y_1040_, 1);
v_snd_1057_ = lean_ctor_get(v_val_1056_, 1);
lean_inc(v_snd_1057_);
v_fst_1058_ = lean_ctor_get(v_val_1049_, 0);
lean_inc(v_fst_1058_);
lean_dec(v_val_1049_);
v_fst_1059_ = lean_ctor_get(v_snd_1050_, 0);
lean_inc(v_fst_1059_);
v_snd_1060_ = lean_ctor_get(v_snd_1050_, 1);
lean_inc(v_snd_1060_);
lean_dec(v_snd_1050_);
v_fst_1061_ = lean_ctor_get(v_val_1056_, 0);
lean_inc(v_fst_1061_);
lean_dec(v_val_1056_);
v_fst_1062_ = lean_ctor_get(v_snd_1057_, 0);
v_snd_1063_ = lean_ctor_get(v_snd_1057_, 1);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_snd_1057_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1065_ = v_snd_1057_;
v_isShared_1066_ = v_isSharedCheck_1099_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_snd_1063_);
lean_inc(v_fst_1062_);
lean_dec(v_snd_1057_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1099_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
uint8_t v___x_1067_; 
v___x_1067_ = lean_expr_eqv(v_fst_1058_, v_fst_1061_);
if (v___x_1067_ == 0)
{
lean_object* v___y_1068_; uint8_t v___y_1069_; 
lean_del_object(v___x_1065_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_917_, v_fst_1058_, v_fst_1059_, v_snd_1060_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
if (lean_obj_tag(v___y_1068_) == 0)
{
lean_dec_ref_known(v___y_1068_, 0);
v_r_u03b1_920_ = v_fst_1061_;
v_rb_921_ = v_fst_1062_;
v_rBinderName_922_ = v_snd_1063_;
v___y_923_ = v_a_901_;
v___y_924_ = v_a_902_;
v___y_925_ = v_a_903_;
v___y_926_ = v_a_904_;
v___y_927_ = v_a_905_;
v___y_928_ = v_a_906_;
goto v___jp_919_;
}
else
{
lean_dec(v_snd_1063_);
lean_dec(v_fst_1062_);
lean_dec(v_fst_1061_);
lean_dec_ref(v_arg_918_);
struct lean_results_1 _res = {v___y_1068_, v___y_1069_};
return _res;
}
}
else
{
lean_dec(v_snd_1063_);
lean_dec(v_fst_1062_);
lean_dec(v_fst_1061_);
lean_dec_ref(v_arg_918_);
struct lean_results_1 _res = {v___y_1068_, v___y_1069_};
return _res;
}
}
else
{
uint8_t v___x_1070_; lean_object* v___y_1071_; uint8_t v___y_1072_; 
lean_dec(v_snd_1063_);
lean_dec(v_fst_1061_);
lean_dec_ref(v_arg_918_);
lean_dec_ref(v_arg_917_);
v___x_1070_ = 0;
lean_inc(v_fst_1058_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1058_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_object* v___y_1073_; uint8_t v___y_1074_; 
lean_inc(v_fst_1059_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1059_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
if (v___y_1074_ == 0)
{
lean_object* v___y_1075_; uint8_t v___y_1076_; 
lean_inc(v_fst_1062_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1062_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
if (v___y_1076_ == 0)
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v___y_1073_, v___y_1075_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
uint8_t v___x_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; 
v___x_1079_ = 0;
lean_inc(v_fst_1058_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_1060_, v___x_1079_, v_fst_1058_, v___y_1077_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1080_ = _res.v0;
v___y_1081_ = _res.v1;
}
if (v___y_1081_ == 0)
{
lean_object* v___y_1082_; uint8_t v___y_1083_; 
lean_inc(v_fst_1058_);
lean_inc(v___y_1071_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_1071_, v_fst_1058_, v___y_1080_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1084_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__25));
v___x_1085_ = lean_box(0);
if (v_isShared_1066_ == 0)
{
lean_ctor_set_tag(v___x_1065_, 1);
lean_ctor_set(v___x_1065_, 1, v___x_1085_);
lean_ctor_set(v___x_1065_, 0, v___y_1071_);
v___x_1087_ = v___x_1065_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___y_1071_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v_tag_1091_; 
v___x_1088_ = l_Lean_mkConst(v___x_1084_, v___x_1087_);
v___x_1089_ = l_Lean_mkApp3(v___x_1088_, v_fst_1058_, v_fst_1059_, v_fst_1062_);
v___x_1090_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1090_, 0, v___y_1082_);
lean_ctor_set(v___x_1090_, 1, v___x_1089_);
lean_ctor_set_uint8(v___x_1090_, sizeof(void*)*2, v___x_1070_);
lean_ctor_set_uint8(v___x_1090_, sizeof(void*)*2 + 1, v___x_1070_);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v___x_1090_, v_tag_1091_};
return _res;
}
}
else
{
uint8_t v_tag_1093_; 
lean_dec(v___y_1071_);
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1093_};
return _res;
}
}
else
{
uint8_t v_tag_1094_; 
lean_dec(v___y_1071_);
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1094_ = 1;
struct lean_results_1 _res = {v___y_1080_, v_tag_1094_};
return _res;
}
}
else
{
uint8_t v_tag_1095_; 
lean_dec(v___y_1071_);
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_snd_1060_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1095_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1095_};
return _res;
}
}
else
{
uint8_t v_tag_1096_; 
lean_dec(v___y_1073_);
lean_dec(v___y_1071_);
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_snd_1060_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1096_ = 1;
struct lean_results_1 _res = {v___y_1075_, v_tag_1096_};
return _res;
}
}
else
{
uint8_t v_tag_1097_; 
lean_dec(v___y_1071_);
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_snd_1060_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1097_ = 1;
struct lean_results_1 _res = {v___y_1073_, v_tag_1097_};
return _res;
}
}
else
{
uint8_t v_tag_1098_; 
lean_del_object(v___x_1065_);
lean_dec(v_fst_1062_);
lean_dec(v_snd_1060_);
lean_dec(v_fst_1059_);
lean_dec(v_fst_1058_);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___y_1071_, v_tag_1098_};
return _res;
}
}
}
}
else
{
lean_object* v_fst_1051_; lean_object* v_fst_1052_; lean_object* v_snd_1053_; 
lean_dec_ref(v_arg_918_);
v_fst_1051_ = lean_ctor_get(v_val_1049_, 0);
lean_inc(v_fst_1051_);
lean_dec(v_val_1049_);
v_fst_1052_ = lean_ctor_get(v_snd_1050_, 0);
lean_inc(v_fst_1052_);
v_snd_1053_ = lean_ctor_get(v_snd_1050_, 1);
lean_inc(v_snd_1053_);
lean_dec(v_snd_1050_);
return l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_917_, v_fst_1051_, v_fst_1052_, v_snd_1053_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
}
}
else
{
lean_dec_ref(v_arg_917_);
if (!lean_is_scalar(v___y_1040_))
{
lean_object* v_val_1044_; lean_object* v_snd_1045_; lean_object* v_fst_1046_; lean_object* v_fst_1047_; lean_object* v_snd_1048_; 
v_val_1044_ = lean_ctor_get(v___y_1040_, 0);
lean_inc(v_val_1044_);
lean_dec_ref_known(v___y_1040_, 1);
v_snd_1045_ = lean_ctor_get(v_val_1044_, 1);
lean_inc(v_snd_1045_);
v_fst_1046_ = lean_ctor_get(v_val_1044_, 0);
lean_inc(v_fst_1046_);
lean_dec(v_val_1044_);
v_fst_1047_ = lean_ctor_get(v_snd_1045_, 0);
lean_inc(v_fst_1047_);
v_snd_1048_ = lean_ctor_get(v_snd_1045_, 1);
lean_inc(v_snd_1048_);
lean_dec(v_snd_1045_);
v_r_u03b1_920_ = v_fst_1046_;
v_rb_921_ = v_fst_1047_;
v_rBinderName_922_ = v_snd_1048_;
v___y_923_ = v_a_901_;
v___y_924_ = v_a_902_;
v___y_925_ = v_a_903_;
v___y_926_ = v_a_904_;
v___y_927_ = v_a_905_;
v___y_928_ = v_a_906_;
goto v___jp_919_;
}
else
{
lean_object* v___x_1042_; uint8_t v_tag_1043_; 
lean_dec_ref(v_arg_918_);
v___x_1042_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1043_};
return _res;
}
}
}
v___jp_919_:
{
lean_object* v___y_929_; uint8_t v___y_930_; 
lean_inc_ref(v_r_u03b1_920_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_r_u03b1_920_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
if (v___y_930_ == 0)
{
if (lean_obj_tag(v___y_929_) == 1)
{
lean_object* v_val_931_; lean_object* v___y_932_; uint8_t v___y_933_; 
v_val_931_ = lean_ctor_get(v___y_929_, 0);
lean_inc(v_val_931_);
lean_dec_ref_known(v___y_929_, 1);
lean_inc_ref(v_r_u03b1_920_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_r_u03b1_920_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_object* v___y_934_; uint8_t v___y_935_; 
lean_inc_ref(v_rb_921_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_rb_921_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
if (v___y_935_ == 0)
{
lean_object* v___y_936_; uint8_t v___y_937_; 
lean_inc_ref(v_arg_918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_918_, v___y_934_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_936_ = _res.v0;
v___y_937_ = _res.v1;
}
if (v___y_937_ == 0)
{
uint8_t v___x_938_; lean_object* v___y_939_; uint8_t v___y_940_; 
v___x_938_ = 0;
lean_inc_ref(v_r_u03b1_920_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_rBinderName_922_, v___x_938_, v_r_u03b1_920_, v___y_936_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
if (v___y_940_ == 0)
{
lean_object* v___y_941_; uint8_t v___y_942_; 
lean_inc_ref(v_r_u03b1_920_);
lean_inc(v___y_932_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkExistsS(v___y_932_, v_r_u03b1_920_, v___y_939_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_941_ = _res.v0;
v___y_942_ = _res.v1;
}
if (v___y_942_ == 0)
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; uint8_t v___x_948_; lean_object* v___x_949_; uint8_t v_tag_950_; 
v___x_943_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__27));
v___x_944_ = lean_box(0);
v___x_945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_945_, 0, v___y_932_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = l_Lean_mkConst(v___x_943_, v___x_945_);
v___x_947_ = l_Lean_mkApp4(v___x_946_, v_r_u03b1_920_, v_val_931_, v_arg_918_, v_rb_921_);
v___x_948_ = 0;
v___x_949_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_949_, 0, v___y_941_);
lean_ctor_set(v___x_949_, 1, v___x_947_);
lean_ctor_set_uint8(v___x_949_, sizeof(void*)*2, v___x_948_);
lean_ctor_set_uint8(v___x_949_, sizeof(void*)*2 + 1, v___x_948_);
v_tag_950_ = 0;
struct lean_results_1 _res = {v___x_949_, v_tag_950_};
return _res;
}
else
{
uint8_t v_tag_951_; 
lean_dec(v___y_932_);
lean_dec(v_val_931_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_941_, v_tag_951_};
return _res;
}
}
else
{
uint8_t v_tag_952_; 
lean_dec(v___y_932_);
lean_dec(v_val_931_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___y_939_, v_tag_952_};
return _res;
}
}
else
{
uint8_t v_tag_953_; 
lean_dec(v___y_932_);
lean_dec(v_val_931_);
lean_dec(v_rBinderName_922_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_953_ = 1;
struct lean_results_1 _res = {v___y_936_, v_tag_953_};
return _res;
}
}
else
{
uint8_t v_tag_954_; 
lean_dec(v___y_932_);
lean_dec(v_val_931_);
lean_dec(v_rBinderName_922_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_954_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_954_};
return _res;
}
}
else
{
uint8_t v_tag_955_; 
lean_dec(v_val_931_);
lean_dec(v_rBinderName_922_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_955_ = 1;
struct lean_results_1 _res = {v___y_932_, v_tag_955_};
return _res;
}
}
else
{
lean_object* v___x_956_; uint8_t v_tag_957_; 
lean_dec(v___y_929_);
lean_dec(v_rBinderName_922_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v___x_956_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_957_ = 0;
struct lean_results_1 _res = {v___x_956_, v_tag_957_};
return _res;
}
}
else
{
uint8_t v_tag_958_; 
lean_dec(v_rBinderName_922_);
lean_dec_ref(v_rb_921_);
lean_dec_ref(v_r_u03b1_920_);
lean_dec_ref(v_arg_918_);
v_tag_958_ = 1;
struct lean_results_1 _res = {v___y_929_, v_tag_958_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1100_; 
v_tag_1100_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_1100_};
return _res;
}
v___jp_908_:
{
lean_object* v___x_909_; uint8_t v_tag_910_; 
v___x_909_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_909_, v_tag_910_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object* v_e_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_){
_start:
{
lean_object* v_res_1112_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullExists(v_e_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
lean_dec(v_a_1108_);
lean_dec_ref(v_a_1107_);
lean_dec(v_a_1106_);
lean_dec_ref(v_a_1105_);
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
return v_res_1112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(lean_object* v_e_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
if (lean_ptr_tag(v_e_1113_) == 7)
{
lean_object* v_binderName_1119_; lean_object* v_binderType_1120_; lean_object* v_body_1121_; uint8_t v_binderInfo_1122_; lean_object* v___y_1123_; uint8_t v___y_1124_; 
v_binderName_1119_ = lean_ctor_get(v_e_1113_, 0);
lean_inc(v_binderName_1119_);
v_binderType_1120_ = lean_ctor_get(v_e_1113_, 1);
lean_inc_ref_n(v_binderType_1120_, 2);
v_body_1121_ = lean_ctor_get(v_e_1113_, 2);
lean_inc_ref(v_body_1121_);
v_binderInfo_1122_ = lean_ctor_get_uint8(v_e_1113_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1113_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1120_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_);
v___y_1123_ = _res.v0;
v___y_1124_ = _res.v1;
}
if (v___y_1124_ == 0)
{
uint8_t v___x_1132_; 
v___x_1132_ = l_Lean_Expr_hasLooseBVars(v_body_1121_);
if (v___x_1132_ == 0)
{
uint8_t v___x_1133_; 
v___x_1133_ = lean_unbox(v___y_1123_);
lean_dec(v___y_1123_);
if (v___x_1133_ == 0)
{
goto v___jp_1125_;
}
else
{
lean_object* v___x_1134_; uint8_t v_tag_1135_; 
lean_dec_ref(v_body_1121_);
lean_dec_ref(v_binderType_1120_);
lean_dec(v_binderName_1119_);
v___x_1134_ = lean_box(0);
v_tag_1135_ = 0;
struct lean_results_1 _res = {v___x_1134_, v_tag_1135_};
return _res;
}
}
else
{
lean_dec(v___y_1123_);
goto v___jp_1125_;
}
v___jp_1125_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; uint8_t v_tag_1131_; 
v___x_1126_ = lean_box(v_binderInfo_1122_);
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v_body_1121_);
lean_ctor_set(v___x_1127_, 1, v___x_1126_);
v___x_1128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1128_, 0, v_binderType_1120_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
v___x_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1129_, 0, v_binderName_1119_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
v___x_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
v_tag_1131_ = 0;
struct lean_results_1 _res = {v___x_1130_, v_tag_1131_};
return _res;
}
}
else
{
uint8_t v_tag_1136_; 
lean_dec_ref(v_body_1121_);
lean_dec_ref(v_binderType_1120_);
lean_dec(v_binderName_1119_);
v_tag_1136_ = 1;
struct lean_results_1 _res = {v___y_1123_, v_tag_1136_};
return _res;
}
}
else
{
lean_object* v___x_1137_; uint8_t v_tag_1138_; 
lean_dec_ref(v_e_1113_);
v___x_1137_ = lean_box(0);
v_tag_1138_ = 0;
struct lean_results_1 _res = {v___x_1137_, v_tag_1138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg___boxed(lean_object* v_e_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_){
_start:
{
lean_object* v_res_1145_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_e_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v_a_1143_);
lean_dec_ref(v_a_1142_);
lean_dec(v_a_1141_);
lean_dec_ref(v_a_1140_);
return v_res_1145_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(lean_object* v_e_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_e_1146_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___boxed(lean_object* v_e_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v_res_1164_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(v_e_1156_, v_a_1157_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v_a_1162_);
lean_dec_ref(v_a_1161_);
lean_dec(v_a_1160_);
lean_dec_ref(v_a_1159_);
lean_dec(v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(lean_object* v_x_1165_, uint8_t v_bi_1166_, lean_object* v_t_1167_, lean_object* v_b_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
lean_object* v___y_1177_; lean_object* v___x_1181_; uint8_t v_debug_1182_; 
v___x_1181_ = lean_st_ref_get(v___y_1170_);
v_debug_1182_ = lean_ctor_get_uint8(v___x_1181_, sizeof(void*)*13);
lean_dec(v___x_1181_);
if (v_debug_1182_ == 0)
{
v___y_1177_ = v___y_1170_;
goto v___jp_1176_;
}
else
{
lean_object* v___y_1183_; uint8_t v___y_1184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1167_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v___y_1183_ = _res.v0;
v___y_1184_ = _res.v1;
}
if (v___y_1184_ == 0)
{
lean_object* v___y_1185_; uint8_t v___y_1186_; 
lean_dec(v___y_1183_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_dec(v___y_1185_);
v___y_1177_ = v___y_1170_;
goto v___jp_1176_;
}
else
{
uint8_t v_tag_1187_; 
lean_dec_ref(v_b_1168_);
lean_dec_ref(v_t_1167_);
lean_dec(v_x_1165_);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1187_};
return _res;
}
}
else
{
uint8_t v_tag_1188_; 
lean_dec_ref(v_b_1168_);
lean_dec_ref(v_t_1167_);
lean_dec(v_x_1165_);
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1183_, v_tag_1188_};
return _res;
}
}
v___jp_1176_:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_Expr_forallE___override(v_x_1165_, v_t_1167_, v_b_1168_, v_bi_1166_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1178_, v___y_1177_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0___boxed(lean_object* v_x_1189_, lean_object* v_bi_1190_, lean_object* v_t_1191_, lean_object* v_b_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
uint8_t v_bi_boxed_1200_; lean_object* v_res_1201_; 
v_bi_boxed_1200_ = lean_unbox(v_bi_1190_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_x_1189_, v_bi_boxed_1200_, v_t_1191_, v_b_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
v_res_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1201_, 0, _res.v0);
}
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
return v_res_1201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(lean_object* v_arg_1202_, uint8_t v___x_1203_, lean_object* v_qn_1204_, lean_object* v_q_u03b1_1205_, lean_object* v_qb_1206_, uint8_t v_qinfo_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
lean_object* v___y_1215_; uint8_t v___y_1216_; 
lean_inc_ref(v_q_u03b1_1205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_q_u03b1_1205_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
if (lean_obj_tag(v___y_1215_) == 1)
{
lean_object* v_val_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v_val_1217_ = lean_ctor_get(v___y_1215_, 0);
lean_inc(v_val_1217_);
lean_dec_ref_known(v___y_1215_, 1);
lean_inc_ref(v_q_u03b1_1205_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_q_u03b1_1205_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
lean_object* v___x_1220_; lean_object* v___y_1221_; uint8_t v___y_1222_; 
lean_inc_ref(v_qb_1206_);
lean_inc_ref(v_q_u03b1_1205_);
lean_inc(v_qn_1204_);
v___x_1220_ = l_Lean_mkLambda(v_qn_1204_, v_qinfo_1207_, v_q_u03b1_1205_, v_qb_1206_);
lean_inc_ref(v_arg_1202_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_qb_1206_, v_arg_1202_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
lean_object* v___y_1223_; uint8_t v___y_1224_; 
lean_inc_ref(v_q_u03b1_1205_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_qn_1204_, v_qinfo_1207_, v_q_u03b1_1205_, v___y_1221_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
if (v___y_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v_tag_1231_; 
v___x_1225_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__7));
v___x_1226_ = lean_box(0);
v___x_1227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___y_1218_);
lean_ctor_set(v___x_1227_, 1, v___x_1226_);
v___x_1228_ = l_Lean_mkConst(v___x_1225_, v___x_1227_);
v___x_1229_ = l_Lean_mkApp4(v___x_1228_, v_q_u03b1_1205_, v_val_1217_, v___x_1220_, v_arg_1202_);
v___x_1230_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1230_, 0, v___y_1223_);
lean_ctor_set(v___x_1230_, 1, v___x_1229_);
lean_ctor_set_uint8(v___x_1230_, sizeof(void*)*2, v___x_1203_);
lean_ctor_set_uint8(v___x_1230_, sizeof(void*)*2 + 1, v___x_1203_);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v___x_1230_, v_tag_1231_};
return _res;
}
else
{
uint8_t v_tag_1232_; 
lean_dec_ref(v___x_1220_);
lean_dec(v___y_1218_);
lean_dec(v_val_1217_);
lean_dec_ref(v_q_u03b1_1205_);
lean_dec_ref(v_arg_1202_);
v_tag_1232_ = 1;
struct lean_results_1 _res = {v___y_1223_, v_tag_1232_};
return _res;
}
}
else
{
uint8_t v_tag_1233_; 
lean_dec_ref(v___x_1220_);
lean_dec(v___y_1218_);
lean_dec(v_val_1217_);
lean_dec_ref(v_q_u03b1_1205_);
lean_dec(v_qn_1204_);
lean_dec_ref(v_arg_1202_);
v_tag_1233_ = 1;
struct lean_results_1 _res = {v___y_1221_, v_tag_1233_};
return _res;
}
}
else
{
uint8_t v_tag_1234_; 
lean_dec(v_val_1217_);
lean_dec_ref(v_qb_1206_);
lean_dec_ref(v_q_u03b1_1205_);
lean_dec(v_qn_1204_);
lean_dec_ref(v_arg_1202_);
v_tag_1234_ = 1;
struct lean_results_1 _res = {v___y_1218_, v_tag_1234_};
return _res;
}
}
else
{
lean_object* v___x_1235_; uint8_t v_tag_1236_; 
lean_dec(v___y_1215_);
lean_dec_ref(v_qb_1206_);
lean_dec_ref(v_q_u03b1_1205_);
lean_dec(v_qn_1204_);
lean_dec_ref(v_arg_1202_);
v___x_1235_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1235_, 0, v___x_1203_);
lean_ctor_set_uint8(v___x_1235_, 1, v___x_1203_);
v_tag_1236_ = 0;
struct lean_results_1 _res = {v___x_1235_, v_tag_1236_};
return _res;
}
}
else
{
uint8_t v_tag_1237_; 
lean_dec_ref(v_qb_1206_);
lean_dec_ref(v_q_u03b1_1205_);
lean_dec(v_qn_1204_);
lean_dec_ref(v_arg_1202_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0___boxed(lean_object* v_arg_1238_, lean_object* v___x_1239_, lean_object* v_qn_1240_, lean_object* v_q_u03b1_1241_, lean_object* v_qb_1242_, lean_object* v_qinfo_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
uint8_t v___x_28981__boxed_1251_; uint8_t v_qinfo_boxed_1252_; lean_object* v_res_1253_; 
v___x_28981__boxed_1251_ = lean_unbox(v___x_1239_);
v_qinfo_boxed_1252_ = lean_unbox(v_qinfo_1243_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1238_, v___x_28981__boxed_1251_, v_qn_1240_, v_q_u03b1_1241_, v_qb_1242_, v_qinfo_boxed_1252_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
v_res_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1253_, 0, _res.v0);
}
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
return v_res_1253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall___redArg(lean_object* v_e_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v___y_1265_; uint8_t v___y_1266_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1254_, v_a_1258_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = l_Lean_Expr_cleanupAnnotations(v___y_1265_);
lean_dec(v___y_1265_);
v___x_1268_ = l_Lean_Expr_isApp(v___x_1267_);
if (v___x_1268_ == 0)
{
lean_dec_ref(v___x_1267_);
goto v___jp_1262_;
}
else
{
lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1267_);
v___x_1270_ = l_Lean_Expr_isApp(v___x_1269_);
if (v___x_1270_ == 0)
{
lean_dec_ref(v___x_1269_);
lean_dec_ref(v___x_1267_);
goto v___jp_1262_;
}
else
{
lean_object* v_arg_1271_; lean_object* v_arg_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; lean_object* v_rn_1277_; lean_object* v_r_u03b1_1278_; lean_object* v_rb_1279_; uint8_t v_rinfo_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; 
v_arg_1271_ = lean_ctor_get(v___x_1267_, 1);
lean_inc_ref(v_arg_1271_);
lean_dec_ref(v___x_1267_);
v_arg_1272_ = lean_ctor_get(v___x_1269_, 1);
lean_inc_ref(v_arg_1272_);
v___x_1273_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1269_);
lean_dec_ref(v___x_1269_);
v___x_1274_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_1275_ = l_Lean_Expr_isConstOf(v___x_1273_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1310_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_1311_ = l_Lean_Expr_isConstOf(v___x_1273_, v___x_1310_);
lean_dec_ref(v___x_1273_);
if (v___x_1311_ == 0)
{
lean_dec_ref(v_arg_1272_);
lean_dec_ref(v_arg_1271_);
goto v___jp_1262_;
}
else
{
lean_object* v___y_1312_; uint8_t v___y_1313_; 
lean_inc_ref(v_arg_1272_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1272_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1312_ = _res.v0;
v___y_1313_ = _res.v1;
}
if (v___y_1313_ == 0)
{
lean_object* v___y_1314_; uint8_t v___y_1315_; 
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1271_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
if (!lean_is_scalar(v___y_1312_))
{
lean_object* v_val_1326_; lean_object* v_snd_1327_; lean_object* v_snd_1328_; 
v_val_1326_ = lean_ctor_get(v___y_1312_, 0);
lean_inc(v_val_1326_);
lean_dec_ref_known(v___y_1312_, 1);
v_snd_1327_ = lean_ctor_get(v_val_1326_, 1);
lean_inc(v_snd_1327_);
v_snd_1328_ = lean_ctor_get(v_snd_1327_, 1);
lean_inc(v_snd_1328_);
if (!lean_is_scalar(v___y_1314_))
{
lean_object* v_val_1336_; lean_object* v_snd_1337_; lean_object* v_snd_1338_; lean_object* v_fst_1339_; lean_object* v_fst_1340_; lean_object* v_fst_1341_; lean_object* v_snd_1342_; lean_object* v_fst_1343_; lean_object* v_fst_1344_; lean_object* v_fst_1345_; lean_object* v_snd_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1378_; 
v_val_1336_ = lean_ctor_get(v___y_1314_, 0);
lean_inc(v_val_1336_);
lean_dec_ref_known(v___y_1314_, 1);
v_snd_1337_ = lean_ctor_get(v_val_1336_, 1);
lean_inc(v_snd_1337_);
v_snd_1338_ = lean_ctor_get(v_snd_1337_, 1);
lean_inc(v_snd_1338_);
v_fst_1339_ = lean_ctor_get(v_val_1326_, 0);
lean_inc(v_fst_1339_);
lean_dec(v_val_1326_);
v_fst_1340_ = lean_ctor_get(v_snd_1327_, 0);
lean_inc(v_fst_1340_);
lean_dec(v_snd_1327_);
v_fst_1341_ = lean_ctor_get(v_snd_1328_, 0);
lean_inc(v_fst_1341_);
v_snd_1342_ = lean_ctor_get(v_snd_1328_, 1);
lean_inc(v_snd_1342_);
lean_dec(v_snd_1328_);
v_fst_1343_ = lean_ctor_get(v_val_1336_, 0);
lean_inc(v_fst_1343_);
lean_dec(v_val_1336_);
v_fst_1344_ = lean_ctor_get(v_snd_1337_, 0);
lean_inc(v_fst_1344_);
lean_dec(v_snd_1337_);
v_fst_1345_ = lean_ctor_get(v_snd_1338_, 0);
v_snd_1346_ = lean_ctor_get(v_snd_1338_, 1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_snd_1338_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1348_ = v_snd_1338_;
v_isShared_1349_ = v_isSharedCheck_1378_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_snd_1346_);
lean_inc(v_fst_1345_);
lean_dec(v_snd_1338_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1378_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
uint8_t v___x_1350_; 
v___x_1350_ = lean_expr_eqv(v_fst_1340_, v_fst_1344_);
if (v___x_1350_ == 0)
{
uint8_t v___x_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
lean_del_object(v___x_1348_);
v___x_1351_ = lean_unbox(v_snd_1342_);
lean_dec(v_snd_1342_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1271_, v___x_1275_, v_fst_1339_, v_fst_1340_, v_fst_1341_, v___x_1351_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
if (lean_obj_tag(v___y_1352_) == 0)
{
uint8_t v___x_1354_; 
lean_dec_ref_known(v___y_1352_, 0);
v___x_1354_ = lean_unbox(v_snd_1346_);
lean_dec(v_snd_1346_);
v_rn_1277_ = v_fst_1343_;
v_r_u03b1_1278_ = v_fst_1344_;
v_rb_1279_ = v_fst_1345_;
v_rinfo_1280_ = v___x_1354_;
v___y_1281_ = v_a_1255_;
v___y_1282_ = v_a_1256_;
v___y_1283_ = v_a_1257_;
v___y_1284_ = v_a_1258_;
v___y_1285_ = v_a_1259_;
v___y_1286_ = v_a_1260_;
goto v___jp_1276_;
}
else
{
lean_dec(v_snd_1346_);
lean_dec(v_fst_1345_);
lean_dec(v_fst_1344_);
lean_dec(v_fst_1343_);
lean_dec_ref(v_arg_1272_);
struct lean_results_1 _res = {v___y_1352_, v___y_1353_};
return _res;
}
}
else
{
lean_dec(v_snd_1346_);
lean_dec(v_fst_1345_);
lean_dec(v_fst_1344_);
lean_dec(v_fst_1343_);
lean_dec_ref(v_arg_1272_);
struct lean_results_1 _res = {v___y_1352_, v___y_1353_};
return _res;
}
}
else
{
lean_object* v___y_1355_; uint8_t v___y_1356_; 
lean_dec_ref(v_arg_1272_);
lean_dec_ref(v_arg_1271_);
lean_inc(v_fst_1340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1340_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
uint8_t v___x_1357_; lean_object* v___x_1358_; uint8_t v___x_1359_; lean_object* v___x_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
v___x_1357_ = lean_unbox(v_snd_1342_);
lean_inc(v_fst_1341_);
lean_inc(v_fst_1340_);
lean_inc(v_fst_1339_);
v___x_1358_ = l_Lean_mkLambda(v_fst_1339_, v___x_1357_, v_fst_1340_, v_fst_1341_);
v___x_1359_ = lean_unbox(v_snd_1346_);
lean_dec(v_snd_1346_);
lean_inc(v_fst_1345_);
v___x_1360_ = l_Lean_mkLambda(v_fst_1343_, v___x_1359_, v_fst_1344_, v_fst_1345_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_fst_1341_, v_fst_1345_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
uint8_t v___x_1363_; lean_object* v___y_1364_; uint8_t v___y_1365_; 
v___x_1363_ = lean_unbox(v_snd_1342_);
lean_dec(v_snd_1342_);
lean_inc(v_fst_1340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_1339_, v___x_1363_, v_fst_1340_, v___y_1361_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
if (v___y_1365_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1369_; 
v___x_1366_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__3));
v___x_1367_ = lean_box(0);
if (v_isShared_1349_ == 0)
{
lean_ctor_set_tag(v___x_1348_, 1);
lean_ctor_set(v___x_1348_, 1, v___x_1367_);
lean_ctor_set(v___x_1348_, 0, v___y_1355_);
v___x_1369_ = v___x_1348_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___y_1355_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v___x_1367_);
v___x_1369_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; uint8_t v_tag_1373_; 
v___x_1370_ = l_Lean_mkConst(v___x_1366_, v___x_1369_);
v___x_1371_ = l_Lean_mkApp3(v___x_1370_, v_fst_1340_, v___x_1358_, v___x_1360_);
v___x_1372_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1372_, 0, v___y_1364_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
lean_ctor_set_uint8(v___x_1372_, sizeof(void*)*2, v___x_1275_);
lean_ctor_set_uint8(v___x_1372_, sizeof(void*)*2 + 1, v___x_1275_);
v_tag_1373_ = 0;
struct lean_results_1 _res = {v___x_1372_, v_tag_1373_};
return _res;
}
}
else
{
uint8_t v_tag_1375_; 
lean_dec_ref(v___x_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1355_);
lean_del_object(v___x_1348_);
lean_dec(v_fst_1340_);
v_tag_1375_ = 1;
struct lean_results_1 _res = {v___y_1364_, v_tag_1375_};
return _res;
}
}
else
{
uint8_t v_tag_1376_; 
lean_dec_ref(v___x_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1355_);
lean_del_object(v___x_1348_);
lean_dec(v_snd_1342_);
lean_dec(v_fst_1340_);
lean_dec(v_fst_1339_);
v_tag_1376_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1376_};
return _res;
}
}
else
{
uint8_t v_tag_1377_; 
lean_del_object(v___x_1348_);
lean_dec(v_snd_1346_);
lean_dec(v_fst_1345_);
lean_dec(v_fst_1344_);
lean_dec(v_fst_1343_);
lean_dec(v_snd_1342_);
lean_dec(v_fst_1341_);
lean_dec(v_fst_1340_);
lean_dec(v_fst_1339_);
v_tag_1377_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1377_};
return _res;
}
}
}
}
else
{
lean_object* v_fst_1329_; lean_object* v_fst_1330_; lean_object* v_fst_1331_; lean_object* v_snd_1332_; uint8_t v___x_1333_; 
lean_dec_ref(v_arg_1272_);
v_fst_1329_ = lean_ctor_get(v_val_1326_, 0);
lean_inc(v_fst_1329_);
lean_dec(v_val_1326_);
v_fst_1330_ = lean_ctor_get(v_snd_1327_, 0);
lean_inc(v_fst_1330_);
lean_dec(v_snd_1327_);
v_fst_1331_ = lean_ctor_get(v_snd_1328_, 0);
lean_inc(v_fst_1331_);
v_snd_1332_ = lean_ctor_get(v_snd_1328_, 1);
lean_inc(v_snd_1332_);
lean_dec(v_snd_1328_);
v___x_1333_ = lean_unbox(v_snd_1332_);
lean_dec(v_snd_1332_);
return l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1271_, v___x_1275_, v_fst_1329_, v_fst_1330_, v_fst_1331_, v___x_1333_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
}
}
else
{
lean_dec_ref(v_arg_1271_);
if (!lean_is_scalar(v___y_1314_))
{
lean_object* v_val_1318_; lean_object* v_snd_1319_; lean_object* v_snd_1320_; lean_object* v_fst_1321_; lean_object* v_fst_1322_; lean_object* v_fst_1323_; lean_object* v_snd_1324_; uint8_t v___x_1325_; 
v_val_1318_ = lean_ctor_get(v___y_1314_, 0);
lean_inc(v_val_1318_);
lean_dec_ref_known(v___y_1314_, 1);
v_snd_1319_ = lean_ctor_get(v_val_1318_, 1);
lean_inc(v_snd_1319_);
v_snd_1320_ = lean_ctor_get(v_snd_1319_, 1);
lean_inc(v_snd_1320_);
v_fst_1321_ = lean_ctor_get(v_val_1318_, 0);
lean_inc(v_fst_1321_);
lean_dec(v_val_1318_);
v_fst_1322_ = lean_ctor_get(v_snd_1319_, 0);
lean_inc(v_fst_1322_);
lean_dec(v_snd_1319_);
v_fst_1323_ = lean_ctor_get(v_snd_1320_, 0);
lean_inc(v_fst_1323_);
v_snd_1324_ = lean_ctor_get(v_snd_1320_, 1);
lean_inc(v_snd_1324_);
lean_dec(v_snd_1320_);
v___x_1325_ = lean_unbox(v_snd_1324_);
lean_dec(v_snd_1324_);
v_rn_1277_ = v_fst_1321_;
v_r_u03b1_1278_ = v_fst_1322_;
v_rb_1279_ = v_fst_1323_;
v_rinfo_1280_ = v___x_1325_;
v___y_1281_ = v_a_1255_;
v___y_1282_ = v_a_1256_;
v___y_1283_ = v_a_1257_;
v___y_1284_ = v_a_1258_;
v___y_1285_ = v_a_1259_;
v___y_1286_ = v_a_1260_;
goto v___jp_1276_;
}
else
{
lean_object* v___x_1316_; uint8_t v_tag_1317_; 
lean_dec_ref(v_arg_1272_);
v___x_1316_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1316_, 0, v___x_1275_);
lean_ctor_set_uint8(v___x_1316_, 1, v___x_1275_);
v_tag_1317_ = 0;
struct lean_results_1 _res = {v___x_1316_, v_tag_1317_};
return _res;
}
}
}
else
{
uint8_t v_tag_1379_; 
lean_dec(v___y_1312_);
lean_dec_ref(v_arg_1272_);
lean_dec_ref(v_arg_1271_);
v_tag_1379_ = 1;
struct lean_results_1 _res = {v___y_1314_, v_tag_1379_};
return _res;
}
}
else
{
uint8_t v_tag_1380_; 
lean_dec_ref(v_arg_1272_);
lean_dec_ref(v_arg_1271_);
v_tag_1380_ = 1;
struct lean_results_1 _res = {v___y_1312_, v_tag_1380_};
return _res;
}
}
}
else
{
lean_object* v___y_1381_; uint8_t v___y_1382_; 
lean_dec_ref(v___x_1273_);
lean_inc_ref(v_arg_1272_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1272_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
if (v___y_1382_ == 0)
{
if (lean_obj_tag(v___y_1381_) == 1)
{
lean_object* v_val_1383_; lean_object* v_snd_1384_; lean_object* v_snd_1385_; lean_object* v_fst_1386_; lean_object* v_fst_1387_; lean_object* v_fst_1388_; lean_object* v_snd_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1415_; 
lean_dec_ref(v_arg_1272_);
v_val_1383_ = lean_ctor_get(v___y_1381_, 0);
lean_inc(v_val_1383_);
lean_dec_ref_known(v___y_1381_, 1);
v_snd_1384_ = lean_ctor_get(v_val_1383_, 1);
lean_inc(v_snd_1384_);
v_snd_1385_ = lean_ctor_get(v_snd_1384_, 1);
lean_inc(v_snd_1385_);
v_fst_1386_ = lean_ctor_get(v_val_1383_, 0);
lean_inc(v_fst_1386_);
lean_dec(v_val_1383_);
v_fst_1387_ = lean_ctor_get(v_snd_1384_, 0);
lean_inc(v_fst_1387_);
lean_dec(v_snd_1384_);
v_fst_1388_ = lean_ctor_get(v_snd_1385_, 0);
v_snd_1389_ = lean_ctor_get(v_snd_1385_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_snd_1385_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1391_ = v_snd_1385_;
v_isShared_1392_ = v_isSharedCheck_1415_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_snd_1389_);
lean_inc(v_fst_1388_);
lean_dec(v_snd_1385_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1415_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___y_1393_; uint8_t v___y_1394_; 
lean_inc(v_fst_1387_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1387_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
uint8_t v___x_1395_; lean_object* v___x_1396_; lean_object* v___y_1397_; uint8_t v___y_1398_; 
v___x_1395_ = lean_unbox(v_snd_1389_);
lean_inc(v_fst_1388_);
lean_inc(v_fst_1387_);
lean_inc(v_fst_1386_);
v___x_1396_ = l_Lean_mkLambda(v_fst_1386_, v___x_1395_, v_fst_1387_, v_fst_1388_);
lean_inc_ref(v_arg_1271_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_fst_1388_, v_arg_1271_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
uint8_t v___x_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v___x_1399_ = lean_unbox(v_snd_1389_);
lean_dec(v_snd_1389_);
lean_inc(v_fst_1387_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_1386_, v___x_1399_, v_fst_1387_, v___y_1397_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
if (v___y_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
v___x_1402_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__19));
v___x_1403_ = lean_box(0);
if (v_isShared_1392_ == 0)
{
lean_ctor_set_tag(v___x_1391_, 1);
lean_ctor_set(v___x_1391_, 1, v___x_1403_);
lean_ctor_set(v___x_1391_, 0, v___y_1393_);
v___x_1405_ = v___x_1391_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v___y_1393_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; lean_object* v___x_1409_; uint8_t v_tag_1410_; 
v___x_1406_ = l_Lean_mkConst(v___x_1402_, v___x_1405_);
v___x_1407_ = l_Lean_mkApp3(v___x_1406_, v_fst_1387_, v___x_1396_, v_arg_1271_);
v___x_1408_ = 0;
v___x_1409_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1409_, 0, v___y_1400_);
lean_ctor_set(v___x_1409_, 1, v___x_1407_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*2, v___x_1408_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*2 + 1, v___x_1408_);
v_tag_1410_ = 0;
struct lean_results_1 _res = {v___x_1409_, v_tag_1410_};
return _res;
}
}
else
{
uint8_t v_tag_1412_; 
lean_dec_ref(v___x_1396_);
lean_dec(v___y_1393_);
lean_del_object(v___x_1391_);
lean_dec(v_fst_1387_);
lean_dec_ref(v_arg_1271_);
v_tag_1412_ = 1;
struct lean_results_1 _res = {v___y_1400_, v_tag_1412_};
return _res;
}
}
else
{
uint8_t v_tag_1413_; 
lean_dec_ref(v___x_1396_);
lean_dec(v___y_1393_);
lean_del_object(v___x_1391_);
lean_dec(v_snd_1389_);
lean_dec(v_fst_1387_);
lean_dec(v_fst_1386_);
lean_dec_ref(v_arg_1271_);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1397_, v_tag_1413_};
return _res;
}
}
else
{
uint8_t v_tag_1414_; 
lean_del_object(v___x_1391_);
lean_dec(v_snd_1389_);
lean_dec(v_fst_1388_);
lean_dec(v_fst_1387_);
lean_dec(v_fst_1386_);
lean_dec_ref(v_arg_1271_);
v_tag_1414_ = 1;
struct lean_results_1 _res = {v___y_1393_, v_tag_1414_};
return _res;
}
}
}
else
{
lean_object* v___y_1416_; uint8_t v___y_1417_; 
lean_dec(v___y_1381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1271_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1416_ = _res.v0;
v___y_1417_ = _res.v1;
}
if (v___y_1417_ == 0)
{
if (lean_obj_tag(v___y_1416_) == 1)
{
lean_object* v_val_1418_; lean_object* v_snd_1419_; lean_object* v_snd_1420_; lean_object* v_fst_1421_; lean_object* v_fst_1422_; lean_object* v_fst_1423_; lean_object* v_snd_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1450_; 
v_val_1418_ = lean_ctor_get(v___y_1416_, 0);
lean_inc(v_val_1418_);
lean_dec_ref_known(v___y_1416_, 1);
v_snd_1419_ = lean_ctor_get(v_val_1418_, 1);
lean_inc(v_snd_1419_);
v_snd_1420_ = lean_ctor_get(v_snd_1419_, 1);
lean_inc(v_snd_1420_);
v_fst_1421_ = lean_ctor_get(v_val_1418_, 0);
lean_inc(v_fst_1421_);
lean_dec(v_val_1418_);
v_fst_1422_ = lean_ctor_get(v_snd_1419_, 0);
lean_inc(v_fst_1422_);
lean_dec(v_snd_1419_);
v_fst_1423_ = lean_ctor_get(v_snd_1420_, 0);
v_snd_1424_ = lean_ctor_get(v_snd_1420_, 1);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_snd_1420_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1426_ = v_snd_1420_;
v_isShared_1427_ = v_isSharedCheck_1450_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_snd_1424_);
lean_inc(v_fst_1423_);
lean_dec(v_snd_1420_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1450_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___y_1428_; uint8_t v___y_1429_; 
lean_inc(v_fst_1422_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1422_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
uint8_t v___x_1430_; lean_object* v___x_1431_; lean_object* v___y_1432_; uint8_t v___y_1433_; 
v___x_1430_ = lean_unbox(v_snd_1424_);
lean_inc(v_fst_1423_);
lean_inc(v_fst_1422_);
lean_inc(v_fst_1421_);
v___x_1431_ = l_Lean_mkLambda(v_fst_1421_, v___x_1430_, v_fst_1422_, v_fst_1423_);
lean_inc_ref(v_arg_1272_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkOrS(v_arg_1272_, v_fst_1423_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
if (v___y_1433_ == 0)
{
uint8_t v___x_1434_; lean_object* v___y_1435_; uint8_t v___y_1436_; 
v___x_1434_ = lean_unbox(v_snd_1424_);
lean_dec(v_snd_1424_);
lean_inc(v_fst_1422_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_1421_, v___x_1434_, v_fst_1422_, v___y_1432_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1435_ = _res.v0;
v___y_1436_ = _res.v1;
}
if (v___y_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1437_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__21));
v___x_1438_ = lean_box(0);
if (v_isShared_1427_ == 0)
{
lean_ctor_set_tag(v___x_1426_, 1);
lean_ctor_set(v___x_1426_, 1, v___x_1438_);
lean_ctor_set(v___x_1426_, 0, v___y_1428_);
v___x_1440_ = v___x_1426_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___y_1428_);
lean_ctor_set(v_reuseFailAlloc_1446_, 1, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; uint8_t v___x_1443_; lean_object* v___x_1444_; uint8_t v_tag_1445_; 
v___x_1441_ = l_Lean_mkConst(v___x_1437_, v___x_1440_);
v___x_1442_ = l_Lean_mkApp3(v___x_1441_, v_fst_1422_, v_arg_1272_, v___x_1431_);
v___x_1443_ = 0;
v___x_1444_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1444_, 0, v___y_1435_);
lean_ctor_set(v___x_1444_, 1, v___x_1442_);
lean_ctor_set_uint8(v___x_1444_, sizeof(void*)*2, v___x_1443_);
lean_ctor_set_uint8(v___x_1444_, sizeof(void*)*2 + 1, v___x_1443_);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
}
else
{
uint8_t v_tag_1447_; 
lean_dec_ref(v___x_1431_);
lean_dec(v___y_1428_);
lean_del_object(v___x_1426_);
lean_dec(v_fst_1422_);
lean_dec_ref(v_arg_1272_);
v_tag_1447_ = 1;
struct lean_results_1 _res = {v___y_1435_, v_tag_1447_};
return _res;
}
}
else
{
uint8_t v_tag_1448_; 
lean_dec_ref(v___x_1431_);
lean_dec(v___y_1428_);
lean_del_object(v___x_1426_);
lean_dec(v_snd_1424_);
lean_dec(v_fst_1422_);
lean_dec(v_fst_1421_);
lean_dec_ref(v_arg_1272_);
v_tag_1448_ = 1;
struct lean_results_1 _res = {v___y_1432_, v_tag_1448_};
return _res;
}
}
else
{
uint8_t v_tag_1449_; 
lean_del_object(v___x_1426_);
lean_dec(v_snd_1424_);
lean_dec(v_fst_1423_);
lean_dec(v_fst_1422_);
lean_dec(v_fst_1421_);
lean_dec_ref(v_arg_1272_);
v_tag_1449_ = 1;
struct lean_results_1 _res = {v___y_1428_, v_tag_1449_};
return _res;
}
}
}
else
{
lean_object* v___x_1451_; uint8_t v_tag_1452_; 
lean_dec(v___y_1416_);
lean_dec_ref(v_arg_1272_);
v___x_1451_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_1452_ = 0;
struct lean_results_1 _res = {v___x_1451_, v_tag_1452_};
return _res;
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec_ref(v_arg_1272_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1416_, v_tag_1453_};
return _res;
}
}
}
else
{
uint8_t v_tag_1454_; 
lean_dec_ref(v_arg_1272_);
lean_dec_ref(v_arg_1271_);
v_tag_1454_ = 1;
struct lean_results_1 _res = {v___y_1381_, v_tag_1454_};
return _res;
}
}
v___jp_1276_:
{
lean_object* v___y_1287_; uint8_t v___y_1288_; 
lean_inc_ref(v_r_u03b1_1278_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_r_u03b1_1278_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
if (v___y_1288_ == 0)
{
if (lean_obj_tag(v___y_1287_) == 1)
{
lean_object* v_val_1289_; lean_object* v___y_1290_; uint8_t v___y_1291_; 
v_val_1289_ = lean_ctor_get(v___y_1287_, 0);
lean_inc(v_val_1289_);
lean_dec_ref_known(v___y_1287_, 1);
lean_inc_ref(v_r_u03b1_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_r_u03b1_1278_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
lean_object* v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
lean_inc_ref(v_rb_1279_);
lean_inc_ref(v_r_u03b1_1278_);
lean_inc(v_rn_1277_);
v___x_1292_ = l_Lean_mkLambda(v_rn_1277_, v_rinfo_1280_, v_r_u03b1_1278_, v_rb_1279_);
lean_inc_ref(v_arg_1272_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkAndS(v_arg_1272_, v_rb_1279_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
lean_object* v___y_1295_; uint8_t v___y_1296_; 
lean_inc_ref(v_r_u03b1_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_rn_1277_, v_rinfo_1280_, v_r_u03b1_1278_, v___y_1293_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
if (v___y_1296_ == 0)
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; uint8_t v_tag_1303_; 
v___x_1297_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__5));
v___x_1298_ = lean_box(0);
v___x_1299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___y_1290_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = l_Lean_mkConst(v___x_1297_, v___x_1299_);
v___x_1301_ = l_Lean_mkApp4(v___x_1300_, v_r_u03b1_1278_, v_val_1289_, v_arg_1272_, v___x_1292_);
v___x_1302_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1302_, 0, v___y_1295_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*2, v___x_1275_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*2 + 1, v___x_1275_);
v_tag_1303_ = 0;
struct lean_results_1 _res = {v___x_1302_, v_tag_1303_};
return _res;
}
else
{
uint8_t v_tag_1304_; 
lean_dec_ref(v___x_1292_);
lean_dec(v___y_1290_);
lean_dec(v_val_1289_);
lean_dec_ref(v_r_u03b1_1278_);
lean_dec_ref(v_arg_1272_);
v_tag_1304_ = 1;
struct lean_results_1 _res = {v___y_1295_, v_tag_1304_};
return _res;
}
}
else
{
uint8_t v_tag_1305_; 
lean_dec_ref(v___x_1292_);
lean_dec(v___y_1290_);
lean_dec(v_val_1289_);
lean_dec_ref(v_r_u03b1_1278_);
lean_dec(v_rn_1277_);
lean_dec_ref(v_arg_1272_);
v_tag_1305_ = 1;
struct lean_results_1 _res = {v___y_1293_, v_tag_1305_};
return _res;
}
}
else
{
uint8_t v_tag_1306_; 
lean_dec(v_val_1289_);
lean_dec_ref(v_rb_1279_);
lean_dec_ref(v_r_u03b1_1278_);
lean_dec(v_rn_1277_);
lean_dec_ref(v_arg_1272_);
v_tag_1306_ = 1;
struct lean_results_1 _res = {v___y_1290_, v_tag_1306_};
return _res;
}
}
else
{
lean_object* v___x_1307_; uint8_t v_tag_1308_; 
lean_dec(v___y_1287_);
lean_dec_ref(v_rb_1279_);
lean_dec_ref(v_r_u03b1_1278_);
lean_dec(v_rn_1277_);
lean_dec_ref(v_arg_1272_);
v___x_1307_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1307_, 0, v___x_1275_);
lean_ctor_set_uint8(v___x_1307_, 1, v___x_1275_);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
}
else
{
uint8_t v_tag_1309_; 
lean_dec_ref(v_rb_1279_);
lean_dec_ref(v_r_u03b1_1278_);
lean_dec(v_rn_1277_);
lean_dec_ref(v_arg_1272_);
v_tag_1309_ = 1;
struct lean_results_1 _res = {v___y_1287_, v_tag_1309_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1455_; 
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1455_};
return _res;
}
v___jp_1262_:
{
lean_object* v___x_1263_; uint8_t v_tag_1264_; 
v___x_1263_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___boxed(lean_object* v_e_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullForall___redArg(v_e_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v_a_1462_);
lean_dec_ref(v_a_1461_);
lean_dec(v_a_1460_);
lean_dec_ref(v_a_1459_);
lean_dec(v_a_1458_);
lean_dec_ref(v_a_1457_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_pullForall(lean_object* v_e_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_){
_start:
{
return l_Lean_Meta_Sym_Simp_pullForall___redArg(v_e_1465_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___boxed(lean_object* v_e_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v_res_1489_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_pullForall(v_e_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_);
v_res_1489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1489_, 0, _res.v0);
}
lean_dec(v_a_1487_);
lean_dec_ref(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec_ref(v_a_1480_);
lean_dec(v_a_1479_);
return v_res_1489_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Prenex(uint8_t builtin) {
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
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Prenex(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Prenex(uint8_t builtin) {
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
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Prenex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Prenex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Prenex(builtin);
}
#ifdef __cplusplus
}
#endif
