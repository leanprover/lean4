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
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkAndS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkOrS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_Sym_mkExistsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(lean_object* v_declName_1_, lean_object* v_us_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = l_Lean_Expr_const___override(v_declName_1_, v_us_2_);
v___x_6_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_5_, v___y_3_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg___boxed(lean_object* v_declName_7_, lean_object* v_us_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v_declName_7_, v_us_8_, v___y_9_);
lean_dec(v___y_9_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(lean_object* v_declName_12_, lean_object* v_us_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v_declName_12_, v_us_13_, v___y_15_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___boxed(lean_object* v_declName_22_, lean_object* v_us_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0(v_declName_22_, v_us_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(lean_object* v_f_32_, lean_object* v_a_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v___y_42_; lean_object* v___x_45_; uint8_t v_debug_46_; 
v___x_45_ = lean_st_ref_get(v___y_35_);
v_debug_46_ = lean_ctor_get_uint8(v___x_45_, sizeof(void*)*13);
lean_dec(v___x_45_);
if (v_debug_46_ == 0)
{
v___y_42_ = v___y_35_;
goto v___jp_41_;
}
else
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_32_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
if (lean_obj_tag(v___x_47_) == 0)
{
lean_object* v___x_48_; 
lean_dec_ref_known(v___x_47_, 1);
v___x_48_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
if (lean_obj_tag(v___x_48_) == 0)
{
lean_dec_ref_known(v___x_48_, 1);
v___y_42_ = v___y_35_;
goto v___jp_41_;
}
else
{
lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_56_; 
lean_dec_ref(v_a_33_);
lean_dec_ref(v_f_32_);
v_a_49_ = lean_ctor_get(v___x_48_, 0);
v_isSharedCheck_56_ = !lean_is_exclusive(v___x_48_);
if (v_isSharedCheck_56_ == 0)
{
v___x_51_ = v___x_48_;
v_isShared_52_ = v_isSharedCheck_56_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_dec(v___x_48_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_56_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_54_; 
if (v_isShared_52_ == 0)
{
v___x_54_ = v___x_51_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v_a_49_);
v___x_54_ = v_reuseFailAlloc_55_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
return v___x_54_;
}
}
}
}
else
{
lean_object* v_a_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_64_; 
lean_dec_ref(v_a_33_);
lean_dec_ref(v_f_32_);
v_a_57_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_64_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_64_ == 0)
{
v___x_59_ = v___x_47_;
v_isShared_60_ = v_isSharedCheck_64_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_a_57_);
lean_dec(v___x_47_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_64_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v___x_62_; 
if (v_isShared_60_ == 0)
{
v___x_62_ = v___x_59_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_a_57_);
v___x_62_ = v_reuseFailAlloc_63_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
return v___x_62_;
}
}
}
}
v___jp_41_:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = l_Lean_Expr_app___override(v_f_32_, v_a_33_);
v___x_44_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_43_, v___y_42_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1___boxed(lean_object* v_f_65_, lean_object* v_a_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(v_f_65_, v_a_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(lean_object* v_00_u03b1_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v___x_86_; 
lean_inc_ref(v_00_u03b1_78_);
v___x_86_ = l_Lean_Meta_Sym_getLevel___redArg(v_00_u03b1_78_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_);
if (lean_obj_tag(v___x_86_) == 0)
{
lean_object* v_a_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v_a_87_ = lean_ctor_get(v___x_86_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___x_86_, 1);
v___x_88_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___closed__1));
v___x_89_ = lean_box(0);
v___x_90_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_90_, 0, v_a_87_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__0___redArg(v___x_88_, v___x_90_, v_a_80_);
if (lean_obj_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v___x_93_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc(v_a_92_);
lean_dec_ref_known(v___x_91_, 1);
v___x_93_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f_spec__1(v_a_92_, v_00_u03b1_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_);
if (lean_obj_tag(v___x_93_) == 0)
{
lean_object* v_a_94_; lean_object* v___x_95_; 
v_a_94_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_94_);
lean_dec_ref_known(v___x_93_, 1);
v___x_95_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_94_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_);
return v___x_95_;
}
else
{
lean_object* v_a_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_103_; 
v_a_96_ = lean_ctor_get(v___x_93_, 0);
v_isSharedCheck_103_ = !lean_is_exclusive(v___x_93_);
if (v_isSharedCheck_103_ == 0)
{
v___x_98_ = v___x_93_;
v_isShared_99_ = v_isSharedCheck_103_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_a_96_);
lean_dec(v___x_93_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_103_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v___x_101_; 
if (v_isShared_99_ == 0)
{
v___x_101_ = v___x_98_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_a_96_);
v___x_101_ = v_reuseFailAlloc_102_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
return v___x_101_;
}
}
}
}
else
{
lean_object* v_a_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_111_; 
lean_dec_ref(v_00_u03b1_78_);
v_a_104_ = lean_ctor_get(v___x_91_, 0);
v_isSharedCheck_111_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_111_ == 0)
{
v___x_106_ = v___x_91_;
v_isShared_107_ = v_isSharedCheck_111_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_a_104_);
lean_dec(v___x_91_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_111_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_109_; 
if (v_isShared_107_ == 0)
{
v___x_109_ = v___x_106_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v_a_104_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
}
}
else
{
lean_object* v_a_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_119_; 
lean_dec_ref(v_00_u03b1_78_);
v_a_112_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_119_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_119_ == 0)
{
v___x_114_ = v___x_86_;
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_a_112_);
lean_dec(v___x_86_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_117_; 
if (v_isShared_115_ == 0)
{
v___x_117_ = v___x_114_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_a_112_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f___boxed(lean_object* v_00_u03b1_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_00_u03b1_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec_ref(v_a_123_);
lean_dec(v_a_122_);
lean_dec_ref(v_a_121_);
return v_res_128_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = l_Lean_Level_ofNat(v___x_134_);
return v___x_135_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = lean_box(0);
v___x_137_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__3);
v___x_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
lean_ctor_set(v___x_138_, 1, v___x_136_);
return v___x_138_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__4);
v___x_140_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__2));
v___x_141_ = l_Lean_mkConst(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6(void){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = l_Lean_Level_ofNat(v___x_142_);
return v___x_143_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7(void){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_144_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__6);
v___x_145_ = l_Lean_mkSort(v___x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(lean_object* v_lhs_146_, lean_object* v_rhs_147_, lean_object* v_h_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__5);
v___x_150_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7, &l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm___closed__7);
v___x_151_ = l_Lean_mkApp4(v___x_149_, v___x_150_, v_rhs_147_, v_lhs_146_, v_h_148_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(lean_object* v_x_152_, uint8_t v_bi_153_, lean_object* v_t_154_, lean_object* v_b_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v___y_164_; lean_object* v___x_167_; uint8_t v_debug_168_; 
v___x_167_ = lean_st_ref_get(v___y_157_);
v_debug_168_ = lean_ctor_get_uint8(v___x_167_, sizeof(void*)*13);
lean_dec(v___x_167_);
if (v_debug_168_ == 0)
{
v___y_164_ = v___y_157_;
goto v___jp_163_;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_154_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
if (lean_obj_tag(v___x_169_) == 0)
{
lean_object* v___x_170_; 
lean_dec_ref_known(v___x_169_, 1);
v___x_170_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
if (lean_obj_tag(v___x_170_) == 0)
{
lean_dec_ref_known(v___x_170_, 1);
v___y_164_ = v___y_157_;
goto v___jp_163_;
}
else
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_178_; 
lean_dec_ref(v_b_155_);
lean_dec_ref(v_t_154_);
lean_dec(v_x_152_);
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_178_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_178_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_178_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_176_; 
if (v_isShared_174_ == 0)
{
v___x_176_ = v___x_173_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_a_171_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
}
else
{
lean_object* v_a_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_186_; 
lean_dec_ref(v_b_155_);
lean_dec_ref(v_t_154_);
lean_dec(v_x_152_);
v_a_179_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_186_ == 0)
{
v___x_181_ = v___x_169_;
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_a_179_);
lean_dec(v___x_169_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_184_; 
if (v_isShared_182_ == 0)
{
v___x_184_ = v___x_181_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_a_179_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
}
v___jp_163_:
{
lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_165_ = l_Lean_Expr_forallE___override(v_x_152_, v_t_154_, v_b_155_, v_bi_153_);
v___x_166_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_165_, v___y_164_);
return v___x_166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg___boxed(lean_object* v_x_187_, lean_object* v_bi_188_, lean_object* v_t_189_, lean_object* v_b_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
uint8_t v_bi_boxed_198_; lean_object* v_res_199_; 
v_bi_boxed_198_ = lean_unbox(v_bi_188_);
v_res_199_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_x_187_, v_bi_boxed_198_, v_t_189_, v_b_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(lean_object* v_x_200_, uint8_t v_bi_201_, lean_object* v_t_202_, lean_object* v_b_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_x_200_, v_bi_201_, v_t_202_, v_b_203_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___boxed(lean_object* v_x_215_, lean_object* v_bi_216_, lean_object* v_t_217_, lean_object* v_b_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
uint8_t v_bi_boxed_229_; lean_object* v_res_230_; 
v_bi_boxed_229_ = lean_unbox(v_bi_216_);
v_res_230_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0(v_x_215_, v_bi_boxed_229_, v_t_217_, v_b_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_);
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
lean_dec(v___y_219_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(lean_object* v_x_231_, uint8_t v_bi_232_, lean_object* v_t_233_, lean_object* v_b_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___y_243_; lean_object* v___x_246_; uint8_t v_debug_247_; 
v___x_246_ = lean_st_ref_get(v___y_236_);
v_debug_247_ = lean_ctor_get_uint8(v___x_246_, sizeof(void*)*13);
lean_dec(v___x_246_);
if (v_debug_247_ == 0)
{
v___y_243_ = v___y_236_;
goto v___jp_242_;
}
else
{
lean_object* v___x_248_; 
v___x_248_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_233_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
if (lean_obj_tag(v___x_248_) == 0)
{
lean_object* v___x_249_; 
lean_dec_ref_known(v___x_248_, 1);
v___x_249_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
if (lean_obj_tag(v___x_249_) == 0)
{
lean_dec_ref_known(v___x_249_, 1);
v___y_243_ = v___y_236_;
goto v___jp_242_;
}
else
{
lean_object* v_a_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_257_; 
lean_dec_ref(v_b_234_);
lean_dec_ref(v_t_233_);
lean_dec(v_x_231_);
v_a_250_ = lean_ctor_get(v___x_249_, 0);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_249_);
if (v_isSharedCheck_257_ == 0)
{
v___x_252_ = v___x_249_;
v_isShared_253_ = v_isSharedCheck_257_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_a_250_);
lean_dec(v___x_249_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_257_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_255_; 
if (v_isShared_253_ == 0)
{
v___x_255_ = v___x_252_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_a_250_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
else
{
lean_object* v_a_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_265_; 
lean_dec_ref(v_b_234_);
lean_dec_ref(v_t_233_);
lean_dec(v_x_231_);
v_a_258_ = lean_ctor_get(v___x_248_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_248_);
if (v_isSharedCheck_265_ == 0)
{
v___x_260_ = v___x_248_;
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_a_258_);
lean_dec(v___x_248_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_263_; 
if (v_isShared_261_ == 0)
{
v___x_263_ = v___x_260_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_a_258_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
v___jp_242_:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = l_Lean_Expr_lam___override(v_x_231_, v_t_233_, v_b_234_, v_bi_232_);
v___x_245_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_244_, v___y_243_);
return v___x_245_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1___boxed(lean_object* v_x_266_, lean_object* v_bi_267_, lean_object* v_t_268_, lean_object* v_b_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
uint8_t v_bi_boxed_277_; lean_object* v_res_278_; 
v_bi_boxed_277_ = lean_unbox(v_bi_267_);
v_res_278_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_x_266_, v_bi_boxed_277_, v_t_268_, v_b_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_);
lean_dec(v___y_275_);
lean_dec_ref(v___y_274_);
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___lam__0(lean_object* v_binderName_279_, uint8_t v_binderInfo_280_, lean_object* v_binderType_281_, lean_object* v_a_282_, lean_object* v_p_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v___x_291_; 
lean_inc_ref(v_binderType_281_);
v___x_291_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_binderName_279_, v_binderInfo_280_, v_binderType_281_, v_p_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
if (lean_obj_tag(v___x_291_) == 0)
{
lean_object* v_a_292_; lean_object* v___x_293_; 
v_a_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_a_292_);
lean_dec_ref_known(v___x_291_, 1);
v___x_293_ = l_Lean_Meta_Sym_mkExistsS(v_a_282_, v_binderType_281_, v_a_292_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
return v___x_293_;
}
else
{
lean_dec(v_a_282_);
lean_dec_ref(v_binderType_281_);
return v___x_291_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___lam__0___boxed(lean_object* v_binderName_294_, lean_object* v_binderInfo_295_, lean_object* v_binderType_296_, lean_object* v_a_297_, lean_object* v_p_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
uint8_t v_binderInfo_71597__boxed_306_; lean_object* v_res_307_; 
v_binderInfo_71597__boxed_306_ = lean_unbox(v_binderInfo_295_);
v_res_307_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_294_, v_binderInfo_71597__boxed_306_, v_binderType_296_, v_a_297_, v_p_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
return v_res_307_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_minscope___closed__11(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_box(0);
v___x_331_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__10));
v___x_332_ = l_Lean_mkConst(v___x_331_, v___x_330_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope(lean_object* v_e_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v___y_392_; lean_object* v___y_393_; uint8_t v___y_394_; uint8_t v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; uint8_t v___y_452_; lean_object* v___y_453_; uint8_t v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___y_458_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; uint8_t v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___x_754_; 
lean_inc_ref(v_e_380_);
v___x_754_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_380_, v_a_387_);
if (lean_obj_tag(v___x_754_) == 0)
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_1027_; 
v_a_755_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_757_ = v___x_754_;
v_isShared_758_ = v_isSharedCheck_1027_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_754_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_1027_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_759_ = l_Lean_Expr_cleanupAnnotations(v_a_755_);
lean_dec(v_a_755_);
v___x_760_ = l_Lean_Expr_isApp(v___x_759_);
if (v___x_760_ == 0)
{
lean_dec_ref(v___x_759_);
lean_del_object(v___x_757_);
v___y_571_ = v_a_384_;
v___y_572_ = v_a_385_;
v___y_573_ = v_a_386_;
v___y_574_ = v_a_387_;
v___y_575_ = v_a_388_;
v___y_576_ = v_a_389_;
goto v___jp_570_;
}
else
{
lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_761_ = l_Lean_Expr_appFnCleanup___redArg(v___x_759_);
v___x_762_ = l_Lean_Expr_isApp(v___x_761_);
if (v___x_762_ == 0)
{
lean_dec_ref(v___x_761_);
lean_dec_ref(v___x_759_);
lean_del_object(v___x_757_);
v___y_571_ = v_a_384_;
v___y_572_ = v_a_385_;
v___y_573_ = v_a_386_;
v___y_574_ = v_a_387_;
v___y_575_ = v_a_388_;
v___y_576_ = v_a_389_;
goto v___jp_570_;
}
else
{
lean_object* v___x_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_761_);
lean_dec_ref(v___x_761_);
v___x_764_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__23));
v___x_765_ = l_Lean_Expr_isConstOf(v___x_763_, v___x_764_);
lean_dec_ref(v___x_763_);
if (v___x_765_ == 0)
{
lean_dec_ref(v___x_759_);
lean_del_object(v___x_757_);
v___y_571_ = v_a_384_;
v___y_572_ = v_a_385_;
v___y_573_ = v_a_386_;
v___y_574_ = v_a_387_;
v___y_575_ = v_a_388_;
v___y_576_ = v_a_389_;
goto v___jp_570_;
}
else
{
lean_object* v_arg_766_; 
v_arg_766_ = lean_ctor_get(v___x_759_, 1);
lean_inc_ref(v_arg_766_);
lean_dec_ref(v___x_759_);
if (lean_obj_tag(v_arg_766_) == 6)
{
lean_object* v_binderName_767_; lean_object* v_binderType_768_; lean_object* v_body_769_; uint8_t v_binderInfo_770_; lean_object* v___x_771_; 
lean_del_object(v___x_757_);
v_binderName_767_ = lean_ctor_get(v_arg_766_, 0);
lean_inc(v_binderName_767_);
v_binderType_768_ = lean_ctor_get(v_arg_766_, 1);
lean_inc_ref_n(v_binderType_768_, 2);
v_body_769_ = lean_ctor_get(v_arg_766_, 2);
lean_inc_ref(v_body_769_);
v_binderInfo_770_ = lean_ctor_get_uint8(v_arg_766_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_arg_766_, 3);
v___x_771_ = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_768_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v___x_773_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_772_);
lean_dec_ref_known(v___x_771_, 1);
v___x_773_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_769_, v_a_387_);
if (lean_obj_tag(v___x_773_) == 0)
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_1006_; 
v_a_774_ = lean_ctor_get(v___x_773_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_773_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_776_ = v___x_773_;
v_isShared_777_ = v_isSharedCheck_1006_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_773_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_1006_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = l_Lean_Expr_cleanupAnnotations(v_a_774_);
lean_dec(v_a_774_);
v___x_779_ = l_Lean_Expr_isApp(v___x_778_);
if (v___x_779_ == 0)
{
lean_dec_ref(v___x_778_);
lean_del_object(v___x_776_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
goto v___jp_751_;
}
else
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = l_Lean_Expr_appFnCleanup___redArg(v___x_778_);
v___x_781_ = l_Lean_Expr_isApp(v___x_780_);
if (v___x_781_ == 0)
{
lean_dec_ref(v___x_780_);
lean_dec_ref(v___x_778_);
lean_del_object(v___x_776_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
goto v___jp_751_;
}
else
{
lean_object* v_arg_782_; lean_object* v_arg_783_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; uint8_t v___y_839_; lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v_arg_782_ = lean_ctor_get(v___x_778_, 1);
lean_inc_ref(v_arg_782_);
lean_dec_ref(v___x_778_);
v_arg_783_ = lean_ctor_get(v___x_780_, 1);
lean_inc_ref(v_arg_783_);
v___x_923_ = l_Lean_Expr_appFnCleanup___redArg(v___x_780_);
lean_dec_ref(v___x_780_);
v___x_924_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_925_ = l_Lean_Expr_isConstOf(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_927_ = l_Lean_Expr_isConstOf(v___x_923_, v___x_926_);
lean_dec_ref(v___x_923_);
if (v___x_927_ == 0)
{
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_del_object(v___x_776_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
goto v___jp_751_;
}
else
{
uint8_t v___x_928_; 
v___x_928_ = l_Lean_Expr_hasLooseBVars(v_arg_782_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; 
lean_del_object(v___x_776_);
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
v___x_929_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_783_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_929_) == 0)
{
lean_object* v_a_930_; lean_object* v___x_931_; 
v_a_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc_n(v_a_930_, 2);
lean_dec_ref_known(v___x_929_, 1);
lean_inc_ref(v_arg_782_);
v___x_931_ = l_Lean_Meta_Sym_mkAndS(v_a_930_, v_arg_782_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_947_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_947_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_947_ == 0)
{
v___x_934_ = v___x_931_;
v_isShared_935_ = v_isSharedCheck_947_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_a_932_);
lean_dec(v___x_931_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_947_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_945_; 
v___x_936_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__31));
v___x_937_ = lean_box(0);
v___x_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_938_, 0, v_a_772_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = l_Lean_mkConst(v___x_936_, v___x_938_);
v___x_940_ = l_Lean_Expr_appArg_x21(v_a_930_);
lean_dec(v_a_930_);
v___x_941_ = l_Lean_mkApp3(v___x_939_, v_binderType_768_, v___x_940_, v_arg_782_);
lean_inc(v_a_932_);
v___x_942_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_932_, v___x_941_);
v___x_943_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_943_, 0, v_a_932_);
lean_ctor_set(v___x_943_, 1, v___x_942_);
lean_ctor_set_uint8(v___x_943_, sizeof(void*)*2, v___x_925_);
lean_ctor_set_uint8(v___x_943_, sizeof(void*)*2 + 1, v___x_925_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 0, v___x_943_);
v___x_945_ = v___x_934_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v___x_943_);
v___x_945_ = v_reuseFailAlloc_946_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
return v___x_945_;
}
}
}
else
{
lean_object* v_a_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_955_; 
lean_dec(v_a_930_);
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_948_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_955_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_955_ == 0)
{
v___x_950_ = v___x_931_;
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_a_948_);
lean_dec(v___x_931_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_953_; 
if (v_isShared_951_ == 0)
{
v___x_953_ = v___x_950_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_a_948_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
else
{
lean_object* v_a_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_963_; 
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_956_ = lean_ctor_get(v___x_929_, 0);
v_isSharedCheck_963_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_963_ == 0)
{
v___x_958_ = v___x_929_;
v_isShared_959_ = v_isSharedCheck_963_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_a_956_);
lean_dec(v___x_929_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_963_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_961_; 
if (v_isShared_959_ == 0)
{
v___x_961_ = v___x_958_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_a_956_);
v___x_961_ = v_reuseFailAlloc_962_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
return v___x_961_;
}
}
}
}
else
{
uint8_t v___x_964_; 
v___x_964_ = l_Lean_Expr_hasLooseBVars(v_arg_783_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; 
lean_del_object(v___x_776_);
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
v___x_965_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_782_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; lean_object* v___x_967_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc_n(v_a_966_, 2);
lean_dec_ref_known(v___x_965_, 1);
lean_inc_ref(v_arg_783_);
v___x_967_ = l_Lean_Meta_Sym_mkAndS(v_arg_783_, v_a_966_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_967_) == 0)
{
lean_object* v_a_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_983_; 
v_a_968_ = lean_ctor_get(v___x_967_, 0);
v_isSharedCheck_983_ = !lean_is_exclusive(v___x_967_);
if (v_isSharedCheck_983_ == 0)
{
v___x_970_ = v___x_967_;
v_isShared_971_ = v_isSharedCheck_983_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_a_968_);
lean_dec(v___x_967_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_983_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_981_; 
v___x_972_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__33));
v___x_973_ = lean_box(0);
v___x_974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_974_, 0, v_a_772_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v___x_975_ = l_Lean_mkConst(v___x_972_, v___x_974_);
v___x_976_ = l_Lean_Expr_appArg_x21(v_a_966_);
lean_dec(v_a_966_);
v___x_977_ = l_Lean_mkApp3(v___x_975_, v_binderType_768_, v_arg_783_, v___x_976_);
lean_inc(v_a_968_);
v___x_978_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_968_, v___x_977_);
v___x_979_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_979_, 0, v_a_968_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*2, v___x_925_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*2 + 1, v___x_925_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 0, v___x_979_);
v___x_981_ = v___x_970_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___x_979_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
else
{
lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_991_; 
lean_dec(v_a_966_);
lean_dec_ref(v_arg_783_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_984_ = lean_ctor_get(v___x_967_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v___x_967_);
if (v_isSharedCheck_991_ == 0)
{
v___x_986_ = v___x_967_;
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_a_984_);
lean_dec(v___x_967_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_989_; 
if (v_isShared_987_ == 0)
{
v___x_989_ = v___x_986_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_a_984_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
}
else
{
lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_999_; 
lean_dec_ref(v_arg_783_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_992_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_999_ == 0)
{
v___x_994_ = v___x_965_;
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_dec(v___x_965_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
if (v_isShared_995_ == 0)
{
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_992_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
v___x_1000_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1000_, 0, v___x_925_);
lean_ctor_set_uint8(v___x_1000_, 1, v___x_925_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v___x_1000_);
v___x_1002_ = v___x_776_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_1000_);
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
else
{
uint8_t v___x_1004_; 
lean_dec_ref(v___x_923_);
lean_del_object(v___x_776_);
v___x_1004_ = l_Lean_Expr_hasLooseBVars(v_arg_782_);
if (v___x_1004_ == 0)
{
v___y_839_ = v___x_925_;
goto v___jp_838_;
}
else
{
uint8_t v___x_1005_; 
v___x_1005_ = l_Lean_Expr_hasLooseBVars(v_arg_783_);
if (v___x_1005_ == 0)
{
v___y_839_ = v___x_1005_;
goto v___jp_838_;
}
else
{
v___y_785_ = v_a_384_;
v___y_786_ = v_a_385_;
v___y_787_ = v_a_386_;
v___y_788_ = v_a_387_;
v___y_789_ = v_a_388_;
v___y_790_ = v_a_389_;
goto v___jp_784_;
}
}
}
v___jp_784_:
{
lean_object* v___x_791_; 
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
lean_inc(v_binderName_767_);
v___x_791_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_783_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
if (lean_obj_tag(v___x_791_) == 0)
{
lean_object* v_a_792_; lean_object* v___x_793_; 
v_a_792_ = lean_ctor_get(v___x_791_, 0);
lean_inc(v_a_792_);
lean_dec_ref_known(v___x_791_, 1);
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
v___x_793_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_782_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
if (lean_obj_tag(v___x_793_) == 0)
{
lean_object* v_a_794_; lean_object* v___x_795_; 
v_a_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc_n(v_a_794_, 2);
lean_dec_ref_known(v___x_793_, 1);
lean_inc(v_a_792_);
v___x_795_ = l_Lean_Meta_Sym_mkOrS(v_a_792_, v_a_794_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
if (lean_obj_tag(v___x_795_) == 0)
{
lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_813_; 
v_a_796_ = lean_ctor_get(v___x_795_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_813_ == 0)
{
v___x_798_ = v___x_795_;
v_isShared_799_ = v_isSharedCheck_813_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_dec(v___x_795_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_813_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_800_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__25));
v___x_801_ = lean_box(0);
v___x_802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_802_, 0, v_a_772_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = l_Lean_mkConst(v___x_800_, v___x_802_);
v___x_804_ = l_Lean_Expr_appArg_x21(v_a_792_);
lean_dec(v_a_792_);
v___x_805_ = l_Lean_Expr_appArg_x21(v_a_794_);
lean_dec(v_a_794_);
v___x_806_ = l_Lean_mkApp3(v___x_803_, v_binderType_768_, v___x_804_, v___x_805_);
lean_inc(v_a_796_);
v___x_807_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_796_, v___x_806_);
v___x_808_ = 0;
v___x_809_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_809_, 0, v_a_796_);
lean_ctor_set(v___x_809_, 1, v___x_807_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*2, v___x_808_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*2 + 1, v___x_808_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 0, v___x_809_);
v___x_811_ = v___x_798_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
else
{
lean_object* v_a_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_821_; 
lean_dec(v_a_794_);
lean_dec(v_a_792_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_814_ = lean_ctor_get(v___x_795_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_821_ == 0)
{
v___x_816_ = v___x_795_;
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_a_814_);
lean_dec(v___x_795_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_819_; 
if (v_isShared_817_ == 0)
{
v___x_819_ = v___x_816_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_a_814_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
else
{
lean_object* v_a_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_829_; 
lean_dec(v_a_792_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_822_ = lean_ctor_get(v___x_793_, 0);
v_isSharedCheck_829_ = !lean_is_exclusive(v___x_793_);
if (v_isSharedCheck_829_ == 0)
{
v___x_824_ = v___x_793_;
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_a_822_);
lean_dec(v___x_793_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_827_; 
if (v_isShared_825_ == 0)
{
v___x_827_ = v___x_824_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_a_822_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
else
{
lean_object* v_a_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_837_; 
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
v_a_830_ = lean_ctor_get(v___x_791_, 0);
v_isSharedCheck_837_ = !lean_is_exclusive(v___x_791_);
if (v_isSharedCheck_837_ == 0)
{
v___x_832_ = v___x_791_;
v_isShared_833_ = v_isSharedCheck_837_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_a_830_);
lean_dec(v___x_791_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_837_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_835_; 
if (v_isShared_833_ == 0)
{
v___x_835_ = v___x_832_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_a_830_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
}
}
v___jp_838_:
{
lean_object* v___x_840_; 
lean_inc_ref(v_binderType_768_);
v___x_840_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_binderType_768_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_840_) == 0)
{
lean_object* v_a_841_; 
v_a_841_ = lean_ctor_get(v___x_840_, 0);
lean_inc(v_a_841_);
lean_dec_ref_known(v___x_840_, 1);
if (lean_obj_tag(v_a_841_) == 1)
{
if (v___y_839_ == 0)
{
lean_object* v_val_842_; lean_object* v___x_843_; 
v_val_842_ = lean_ctor_get(v_a_841_, 0);
lean_inc(v_val_842_);
lean_dec_ref_known(v_a_841_, 1);
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
v___x_843_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_782_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___x_845_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc_n(v_a_844_, 2);
lean_dec_ref_known(v___x_843_, 1);
lean_inc_ref(v_arg_783_);
v___x_845_ = l_Lean_Meta_Sym_mkOrS(v_arg_783_, v_a_844_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_845_) == 0)
{
lean_object* v_a_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_861_; 
v_a_846_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_861_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_861_ == 0)
{
v___x_848_ = v___x_845_;
v_isShared_849_ = v_isSharedCheck_861_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_a_846_);
lean_dec(v___x_845_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_861_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_850_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__27));
v___x_851_ = lean_box(0);
v___x_852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_852_, 0, v_a_772_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
v___x_853_ = l_Lean_mkConst(v___x_850_, v___x_852_);
v___x_854_ = l_Lean_Expr_appArg_x21(v_a_844_);
lean_dec(v_a_844_);
v___x_855_ = l_Lean_mkApp4(v___x_853_, v_binderType_768_, v_val_842_, v_arg_783_, v___x_854_);
lean_inc(v_a_846_);
v___x_856_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_846_, v___x_855_);
v___x_857_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_857_, 0, v_a_846_);
lean_ctor_set(v___x_857_, 1, v___x_856_);
lean_ctor_set_uint8(v___x_857_, sizeof(void*)*2, v___y_839_);
lean_ctor_set_uint8(v___x_857_, sizeof(void*)*2 + 1, v___y_839_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 0, v___x_857_);
v___x_859_ = v___x_848_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_857_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
else
{
lean_object* v_a_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_869_; 
lean_dec(v_a_844_);
lean_dec(v_val_842_);
lean_dec_ref(v_arg_783_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_862_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_869_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_869_ == 0)
{
v___x_864_ = v___x_845_;
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_a_862_);
lean_dec(v___x_845_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_867_; 
if (v_isShared_865_ == 0)
{
v___x_867_ = v___x_864_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_a_862_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
else
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_dec(v_val_842_);
lean_dec_ref(v_arg_783_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_870_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_877_ == 0)
{
v___x_872_ = v___x_843_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v___x_843_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_a_870_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
}
else
{
lean_object* v_val_878_; lean_object* v___x_879_; 
v_val_878_ = lean_ctor_get(v_a_841_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v_a_841_, 1);
lean_inc(v_a_772_);
lean_inc_ref(v_binderType_768_);
v___x_879_ = l_Lean_Meta_Sym_Simp_minscope___lam__0(v_binderName_767_, v_binderInfo_770_, v_binderType_768_, v_a_772_, v_arg_783_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_879_) == 0)
{
lean_object* v_a_880_; lean_object* v___x_881_; 
v_a_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc_n(v_a_880_, 2);
lean_dec_ref_known(v___x_879_, 1);
lean_inc_ref(v_arg_782_);
v___x_881_ = l_Lean_Meta_Sym_mkOrS(v_a_880_, v_arg_782_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
if (lean_obj_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_898_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_898_ == 0)
{
v___x_884_ = v___x_881_;
v_isShared_885_ = v_isSharedCheck_898_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_881_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_898_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; lean_object* v___x_894_; lean_object* v___x_896_; 
v___x_886_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__29));
v___x_887_ = lean_box(0);
v___x_888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_888_, 0, v_a_772_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v___x_889_ = l_Lean_mkConst(v___x_886_, v___x_888_);
v___x_890_ = l_Lean_Expr_appArg_x21(v_a_880_);
lean_dec(v_a_880_);
v___x_891_ = l_Lean_mkApp4(v___x_889_, v_binderType_768_, v_val_878_, v___x_890_, v_arg_782_);
lean_inc(v_a_882_);
v___x_892_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_882_, v___x_891_);
v___x_893_ = 0;
v___x_894_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_894_, 0, v_a_882_);
lean_ctor_set(v___x_894_, 1, v___x_892_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*2, v___x_893_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*2 + 1, v___x_893_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_894_);
v___x_896_ = v___x_884_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_894_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
else
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
lean_dec(v_a_880_);
lean_dec(v_val_878_);
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_899_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_881_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_881_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
else
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_914_; 
lean_dec(v_val_878_);
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec_ref(v_e_380_);
v_a_907_ = lean_ctor_get(v___x_879_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_914_ == 0)
{
v___x_909_ = v___x_879_;
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v___x_879_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_912_; 
if (v_isShared_910_ == 0)
{
v___x_912_ = v___x_909_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_a_907_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
else
{
lean_dec(v_a_841_);
v___y_785_ = v_a_384_;
v___y_786_ = v_a_385_;
v___y_787_ = v_a_386_;
v___y_788_ = v_a_387_;
v___y_789_ = v_a_388_;
v___y_790_ = v_a_389_;
goto v___jp_784_;
}
}
else
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
lean_dec_ref(v_arg_783_);
lean_dec_ref(v_arg_782_);
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
v_a_915_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_840_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_840_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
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
lean_object* v_a_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1014_; 
lean_dec(v_a_772_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
v_a_1007_ = lean_ctor_get(v___x_773_, 0);
v_isSharedCheck_1014_ = !lean_is_exclusive(v___x_773_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1009_ = v___x_773_;
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_a_1007_);
lean_dec(v___x_773_);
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
lean_dec_ref(v_body_769_);
lean_dec_ref(v_binderType_768_);
lean_dec(v_binderName_767_);
lean_dec_ref(v_e_380_);
v_a_1015_ = lean_ctor_get(v___x_771_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1017_ = v___x_771_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_771_);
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
else
{
lean_object* v___x_1023_; lean_object* v___x_1025_; 
lean_dec_ref(v_arg_766_);
lean_dec_ref(v_e_380_);
v___x_1023_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 0, v___x_1023_);
v___x_1025_ = v___x_757_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1023_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1035_; 
lean_dec_ref(v_e_380_);
v_a_1028_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1030_ = v___x_754_;
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v___x_754_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_a_1028_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
v___jp_391_:
{
lean_object* v___x_405_; 
lean_inc_ref(v___y_398_);
lean_inc_ref(v___y_392_);
lean_inc(v___y_397_);
v___x_405_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_397_, v___y_395_, v___y_392_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
if (lean_obj_tag(v___x_405_) == 0)
{
lean_object* v_a_406_; lean_object* v___x_407_; 
v_a_406_ = lean_ctor_get(v___x_405_, 0);
lean_inc(v_a_406_);
lean_dec_ref_known(v___x_405_, 1);
lean_inc_ref(v___y_393_);
lean_inc_ref(v___y_392_);
lean_inc(v___y_397_);
v___x_407_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_397_, v___y_395_, v___y_392_, v___y_393_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
if (lean_obj_tag(v___x_407_) == 0)
{
lean_object* v_a_408_; lean_object* v___x_409_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_407_, 1);
v___x_409_ = l_Lean_Meta_Sym_mkAndS(v_a_406_, v_a_408_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
if (lean_obj_tag(v___x_409_) == 0)
{
lean_object* v_a_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_426_; 
v_a_410_ = lean_ctor_get(v___x_409_, 0);
v_isSharedCheck_426_ = !lean_is_exclusive(v___x_409_);
if (v_isSharedCheck_426_ == 0)
{
v___x_412_ = v___x_409_;
v_isShared_413_ = v_isSharedCheck_426_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_a_410_);
lean_dec(v___x_409_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_426_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
v___x_414_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__3));
v___x_415_ = lean_box(0);
v___x_416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_416_, 0, v___y_396_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = l_Lean_mkConst(v___x_414_, v___x_416_);
lean_inc_ref_n(v___y_392_, 2);
lean_inc(v___y_397_);
v___x_418_ = l_Lean_mkLambda(v___y_397_, v___y_395_, v___y_392_, v___y_398_);
v___x_419_ = l_Lean_mkLambda(v___y_397_, v___y_395_, v___y_392_, v___y_393_);
v___x_420_ = l_Lean_mkApp3(v___x_417_, v___y_392_, v___x_418_, v___x_419_);
lean_inc(v_a_410_);
v___x_421_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_410_, v___x_420_);
v___x_422_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_422_, 0, v_a_410_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*2, v___y_394_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*2 + 1, v___y_394_);
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 0, v___x_422_);
v___x_424_ = v___x_412_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_422_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
}
else
{
lean_object* v_a_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_434_; 
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec_ref(v_e_380_);
v_a_427_ = lean_ctor_get(v___x_409_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_409_);
if (v_isSharedCheck_434_ == 0)
{
v___x_429_ = v___x_409_;
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_a_427_);
lean_dec(v___x_409_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_432_; 
if (v_isShared_430_ == 0)
{
v___x_432_ = v___x_429_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_a_427_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
else
{
lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
lean_dec(v_a_406_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec_ref(v_e_380_);
v_a_435_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v___x_407_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_dec(v___x_407_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_a_435_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
else
{
lean_object* v_a_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_450_; 
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec_ref(v_e_380_);
v_a_443_ = lean_ctor_get(v___x_405_, 0);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_405_);
if (v_isSharedCheck_450_ == 0)
{
v___x_445_ = v___x_405_;
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_a_443_);
lean_dec(v___x_405_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_448_; 
if (v_isShared_446_ == 0)
{
v___x_448_ = v___x_445_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_a_443_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
}
v___jp_451_:
{
lean_object* v___x_466_; 
lean_inc_ref(v___y_459_);
v___x_466_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v___y_459_, v___y_464_, v___y_453_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_466_) == 0)
{
lean_object* v_a_467_; 
v_a_467_ = lean_ctor_get(v___x_466_, 0);
lean_inc(v_a_467_);
lean_dec_ref_known(v___x_466_, 1);
if (lean_obj_tag(v_a_467_) == 1)
{
if (v___y_463_ == 0)
{
lean_object* v_val_468_; lean_object* v___x_469_; 
v_val_468_ = lean_ctor_get(v_a_467_, 0);
lean_inc(v_val_468_);
lean_dec_ref_known(v_a_467_, 1);
lean_inc_ref(v___y_461_);
lean_inc_ref(v___y_459_);
lean_inc(v___y_457_);
v___x_469_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_457_, v___y_454_, v___y_459_, v___y_461_, v___y_464_, v___y_453_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_471_; 
v_a_470_ = lean_ctor_get(v___x_469_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_469_, 1);
lean_inc_ref(v___y_458_);
v___x_471_ = l_Lean_Meta_Sym_mkAndS(v___y_458_, v_a_470_, v___y_464_, v___y_453_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_471_) == 0)
{
lean_object* v_a_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_487_; 
v_a_472_ = lean_ctor_get(v___x_471_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_487_ == 0)
{
v___x_474_ = v___x_471_;
v_isShared_475_ = v_isSharedCheck_487_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_a_472_);
lean_dec(v___x_471_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_487_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_476_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__5));
v___x_477_ = lean_box(0);
v___x_478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_478_, 0, v___y_455_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
v___x_479_ = l_Lean_mkConst(v___x_476_, v___x_478_);
lean_inc_ref(v___y_459_);
v___x_480_ = l_Lean_mkLambda(v___y_457_, v___y_454_, v___y_459_, v___y_461_);
v___x_481_ = l_Lean_mkApp4(v___x_479_, v___y_459_, v_val_468_, v___y_458_, v___x_480_);
lean_inc(v_a_472_);
v___x_482_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_472_, v___x_481_);
v___x_483_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_483_, 0, v_a_472_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
lean_ctor_set_uint8(v___x_483_, sizeof(void*)*2, v___y_463_);
lean_ctor_set_uint8(v___x_483_, sizeof(void*)*2 + 1, v___y_463_);
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 0, v___x_483_);
v___x_485_ = v___x_474_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
else
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
lean_dec(v_val_468_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_488_ = lean_ctor_get(v___x_471_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_471_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_471_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_491_ == 0)
{
v___x_493_ = v___x_490_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_a_488_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
lean_dec(v_val_468_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_496_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_469_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_469_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
else
{
lean_object* v_val_504_; lean_object* v___x_505_; 
v_val_504_ = lean_ctor_get(v_a_467_, 0);
lean_inc(v_val_504_);
lean_dec_ref_known(v_a_467_, 1);
lean_inc_ref(v___y_458_);
lean_inc_ref(v___y_459_);
lean_inc(v___y_457_);
v___x_505_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v___y_457_, v___y_454_, v___y_459_, v___y_458_, v___y_464_, v___y_453_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_505_) == 0)
{
lean_object* v_a_506_; lean_object* v___x_507_; 
v_a_506_ = lean_ctor_get(v___x_505_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_505_, 1);
lean_inc_ref(v___y_461_);
v___x_507_ = l_Lean_Meta_Sym_mkAndS(v_a_506_, v___y_461_, v___y_464_, v___y_453_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_523_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_523_ == 0)
{
v___x_510_ = v___x_507_;
v_isShared_511_ = v_isSharedCheck_523_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_dec(v___x_507_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_523_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_521_; 
v___x_512_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__7));
v___x_513_ = lean_box(0);
v___x_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_514_, 0, v___y_455_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = l_Lean_mkConst(v___x_512_, v___x_514_);
lean_inc_ref(v___y_459_);
v___x_516_ = l_Lean_mkLambda(v___y_457_, v___y_454_, v___y_459_, v___y_458_);
v___x_517_ = l_Lean_mkApp4(v___x_515_, v___y_459_, v_val_504_, v___x_516_, v___y_461_);
lean_inc(v_a_508_);
v___x_518_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_508_, v___x_517_);
v___x_519_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_519_, 0, v_a_508_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
lean_ctor_set_uint8(v___x_519_, sizeof(void*)*2, v___y_452_);
lean_ctor_set_uint8(v___x_519_, sizeof(void*)*2 + 1, v___y_452_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_519_);
v___x_521_ = v___x_510_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_519_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
else
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_531_; 
lean_dec(v_val_504_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_524_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_531_ == 0)
{
v___x_526_ = v___x_507_;
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_507_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
else
{
lean_object* v_a_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_539_; 
lean_dec(v_val_504_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_532_ = lean_ctor_get(v___x_505_, 0);
v_isSharedCheck_539_ = !lean_is_exclusive(v___x_505_);
if (v_isSharedCheck_539_ == 0)
{
v___x_534_ = v___x_505_;
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_a_532_);
lean_dec(v___x_505_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_a_532_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
}
else
{
lean_object* v___x_540_; 
lean_dec(v_a_467_);
lean_inc_ref(v___y_459_);
v___x_540_ = l_Lean_Meta_isProp(v___y_459_, v___y_456_, v___y_460_, v___y_462_, v___y_465_);
if (lean_obj_tag(v___x_540_) == 0)
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_550_; 
v_a_541_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_550_ == 0)
{
v___x_543_ = v___x_540_;
v_isShared_544_ = v_isSharedCheck_550_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_540_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_550_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
uint8_t v___x_545_; 
v___x_545_ = lean_unbox(v_a_541_);
lean_dec(v_a_541_);
if (v___x_545_ == 0)
{
lean_del_object(v___x_543_);
v___y_392_ = v___y_459_;
v___y_393_ = v___y_461_;
v___y_394_ = v___y_452_;
v___y_395_ = v___y_454_;
v___y_396_ = v___y_455_;
v___y_397_ = v___y_457_;
v___y_398_ = v___y_458_;
v___y_399_ = v___y_464_;
v___y_400_ = v___y_453_;
v___y_401_ = v___y_456_;
v___y_402_ = v___y_460_;
v___y_403_ = v___y_462_;
v___y_404_ = v___y_465_;
goto v___jp_391_;
}
else
{
lean_object* v___x_546_; lean_object* v___x_548_; 
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v___x_546_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_546_, 0, v___y_452_);
lean_ctor_set_uint8(v___x_546_, 1, v___y_452_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_546_);
v___x_548_ = v___x_543_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_546_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
return v___x_548_;
}
}
}
}
else
{
lean_object* v_a_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_558_; 
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_551_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_558_ == 0)
{
v___x_553_ = v___x_540_;
v_isShared_554_ = v_isSharedCheck_558_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_a_551_);
lean_dec(v___x_540_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_558_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v___x_556_; 
if (v_isShared_554_ == 0)
{
v___x_556_ = v___x_553_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_a_551_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
}
else
{
lean_object* v_a_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_566_; 
lean_dec_ref(v___y_461_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_455_);
lean_dec_ref(v_e_380_);
v_a_559_ = lean_ctor_get(v___x_466_, 0);
v_isSharedCheck_566_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_566_ == 0)
{
v___x_561_ = v___x_466_;
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_a_559_);
lean_dec(v___x_466_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_564_; 
if (v_isShared_562_ == 0)
{
v___x_564_ = v___x_561_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v_a_559_);
v___x_564_ = v_reuseFailAlloc_565_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
return v___x_564_;
}
}
}
}
v___jp_567_:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v___x_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
return v___x_569_;
}
v___jp_570_:
{
if (lean_obj_tag(v_e_380_) == 7)
{
lean_object* v_binderName_577_; lean_object* v_binderType_578_; lean_object* v_body_579_; uint8_t v_binderInfo_580_; lean_object* v___x_581_; 
v_binderName_577_ = lean_ctor_get(v_e_380_, 0);
v_binderType_578_ = lean_ctor_get(v_e_380_, 1);
v_body_579_ = lean_ctor_get(v_e_380_, 2);
v_binderInfo_580_ = lean_ctor_get_uint8(v_e_380_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_578_);
v___x_581_ = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_578_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_581_) == 0)
{
lean_object* v_a_582_; uint8_t v___x_583_; 
v_a_582_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v___x_581_, 1);
v___x_583_ = l_Lean_Expr_hasLooseBVars(v_body_579_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; 
lean_inc_ref(v_body_579_);
lean_inc_ref(v_binderType_578_);
v___x_584_ = l_Lean_Meta_isProp(v_binderType_578_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_584_) == 0)
{
lean_object* v_a_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_628_; 
v_a_585_ = lean_ctor_get(v___x_584_, 0);
v_isSharedCheck_628_ = !lean_is_exclusive(v___x_584_);
if (v_isSharedCheck_628_ == 0)
{
v___x_587_ = v___x_584_;
v_isShared_588_ = v_isSharedCheck_628_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_a_585_);
lean_dec(v___x_584_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_628_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
uint8_t v___x_589_; 
v___x_589_ = lean_unbox(v_a_585_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; 
lean_del_object(v___x_587_);
lean_inc_ref(v_binderType_578_);
v___x_590_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_binderType_578_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_590_) == 0)
{
lean_object* v_a_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_615_; 
v_a_591_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_615_ == 0)
{
v___x_593_ = v___x_590_;
v_isShared_594_ = v_isSharedCheck_615_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_a_591_);
lean_dec(v___x_590_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_615_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
if (lean_obj_tag(v_a_591_) == 1)
{
lean_object* v_val_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; uint8_t v___x_605_; lean_object* v___x_607_; 
v_val_595_ = lean_ctor_get(v_a_591_, 0);
lean_inc(v_val_595_);
lean_dec_ref_known(v_a_591_, 1);
v___x_596_ = lean_box(0);
v___x_597_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_minscope___closed__11, &l_Lean_Meta_Sym_Simp_minscope___closed__11_once, _init_l_Lean_Meta_Sym_Simp_minscope___closed__11);
v___x_598_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__13));
v___x_599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_599_, 0, v_a_582_);
lean_ctor_set(v___x_599_, 1, v___x_596_);
v___x_600_ = l_Lean_mkConst(v___x_598_, v___x_599_);
lean_inc_ref(v_binderType_578_);
lean_inc_ref_n(v_body_579_, 2);
v___x_601_ = l_Lean_mkApp3(v___x_600_, v_body_579_, v_binderType_578_, v_val_595_);
v___x_602_ = l_Lean_mkApp3(v___x_597_, v_e_380_, v_body_579_, v___x_601_);
v___x_603_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_603_, 0, v_body_579_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
v___x_604_ = lean_unbox(v_a_585_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*2, v___x_604_);
v___x_605_ = lean_unbox(v_a_585_);
lean_dec(v_a_585_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*2 + 1, v___x_605_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 0, v___x_603_);
v___x_607_ = v___x_593_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_603_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
else
{
lean_object* v___x_609_; uint8_t v___x_610_; uint8_t v___x_611_; lean_object* v___x_613_; 
lean_dec(v_a_591_);
lean_dec(v_a_582_);
lean_dec_ref(v_body_579_);
lean_dec_ref_known(v_e_380_, 3);
v___x_609_ = lean_alloc_ctor(0, 0, 2);
v___x_610_ = lean_unbox(v_a_585_);
lean_ctor_set_uint8(v___x_609_, 0, v___x_610_);
v___x_611_ = lean_unbox(v_a_585_);
lean_dec(v_a_585_);
lean_ctor_set_uint8(v___x_609_, 1, v___x_611_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 0, v___x_609_);
v___x_613_ = v___x_593_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_609_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
else
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_dec(v_a_585_);
lean_dec(v_a_582_);
lean_dec_ref(v_body_579_);
lean_dec_ref_known(v_e_380_, 3);
v_a_616_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_590_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_590_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
if (v_isShared_619_ == 0)
{
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_616_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
}
else
{
lean_object* v___x_624_; lean_object* v___x_626_; 
lean_dec(v_a_585_);
lean_dec(v_a_582_);
lean_dec_ref(v_body_579_);
lean_dec_ref_known(v_e_380_, 3);
v___x_624_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_624_, 0, v___x_583_);
lean_ctor_set_uint8(v___x_624_, 1, v___x_583_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_624_);
v___x_626_ = v___x_587_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v___x_624_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
}
}
else
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_636_; 
lean_dec(v_a_582_);
lean_dec_ref(v_body_579_);
lean_dec_ref_known(v_e_380_, 3);
v_a_629_ = lean_ctor_get(v___x_584_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___x_584_);
if (v_isSharedCheck_636_ == 0)
{
v___x_631_ = v___x_584_;
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v___x_584_);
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
lean_inc_ref(v_body_579_);
v___x_637_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_579_, v___y_574_);
if (lean_obj_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_732_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_732_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_732_ == 0)
{
v___x_640_ = v___x_637_;
v_isShared_641_ = v_isSharedCheck_732_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_a_638_);
lean_dec(v___x_637_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_732_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_642_ = l_Lean_Expr_cleanupAnnotations(v_a_638_);
lean_dec(v_a_638_);
v___x_643_ = l_Lean_Expr_isApp(v___x_642_);
if (v___x_643_ == 0)
{
lean_dec_ref(v___x_642_);
lean_del_object(v___x_640_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
goto v___jp_567_;
}
else
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = l_Lean_Expr_appFnCleanup___redArg(v___x_642_);
v___x_645_ = l_Lean_Expr_isApp(v___x_644_);
if (v___x_645_ == 0)
{
lean_dec_ref(v___x_644_);
lean_dec_ref(v___x_642_);
lean_del_object(v___x_640_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
goto v___jp_567_;
}
else
{
lean_object* v_arg_646_; lean_object* v_arg_647_; lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_arg_646_ = lean_ctor_get(v___x_642_, 1);
lean_inc_ref(v_arg_646_);
lean_dec_ref(v___x_642_);
v_arg_647_ = lean_ctor_get(v___x_644_, 1);
lean_inc_ref(v_arg_647_);
v___x_648_ = l_Lean_Expr_appFnCleanup___redArg(v___x_644_);
lean_dec_ref(v___x_644_);
v___x_649_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_650_ = l_Lean_Expr_isConstOf(v___x_648_, v___x_649_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; uint8_t v___x_652_; 
lean_del_object(v___x_640_);
v___x_651_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_652_ = l_Lean_Expr_isConstOf(v___x_648_, v___x_651_);
lean_dec_ref(v___x_648_);
if (v___x_652_ == 0)
{
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
goto v___jp_567_;
}
else
{
uint8_t v___x_653_; 
v___x_653_ = l_Lean_Expr_hasLooseBVars(v_arg_646_);
if (v___x_653_ == 0)
{
lean_inc_ref(v_binderType_578_);
lean_inc(v_binderName_577_);
v___y_452_ = v___x_650_;
v___y_453_ = v___y_572_;
v___y_454_ = v_binderInfo_580_;
v___y_455_ = v_a_582_;
v___y_456_ = v___y_573_;
v___y_457_ = v_binderName_577_;
v___y_458_ = v_arg_647_;
v___y_459_ = v_binderType_578_;
v___y_460_ = v___y_574_;
v___y_461_ = v_arg_646_;
v___y_462_ = v___y_575_;
v___y_463_ = v___x_583_;
v___y_464_ = v___y_571_;
v___y_465_ = v___y_576_;
goto v___jp_451_;
}
else
{
uint8_t v___x_654_; 
v___x_654_ = l_Lean_Expr_hasLooseBVars(v_arg_647_);
if (v___x_654_ == 0)
{
lean_inc_ref(v_binderType_578_);
lean_inc(v_binderName_577_);
v___y_452_ = v___x_650_;
v___y_453_ = v___y_572_;
v___y_454_ = v_binderInfo_580_;
v___y_455_ = v_a_582_;
v___y_456_ = v___y_573_;
v___y_457_ = v_binderName_577_;
v___y_458_ = v_arg_647_;
v___y_459_ = v_binderType_578_;
v___y_460_ = v___y_574_;
v___y_461_ = v_arg_646_;
v___y_462_ = v___y_575_;
v___y_463_ = v___x_650_;
v___y_464_ = v___y_571_;
v___y_465_ = v___y_576_;
goto v___jp_451_;
}
else
{
lean_inc(v_binderName_577_);
lean_inc_ref(v_binderType_578_);
v___y_392_ = v_binderType_578_;
v___y_393_ = v_arg_646_;
v___y_394_ = v___x_650_;
v___y_395_ = v_binderInfo_580_;
v___y_396_ = v_a_582_;
v___y_397_ = v_binderName_577_;
v___y_398_ = v_arg_647_;
v___y_399_ = v___y_571_;
v___y_400_ = v___y_572_;
v___y_401_ = v___y_573_;
v___y_402_ = v___y_574_;
v___y_403_ = v___y_575_;
v___y_404_ = v___y_576_;
goto v___jp_391_;
}
}
}
}
else
{
uint8_t v___x_655_; 
lean_dec_ref(v___x_648_);
v___x_655_ = l_Lean_Expr_hasLooseBVars(v_arg_646_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; 
lean_del_object(v___x_640_);
lean_inc_ref(v_arg_647_);
lean_inc_ref(v_binderType_578_);
lean_inc(v_binderName_577_);
v___x_656_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_binderName_577_, v_binderInfo_580_, v_binderType_578_, v_arg_647_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_656_) == 0)
{
lean_object* v_a_657_; lean_object* v___x_658_; 
v_a_657_ = lean_ctor_get(v___x_656_, 0);
lean_inc(v_a_657_);
lean_dec_ref_known(v___x_656_, 1);
lean_inc_ref(v_arg_646_);
v___x_658_ = l_Lean_Meta_Sym_mkOrS(v_a_657_, v_arg_646_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_658_) == 0)
{
lean_object* v_a_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_674_; 
v_a_659_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_674_ == 0)
{
v___x_661_ = v___x_658_;
v_isShared_662_ = v_isSharedCheck_674_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_a_659_);
lean_dec(v___x_658_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_674_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_663_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__19));
v___x_664_ = lean_box(0);
v___x_665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_665_, 0, v_a_582_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
v___x_666_ = l_Lean_mkConst(v___x_663_, v___x_665_);
lean_inc_ref_n(v_binderType_578_, 2);
lean_inc(v_binderName_577_);
v___x_667_ = l_Lean_mkLambda(v_binderName_577_, v_binderInfo_580_, v_binderType_578_, v_arg_647_);
v___x_668_ = l_Lean_mkApp3(v___x_666_, v_binderType_578_, v___x_667_, v_arg_646_);
lean_inc(v_a_659_);
v___x_669_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_659_, v___x_668_);
v___x_670_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_670_, 0, v_a_659_);
lean_ctor_set(v___x_670_, 1, v___x_669_);
lean_ctor_set_uint8(v___x_670_, sizeof(void*)*2, v___x_655_);
lean_ctor_set_uint8(v___x_670_, sizeof(void*)*2 + 1, v___x_655_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 0, v___x_670_);
v___x_672_ = v___x_661_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v___x_670_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
else
{
lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v_a_675_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_658_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_dec(v___x_658_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_675_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v_a_683_ = lean_ctor_get(v___x_656_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_656_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_656_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_656_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
else
{
uint8_t v___x_691_; uint8_t v___x_692_; 
v___x_691_ = 0;
v___x_692_ = l_Lean_Expr_hasLooseBVars(v_arg_647_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; 
lean_del_object(v___x_640_);
lean_inc_ref(v_arg_646_);
lean_inc_ref(v_binderType_578_);
lean_inc(v_binderName_577_);
v___x_693_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_binderName_577_, v_binderInfo_580_, v_binderType_578_, v_arg_646_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_693_) == 0)
{
lean_object* v_a_694_; lean_object* v___x_695_; 
v_a_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_a_694_);
lean_dec_ref_known(v___x_693_, 1);
lean_inc_ref(v_arg_647_);
v___x_695_ = l_Lean_Meta_Sym_mkOrS(v_arg_647_, v_a_694_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_695_) == 0)
{
lean_object* v_a_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_711_; 
v_a_696_ = lean_ctor_get(v___x_695_, 0);
v_isSharedCheck_711_ = !lean_is_exclusive(v___x_695_);
if (v_isSharedCheck_711_ == 0)
{
v___x_698_ = v___x_695_;
v_isShared_699_ = v_isSharedCheck_711_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_a_696_);
lean_dec(v___x_695_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_711_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
v___x_700_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__21));
v___x_701_ = lean_box(0);
v___x_702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_702_, 0, v_a_582_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
v___x_703_ = l_Lean_mkConst(v___x_700_, v___x_702_);
lean_inc_ref_n(v_binderType_578_, 2);
lean_inc(v_binderName_577_);
v___x_704_ = l_Lean_mkLambda(v_binderName_577_, v_binderInfo_580_, v_binderType_578_, v_arg_646_);
v___x_705_ = l_Lean_mkApp3(v___x_703_, v_binderType_578_, v_arg_647_, v___x_704_);
lean_inc(v_a_696_);
v___x_706_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_mkPropEqSymm(v_e_380_, v_a_696_, v___x_705_);
v___x_707_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_707_, 0, v_a_696_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
lean_ctor_set_uint8(v___x_707_, sizeof(void*)*2, v___x_691_);
lean_ctor_set_uint8(v___x_707_, sizeof(void*)*2 + 1, v___x_691_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 0, v___x_707_);
v___x_709_ = v___x_698_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_707_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
else
{
lean_object* v_a_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_719_; 
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v_a_712_ = lean_ctor_get(v___x_695_, 0);
v_isSharedCheck_719_ = !lean_is_exclusive(v___x_695_);
if (v_isSharedCheck_719_ == 0)
{
v___x_714_ = v___x_695_;
v_isShared_715_ = v_isSharedCheck_719_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_a_712_);
lean_dec(v___x_695_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_719_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_717_; 
if (v_isShared_715_ == 0)
{
v___x_717_ = v___x_714_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_a_712_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
}
}
}
}
else
{
lean_object* v_a_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_727_; 
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v_a_720_ = lean_ctor_get(v___x_693_, 0);
v_isSharedCheck_727_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_727_ == 0)
{
v___x_722_ = v___x_693_;
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_a_720_);
lean_dec(v___x_693_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_725_; 
if (v_isShared_723_ == 0)
{
v___x_725_ = v___x_722_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_a_720_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
}
else
{
lean_object* v___x_728_; lean_object* v___x_730_; 
lean_dec_ref(v_arg_647_);
lean_dec_ref(v_arg_646_);
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v___x_728_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_728_);
v___x_730_ = v___x_640_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_728_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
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
lean_object* v_a_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_740_; 
lean_dec(v_a_582_);
lean_dec_ref_known(v_e_380_, 3);
v_a_733_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_740_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_740_ == 0)
{
v___x_735_ = v___x_637_;
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_a_733_);
lean_dec(v___x_637_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_738_; 
if (v_isShared_736_ == 0)
{
v___x_738_ = v___x_735_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_a_733_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
}
else
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_748_; 
lean_dec_ref_known(v_e_380_, 3);
v_a_741_ = lean_ctor_get(v___x_581_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_581_);
if (v_isSharedCheck_748_ == 0)
{
v___x_743_ = v___x_581_;
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_581_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_a_741_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
else
{
lean_object* v___x_749_; lean_object* v___x_750_; 
lean_dec_ref(v_e_380_);
v___x_749_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v___x_750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_750_, 0, v___x_749_);
return v___x_750_;
}
}
v___jp_751_:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v___x_753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_minscope___boxed(lean_object* v_e_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_Lean_Meta_Sym_Simp_minscope(v_e_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
lean_dec(v_a_1041_);
lean_dec_ref(v_a_1040_);
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(lean_object* v_idx_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1051_ = l_Lean_Expr_bvar___override(v_idx_1048_);
v___x_1052_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1051_, v___y_1049_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg___boxed(lean_object* v_idx_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v_idx_1053_, v___y_1054_);
lean_dec(v___y_1054_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(lean_object* v_idx_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___x_1065_; 
v___x_1065_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v_idx_1057_, v___y_1059_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___boxed(lean_object* v_idx_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0(v_idx_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(lean_object* v_e_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0_spec__0___redArg(v___x_1083_, v_a_1077_);
if (lean_obj_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1084_, 1);
v___x_1086_ = lean_unsigned_to_nat(1u);
v___x_1087_ = lean_mk_empty_array_with_capacity(v___x_1086_);
v___x_1088_ = lean_array_push(v___x_1087_, v_a_1085_);
v___x_1089_ = l_Lean_Meta_Sym_betaS(v_e_1075_, v___x_1088_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
return v___x_1089_;
}
else
{
lean_dec_ref(v_e_1075_);
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0___boxed(lean_object* v_e_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_e_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec_ref(v_a_1091_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(lean_object* v_e_1099_){
_start:
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = l_Lean_Expr_cleanupAnnotations(v_e_1099_);
v___x_1105_ = l_Lean_Expr_isApp(v___x_1104_);
if (v___x_1105_ == 0)
{
lean_dec_ref(v___x_1104_);
goto v___jp_1101_;
}
else
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1104_);
v___x_1107_ = l_Lean_Expr_isApp(v___x_1106_);
if (v___x_1107_ == 0)
{
lean_dec_ref(v___x_1106_);
lean_dec_ref(v___x_1104_);
goto v___jp_1101_;
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1108_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1106_);
v___x_1109_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__23));
v___x_1110_ = l_Lean_Expr_isConstOf(v___x_1108_, v___x_1109_);
lean_dec_ref(v___x_1108_);
if (v___x_1110_ == 0)
{
lean_dec_ref(v___x_1106_);
lean_dec_ref(v___x_1104_);
goto v___jp_1101_;
}
else
{
lean_object* v_arg_1111_; lean_object* v_arg_1112_; lean_object* v___y_1114_; 
v_arg_1111_ = lean_ctor_get(v___x_1104_, 1);
lean_inc_ref(v_arg_1111_);
lean_dec_ref(v___x_1104_);
v_arg_1112_ = lean_ctor_get(v___x_1106_, 1);
lean_inc_ref(v_arg_1112_);
lean_dec_ref(v___x_1106_);
if (lean_obj_tag(v_arg_1111_) == 6)
{
lean_object* v_binderName_1119_; 
v_binderName_1119_ = lean_ctor_get(v_arg_1111_, 0);
lean_inc(v_binderName_1119_);
v___y_1114_ = v_binderName_1119_;
goto v___jp_1113_;
}
else
{
lean_object* v___x_1120_; 
v___x_1120_ = lean_box(0);
v___y_1114_ = v___x_1120_;
goto v___jp_1113_;
}
v___jp_1113_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v_arg_1111_);
lean_ctor_set(v___x_1115_, 1, v___y_1114_);
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v_arg_1112_);
lean_ctor_set(v___x_1116_, 1, v___x_1115_);
v___x_1117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1116_);
v___x_1118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
return v___x_1118_;
}
}
}
}
v___jp_1101_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = lean_box(0);
v___x_1103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1102_);
return v___x_1103_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg___boxed(lean_object* v_e_1121_, lean_object* v_a_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_e_1121_);
lean_dec_ref(v_e_1121_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(lean_object* v_e_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_e_1124_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___boxed(lean_object* v_e_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f(v_e_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
lean_dec(v_a_1139_);
lean_dec_ref(v_a_1138_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec_ref(v_e_1133_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(lean_object* v_x_1142_, uint8_t v_bi_1143_, lean_object* v_t_1144_, lean_object* v_b_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v___y_1154_; lean_object* v___x_1157_; uint8_t v_debug_1158_; 
v___x_1157_ = lean_st_ref_get(v___y_1147_);
v_debug_1158_ = lean_ctor_get_uint8(v___x_1157_, sizeof(void*)*13);
lean_dec(v___x_1157_);
if (v_debug_1158_ == 0)
{
v___y_1154_ = v___y_1147_;
goto v___jp_1153_;
}
else
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1144_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
if (lean_obj_tag(v___x_1159_) == 0)
{
lean_object* v___x_1160_; 
lean_dec_ref_known(v___x_1159_, 1);
v___x_1160_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
if (lean_obj_tag(v___x_1160_) == 0)
{
lean_dec_ref_known(v___x_1160_, 1);
v___y_1154_ = v___y_1147_;
goto v___jp_1153_;
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec_ref(v_b_1145_);
lean_dec_ref(v_t_1144_);
lean_dec(v_x_1142_);
v_a_1161_ = lean_ctor_get(v___x_1160_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1160_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1160_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1176_; 
lean_dec_ref(v_b_1145_);
lean_dec_ref(v_t_1144_);
lean_dec(v_x_1142_);
v_a_1169_ = lean_ctor_get(v___x_1159_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1171_ = v___x_1159_;
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___x_1159_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
}
v___jp_1153_:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = l_Lean_Expr_lam___override(v_x_1142_, v_t_1144_, v_b_1145_, v_bi_1143_);
v___x_1156_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1155_, v___y_1154_);
return v___x_1156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg___boxed(lean_object* v_x_1177_, lean_object* v_bi_1178_, lean_object* v_t_1179_, lean_object* v_b_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
uint8_t v_bi_boxed_1188_; lean_object* v_res_1189_; 
v_bi_boxed_1188_ = lean_unbox(v_bi_1178_);
v_res_1189_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_x_1177_, v_bi_boxed_1188_, v_t_1179_, v_b_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(lean_object* v_x_1190_, uint8_t v_bi_1191_, lean_object* v_t_1192_, lean_object* v_b_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_x_1190_, v_bi_1191_, v_t_1192_, v_b_1193_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___boxed(lean_object* v_x_1205_, lean_object* v_bi_1206_, lean_object* v_t_1207_, lean_object* v_b_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
uint8_t v_bi_boxed_1219_; lean_object* v_res_1220_; 
v_bi_boxed_1219_ = lean_unbox(v_bi_1206_);
v_res_1220_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0(v_x_1205_, v_bi_boxed_1219_, v_t_1207_, v_b_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0(lean_object* v_arg_1221_, lean_object* v_q_u03b1_1222_, lean_object* v_qb_1223_, lean_object* v_qBinderName_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v___x_1232_; 
lean_inc_ref(v_q_u03b1_1222_);
v___x_1232_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_q_u03b1_1222_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1232_) == 0)
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1307_; 
v_a_1233_ = lean_ctor_get(v___x_1232_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1235_ = v___x_1232_;
v_isShared_1236_ = v_isSharedCheck_1307_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v___x_1232_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1307_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
if (lean_obj_tag(v_a_1233_) == 1)
{
lean_object* v_val_1237_; lean_object* v___x_1238_; 
lean_del_object(v___x_1235_);
v_val_1237_ = lean_ctor_get(v_a_1233_, 0);
lean_inc(v_val_1237_);
lean_dec_ref_known(v_a_1233_, 1);
lean_inc_ref(v_q_u03b1_1222_);
v___x_1238_ = l_Lean_Meta_Sym_getLevel___redArg(v_q_u03b1_1222_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1240_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_a_1239_);
lean_dec_ref_known(v___x_1238_, 1);
lean_inc_ref(v_qb_1223_);
v___x_1240_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_qb_1223_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1240_) == 0)
{
lean_object* v_a_1241_; lean_object* v___x_1242_; 
v_a_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc(v_a_1241_);
lean_dec_ref_known(v___x_1240_, 1);
lean_inc_ref(v_arg_1221_);
v___x_1242_ = l_Lean_Meta_Sym_mkOrS(v_a_1241_, v_arg_1221_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1242_) == 0)
{
lean_object* v_a_1243_; uint8_t v___x_1244_; lean_object* v___x_1245_; 
v_a_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1242_, 1);
v___x_1244_ = 0;
lean_inc_ref(v_q_u03b1_1222_);
v___x_1245_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_qBinderName_1224_, v___x_1244_, v_q_u03b1_1222_, v_a_1243_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v___x_1247_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
lean_inc_ref(v_q_u03b1_1222_);
lean_inc(v_a_1239_);
v___x_1247_ = l_Lean_Meta_Sym_mkExistsS(v_a_1239_, v_q_u03b1_1222_, v_a_1246_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
if (lean_obj_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1262_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1250_ = v___x_1247_;
v_isShared_1251_ = v_isSharedCheck_1262_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_a_1248_);
lean_dec(v___x_1247_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1262_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1260_; 
v___x_1252_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__29));
v___x_1253_ = lean_box(0);
v___x_1254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_a_1239_);
lean_ctor_set(v___x_1254_, 1, v___x_1253_);
v___x_1255_ = l_Lean_mkConst(v___x_1252_, v___x_1254_);
v___x_1256_ = l_Lean_mkApp4(v___x_1255_, v_q_u03b1_1222_, v_val_1237_, v_qb_1223_, v_arg_1221_);
v___x_1257_ = 0;
v___x_1258_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1258_, 0, v_a_1248_);
lean_ctor_set(v___x_1258_, 1, v___x_1256_);
lean_ctor_set_uint8(v___x_1258_, sizeof(void*)*2, v___x_1257_);
lean_ctor_set_uint8(v___x_1258_, sizeof(void*)*2 + 1, v___x_1257_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 0, v___x_1258_);
v___x_1260_ = v___x_1250_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1258_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
return v___x_1260_;
}
}
}
else
{
lean_object* v_a_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1270_; 
lean_dec(v_a_1239_);
lean_dec(v_val_1237_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1263_ = lean_ctor_get(v___x_1247_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1265_ = v___x_1247_;
v_isShared_1266_ = v_isSharedCheck_1270_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_a_1263_);
lean_dec(v___x_1247_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1270_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1268_; 
if (v_isShared_1266_ == 0)
{
v___x_1268_ = v___x_1265_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v_a_1263_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
return v___x_1268_;
}
}
}
}
else
{
lean_object* v_a_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1278_; 
lean_dec(v_a_1239_);
lean_dec(v_val_1237_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1271_ = lean_ctor_get(v___x_1245_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1245_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1273_ = v___x_1245_;
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_a_1271_);
lean_dec(v___x_1245_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1276_; 
if (v_isShared_1274_ == 0)
{
v___x_1276_ = v___x_1273_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_a_1271_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
}
}
else
{
lean_object* v_a_1279_; lean_object* v___x_1281_; uint8_t v_isShared_1282_; uint8_t v_isSharedCheck_1286_; 
lean_dec(v_a_1239_);
lean_dec(v_val_1237_);
lean_dec(v_qBinderName_1224_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1279_ = lean_ctor_get(v___x_1242_, 0);
v_isSharedCheck_1286_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1281_ = v___x_1242_;
v_isShared_1282_ = v_isSharedCheck_1286_;
goto v_resetjp_1280_;
}
else
{
lean_inc(v_a_1279_);
lean_dec(v___x_1242_);
v___x_1281_ = lean_box(0);
v_isShared_1282_ = v_isSharedCheck_1286_;
goto v_resetjp_1280_;
}
v_resetjp_1280_:
{
lean_object* v___x_1284_; 
if (v_isShared_1282_ == 0)
{
v___x_1284_ = v___x_1281_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_a_1279_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
else
{
lean_object* v_a_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1294_; 
lean_dec(v_a_1239_);
lean_dec(v_val_1237_);
lean_dec(v_qBinderName_1224_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1287_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1289_ = v___x_1240_;
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_a_1287_);
lean_dec(v___x_1240_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_a_1287_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
}
else
{
lean_object* v_a_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1302_; 
lean_dec(v_val_1237_);
lean_dec(v_qBinderName_1224_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1295_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1302_ == 0)
{
v___x_1297_ = v___x_1238_;
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_a_1295_);
lean_dec(v___x_1238_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1300_; 
if (v_isShared_1298_ == 0)
{
v___x_1300_ = v___x_1297_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v_a_1295_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
}
}
else
{
lean_object* v___x_1303_; lean_object* v___x_1305_; 
lean_dec(v_a_1233_);
lean_dec(v_qBinderName_1224_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v___x_1303_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_1236_ == 0)
{
lean_ctor_set(v___x_1235_, 0, v___x_1303_);
v___x_1305_ = v___x_1235_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
}
else
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1315_; 
lean_dec(v_qBinderName_1224_);
lean_dec_ref(v_qb_1223_);
lean_dec_ref(v_q_u03b1_1222_);
lean_dec_ref(v_arg_1221_);
v_a_1308_ = lean_ctor_get(v___x_1232_, 0);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1310_ = v___x_1232_;
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1232_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_a_1308_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___lam__0___boxed(lean_object* v_arg_1316_, lean_object* v_q_u03b1_1317_, lean_object* v_qb_1318_, lean_object* v_qBinderName_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_1316_, v_q_u03b1_1317_, v_qb_1318_, v_qBinderName_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists(lean_object* v_e_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_){
_start:
{
lean_object* v___x_1342_; 
v___x_1342_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1328_, v_a_1335_);
if (lean_obj_tag(v___x_1342_) == 0)
{
lean_object* v_a_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_a_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc(v_a_1343_);
lean_dec_ref_known(v___x_1342_, 1);
v___x_1344_ = l_Lean_Expr_cleanupAnnotations(v_a_1343_);
lean_dec(v_a_1343_);
v___x_1345_ = l_Lean_Expr_isApp(v___x_1344_);
if (v___x_1345_ == 0)
{
lean_dec_ref(v___x_1344_);
goto v___jp_1339_;
}
else
{
lean_object* v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1344_);
v___x_1347_ = l_Lean_Expr_isApp(v___x_1346_);
if (v___x_1347_ == 0)
{
lean_dec_ref(v___x_1346_);
lean_dec_ref(v___x_1344_);
goto v___jp_1339_;
}
else
{
lean_object* v_arg_1348_; lean_object* v_arg_1349_; lean_object* v_r_u03b1_1351_; lean_object* v_rb_1352_; lean_object* v_rBinderName_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___x_1444_; lean_object* v___x_1445_; uint8_t v___x_1446_; 
v_arg_1348_ = lean_ctor_get(v___x_1344_, 1);
lean_inc_ref(v_arg_1348_);
lean_dec_ref(v___x_1344_);
v_arg_1349_ = lean_ctor_get(v___x_1346_, 1);
lean_inc_ref(v_arg_1349_);
v___x_1444_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1346_);
lean_dec_ref(v___x_1346_);
v___x_1445_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_1446_ = l_Lean_Expr_isConstOf(v___x_1444_, v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_1448_ = l_Lean_Expr_isConstOf(v___x_1444_, v___x_1447_);
lean_dec_ref(v___x_1444_);
if (v___x_1448_ == 0)
{
lean_dec_ref(v_arg_1349_);
lean_dec_ref(v_arg_1348_);
goto v___jp_1339_;
}
else
{
lean_object* v___x_1449_; lean_object* v_a_1450_; 
v___x_1449_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_1349_);
v_a_1450_ = lean_ctor_get(v___x_1449_, 0);
lean_inc(v_a_1450_);
lean_dec_ref(v___x_1449_);
if (lean_obj_tag(v_a_1450_) == 1)
{
lean_object* v_val_1451_; lean_object* v_snd_1452_; lean_object* v_fst_1453_; lean_object* v_fst_1454_; lean_object* v_snd_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1525_; 
lean_dec_ref(v_arg_1349_);
v_val_1451_ = lean_ctor_get(v_a_1450_, 0);
lean_inc(v_val_1451_);
lean_dec_ref_known(v_a_1450_, 1);
v_snd_1452_ = lean_ctor_get(v_val_1451_, 1);
lean_inc(v_snd_1452_);
v_fst_1453_ = lean_ctor_get(v_val_1451_, 0);
lean_inc(v_fst_1453_);
lean_dec(v_val_1451_);
v_fst_1454_ = lean_ctor_get(v_snd_1452_, 0);
v_snd_1455_ = lean_ctor_get(v_snd_1452_, 1);
v_isSharedCheck_1525_ = !lean_is_exclusive(v_snd_1452_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1457_ = v_snd_1452_;
v_isShared_1458_ = v_isSharedCheck_1525_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_snd_1455_);
lean_inc(v_fst_1454_);
lean_dec(v_snd_1452_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1525_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1459_; 
lean_inc(v_fst_1453_);
v___x_1459_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1453_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v___x_1461_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1460_);
lean_dec_ref_known(v___x_1459_, 1);
lean_inc(v_fst_1454_);
v___x_1461_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1454_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1463_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1461_, 1);
lean_inc_ref(v_arg_1348_);
v___x_1463_ = l_Lean_Meta_Sym_mkAndS(v_a_1462_, v_arg_1348_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_a_1464_);
lean_dec_ref_known(v___x_1463_, 1);
v___x_1465_ = 0;
lean_inc(v_fst_1453_);
v___x_1466_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_1455_, v___x_1465_, v_fst_1453_, v_a_1464_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1468_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc(v_a_1467_);
lean_dec_ref_known(v___x_1466_, 1);
lean_inc(v_fst_1453_);
lean_inc(v_a_1460_);
v___x_1468_ = l_Lean_Meta_Sym_mkExistsS(v_a_1460_, v_fst_1453_, v_a_1467_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1468_) == 0)
{
lean_object* v_a_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1484_; 
v_a_1469_ = lean_ctor_get(v___x_1468_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v___x_1468_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1471_ = v___x_1468_;
v_isShared_1472_ = v_isSharedCheck_1484_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_a_1469_);
lean_dec(v___x_1468_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1484_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1473_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__31));
v___x_1474_ = lean_box(0);
if (v_isShared_1458_ == 0)
{
lean_ctor_set_tag(v___x_1457_, 1);
lean_ctor_set(v___x_1457_, 1, v___x_1474_);
lean_ctor_set(v___x_1457_, 0, v_a_1460_);
v___x_1476_ = v___x_1457_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_a_1460_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v___x_1474_);
v___x_1476_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1481_; 
v___x_1477_ = l_Lean_mkConst(v___x_1473_, v___x_1476_);
v___x_1478_ = l_Lean_mkApp3(v___x_1477_, v_fst_1453_, v_fst_1454_, v_arg_1348_);
v___x_1479_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1479_, 0, v_a_1469_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
lean_ctor_set_uint8(v___x_1479_, sizeof(void*)*2, v___x_1446_);
lean_ctor_set_uint8(v___x_1479_, sizeof(void*)*2 + 1, v___x_1446_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 0, v___x_1479_);
v___x_1481_ = v___x_1471_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1479_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
return v___x_1481_;
}
}
}
}
else
{
lean_object* v_a_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1492_; 
lean_dec(v_a_1460_);
lean_del_object(v___x_1457_);
lean_dec(v_fst_1454_);
lean_dec(v_fst_1453_);
lean_dec_ref(v_arg_1348_);
v_a_1485_ = lean_ctor_get(v___x_1468_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1468_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1487_ = v___x_1468_;
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_a_1485_);
lean_dec(v___x_1468_);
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
}
else
{
lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1500_; 
lean_dec(v_a_1460_);
lean_del_object(v___x_1457_);
lean_dec(v_fst_1454_);
lean_dec(v_fst_1453_);
lean_dec_ref(v_arg_1348_);
v_a_1493_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1495_ = v___x_1466_;
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_dec(v___x_1466_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1498_; 
if (v_isShared_1496_ == 0)
{
v___x_1498_ = v___x_1495_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_a_1493_);
v___x_1498_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
return v___x_1498_;
}
}
}
}
else
{
lean_object* v_a_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1508_; 
lean_dec(v_a_1460_);
lean_del_object(v___x_1457_);
lean_dec(v_snd_1455_);
lean_dec(v_fst_1454_);
lean_dec(v_fst_1453_);
lean_dec_ref(v_arg_1348_);
v_a_1501_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1503_ = v___x_1463_;
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_a_1501_);
lean_dec(v___x_1463_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_a_1501_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
}
else
{
lean_object* v_a_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1516_; 
lean_dec(v_a_1460_);
lean_del_object(v___x_1457_);
lean_dec(v_snd_1455_);
lean_dec(v_fst_1454_);
lean_dec(v_fst_1453_);
lean_dec_ref(v_arg_1348_);
v_a_1509_ = lean_ctor_get(v___x_1461_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1511_ = v___x_1461_;
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_a_1509_);
lean_dec(v___x_1461_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1516_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1514_; 
if (v_isShared_1512_ == 0)
{
v___x_1514_ = v___x_1511_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_a_1509_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
}
else
{
lean_object* v_a_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1524_; 
lean_del_object(v___x_1457_);
lean_dec(v_snd_1455_);
lean_dec(v_fst_1454_);
lean_dec(v_fst_1453_);
lean_dec_ref(v_arg_1348_);
v_a_1517_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1524_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1524_ == 0)
{
v___x_1519_ = v___x_1459_;
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_a_1517_);
lean_dec(v___x_1459_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v___x_1522_; 
if (v_isShared_1520_ == 0)
{
v___x_1522_ = v___x_1519_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_a_1517_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
return v___x_1522_;
}
}
}
}
}
else
{
lean_object* v___x_1526_; lean_object* v_a_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1610_; 
lean_dec(v_a_1450_);
v___x_1526_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_1348_);
lean_dec_ref(v_arg_1348_);
v_a_1527_ = lean_ctor_get(v___x_1526_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___x_1526_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1529_ = v___x_1526_;
v_isShared_1530_ = v_isSharedCheck_1610_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_a_1527_);
lean_dec(v___x_1526_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1610_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
if (lean_obj_tag(v_a_1527_) == 1)
{
lean_object* v_val_1531_; lean_object* v_snd_1532_; lean_object* v_fst_1533_; lean_object* v_fst_1534_; lean_object* v_snd_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1605_; 
lean_del_object(v___x_1529_);
v_val_1531_ = lean_ctor_get(v_a_1527_, 0);
lean_inc(v_val_1531_);
lean_dec_ref_known(v_a_1527_, 1);
v_snd_1532_ = lean_ctor_get(v_val_1531_, 1);
lean_inc(v_snd_1532_);
v_fst_1533_ = lean_ctor_get(v_val_1531_, 0);
lean_inc(v_fst_1533_);
lean_dec(v_val_1531_);
v_fst_1534_ = lean_ctor_get(v_snd_1532_, 0);
v_snd_1535_ = lean_ctor_get(v_snd_1532_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_snd_1532_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1537_ = v_snd_1532_;
v_isShared_1538_ = v_isSharedCheck_1605_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_snd_1535_);
lean_inc(v_fst_1534_);
lean_dec(v_snd_1532_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1605_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___x_1539_; 
lean_inc(v_fst_1533_);
v___x_1539_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1533_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1539_) == 0)
{
lean_object* v_a_1540_; lean_object* v___x_1541_; 
v_a_1540_ = lean_ctor_get(v___x_1539_, 0);
lean_inc(v_a_1540_);
lean_dec_ref_known(v___x_1539_, 1);
lean_inc(v_fst_1534_);
v___x_1541_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1534_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1541_) == 0)
{
lean_object* v_a_1542_; lean_object* v___x_1543_; 
v_a_1542_ = lean_ctor_get(v___x_1541_, 0);
lean_inc(v_a_1542_);
lean_dec_ref_known(v___x_1541_, 1);
lean_inc_ref(v_arg_1349_);
v___x_1543_ = l_Lean_Meta_Sym_mkAndS(v_arg_1349_, v_a_1542_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; uint8_t v___x_1545_; lean_object* v___x_1546_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = 0;
lean_inc(v_fst_1533_);
v___x_1546_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_1535_, v___x_1545_, v_fst_1533_, v_a_1544_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1546_) == 0)
{
lean_object* v_a_1547_; lean_object* v___x_1548_; 
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1546_, 1);
lean_inc(v_fst_1533_);
lean_inc(v_a_1540_);
v___x_1548_ = l_Lean_Meta_Sym_mkExistsS(v_a_1540_, v_fst_1533_, v_a_1547_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1548_) == 0)
{
lean_object* v_a_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1564_; 
v_a_1549_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1551_ = v___x_1548_;
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_a_1549_);
lean_dec(v___x_1548_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1556_; 
v___x_1553_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__33));
v___x_1554_ = lean_box(0);
if (v_isShared_1538_ == 0)
{
lean_ctor_set_tag(v___x_1537_, 1);
lean_ctor_set(v___x_1537_, 1, v___x_1554_);
lean_ctor_set(v___x_1537_, 0, v_a_1540_);
v___x_1556_ = v___x_1537_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_a_1540_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v___x_1554_);
v___x_1556_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1561_; 
v___x_1557_ = l_Lean_mkConst(v___x_1553_, v___x_1556_);
v___x_1558_ = l_Lean_mkApp3(v___x_1557_, v_fst_1533_, v_arg_1349_, v_fst_1534_);
v___x_1559_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1559_, 0, v_a_1549_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
lean_ctor_set_uint8(v___x_1559_, sizeof(void*)*2, v___x_1446_);
lean_ctor_set_uint8(v___x_1559_, sizeof(void*)*2 + 1, v___x_1446_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 0, v___x_1559_);
v___x_1561_ = v___x_1551_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
else
{
lean_object* v_a_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1572_; 
lean_dec(v_a_1540_);
lean_del_object(v___x_1537_);
lean_dec(v_fst_1534_);
lean_dec(v_fst_1533_);
lean_dec_ref(v_arg_1349_);
v_a_1565_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1572_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1572_ == 0)
{
v___x_1567_ = v___x_1548_;
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_a_1565_);
lean_dec(v___x_1548_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1570_; 
if (v_isShared_1568_ == 0)
{
v___x_1570_ = v___x_1567_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_a_1565_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
}
}
else
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
lean_dec(v_a_1540_);
lean_del_object(v___x_1537_);
lean_dec(v_fst_1534_);
lean_dec(v_fst_1533_);
lean_dec_ref(v_arg_1349_);
v_a_1573_ = lean_ctor_get(v___x_1546_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1546_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1575_ = v___x_1546_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1546_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_a_1573_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
}
else
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1588_; 
lean_dec(v_a_1540_);
lean_del_object(v___x_1537_);
lean_dec(v_snd_1535_);
lean_dec(v_fst_1534_);
lean_dec(v_fst_1533_);
lean_dec_ref(v_arg_1349_);
v_a_1581_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1583_ = v___x_1543_;
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1543_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1581_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
lean_dec(v_a_1540_);
lean_del_object(v___x_1537_);
lean_dec(v_snd_1535_);
lean_dec(v_fst_1534_);
lean_dec(v_fst_1533_);
lean_dec_ref(v_arg_1349_);
v_a_1589_ = lean_ctor_get(v___x_1541_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v___x_1541_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1541_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
}
else
{
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1604_; 
lean_del_object(v___x_1537_);
lean_dec(v_snd_1535_);
lean_dec(v_fst_1534_);
lean_dec(v_fst_1533_);
lean_dec_ref(v_arg_1349_);
v_a_1597_ = lean_ctor_get(v___x_1539_, 0);
v_isSharedCheck_1604_ = !lean_is_exclusive(v___x_1539_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1599_ = v___x_1539_;
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v___x_1539_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___x_1602_; 
if (v_isShared_1600_ == 0)
{
v___x_1602_ = v___x_1599_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_a_1597_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
}
}
else
{
lean_object* v___x_1606_; lean_object* v___x_1608_; 
lean_dec(v_a_1527_);
lean_dec_ref(v_arg_1349_);
v___x_1606_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1606_, 0, v___x_1446_);
lean_ctor_set_uint8(v___x_1606_, 1, v___x_1446_);
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 0, v___x_1606_);
v___x_1608_ = v___x_1529_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1606_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
}
}
}
else
{
lean_object* v___x_1611_; lean_object* v_a_1612_; lean_object* v___x_1613_; 
lean_dec_ref(v___x_1444_);
v___x_1611_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_1349_);
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
lean_inc(v_a_1612_);
lean_dec_ref(v___x_1611_);
v___x_1613_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_matchExists_x3f___redArg(v_arg_1348_);
if (lean_obj_tag(v_a_1612_) == 0)
{
lean_object* v_a_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1627_; 
lean_dec_ref(v_arg_1348_);
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1627_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1627_ == 0)
{
v___x_1616_ = v___x_1613_;
v_isShared_1617_ = v_isSharedCheck_1627_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_a_1614_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1627_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
if (lean_obj_tag(v_a_1614_) == 0)
{
lean_object* v___x_1618_; lean_object* v___x_1620_; 
lean_dec_ref(v_arg_1349_);
v___x_1618_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 0, v___x_1618_);
v___x_1620_ = v___x_1616_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v___x_1618_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
else
{
lean_object* v_val_1622_; lean_object* v_snd_1623_; lean_object* v_fst_1624_; lean_object* v_fst_1625_; lean_object* v_snd_1626_; 
lean_del_object(v___x_1616_);
v_val_1622_ = lean_ctor_get(v_a_1614_, 0);
lean_inc(v_val_1622_);
lean_dec_ref_known(v_a_1614_, 1);
v_snd_1623_ = lean_ctor_get(v_val_1622_, 1);
lean_inc(v_snd_1623_);
v_fst_1624_ = lean_ctor_get(v_val_1622_, 0);
lean_inc(v_fst_1624_);
lean_dec(v_val_1622_);
v_fst_1625_ = lean_ctor_get(v_snd_1623_, 0);
lean_inc(v_fst_1625_);
v_snd_1626_ = lean_ctor_get(v_snd_1623_, 1);
lean_inc(v_snd_1626_);
lean_dec(v_snd_1623_);
v_r_u03b1_1351_ = v_fst_1624_;
v_rb_1352_ = v_fst_1625_;
v_rBinderName_1353_ = v_snd_1626_;
v___y_1354_ = v_a_1332_;
v___y_1355_ = v_a_1333_;
v___y_1356_ = v_a_1334_;
v___y_1357_ = v_a_1335_;
v___y_1358_ = v_a_1336_;
v___y_1359_ = v_a_1337_;
goto v___jp_1350_;
}
}
}
else
{
lean_object* v_val_1628_; lean_object* v_snd_1629_; lean_object* v_a_1630_; 
v_val_1628_ = lean_ctor_get(v_a_1612_, 0);
lean_inc(v_val_1628_);
lean_dec_ref_known(v_a_1612_, 1);
v_snd_1629_ = lean_ctor_get(v_val_1628_, 1);
lean_inc(v_snd_1629_);
v_a_1630_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_a_1630_);
lean_dec_ref(v___x_1613_);
if (lean_obj_tag(v_a_1630_) == 0)
{
lean_object* v_fst_1631_; lean_object* v_fst_1632_; lean_object* v_snd_1633_; lean_object* v___x_1634_; 
lean_dec_ref(v_arg_1349_);
v_fst_1631_ = lean_ctor_get(v_val_1628_, 0);
lean_inc(v_fst_1631_);
lean_dec(v_val_1628_);
v_fst_1632_ = lean_ctor_get(v_snd_1629_, 0);
lean_inc(v_fst_1632_);
v_snd_1633_ = lean_ctor_get(v_snd_1629_, 1);
lean_inc(v_snd_1633_);
lean_dec(v_snd_1629_);
v___x_1634_ = l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_1348_, v_fst_1631_, v_fst_1632_, v_snd_1633_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
return v___x_1634_;
}
else
{
lean_object* v_val_1635_; lean_object* v_snd_1636_; lean_object* v_fst_1637_; lean_object* v_fst_1638_; lean_object* v_snd_1639_; lean_object* v_fst_1640_; lean_object* v_fst_1641_; lean_object* v_snd_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1726_; 
v_val_1635_ = lean_ctor_get(v_a_1630_, 0);
lean_inc(v_val_1635_);
lean_dec_ref_known(v_a_1630_, 1);
v_snd_1636_ = lean_ctor_get(v_val_1635_, 1);
lean_inc(v_snd_1636_);
v_fst_1637_ = lean_ctor_get(v_val_1628_, 0);
lean_inc(v_fst_1637_);
lean_dec(v_val_1628_);
v_fst_1638_ = lean_ctor_get(v_snd_1629_, 0);
lean_inc(v_fst_1638_);
v_snd_1639_ = lean_ctor_get(v_snd_1629_, 1);
lean_inc(v_snd_1639_);
lean_dec(v_snd_1629_);
v_fst_1640_ = lean_ctor_get(v_val_1635_, 0);
lean_inc(v_fst_1640_);
lean_dec(v_val_1635_);
v_fst_1641_ = lean_ctor_get(v_snd_1636_, 0);
v_snd_1642_ = lean_ctor_get(v_snd_1636_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_snd_1636_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1644_ = v_snd_1636_;
v_isShared_1645_ = v_isSharedCheck_1726_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_snd_1642_);
lean_inc(v_fst_1641_);
lean_dec(v_snd_1636_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1726_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
uint8_t v___x_1646_; 
v___x_1646_ = lean_expr_eqv(v_fst_1637_, v_fst_1640_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; 
lean_del_object(v___x_1644_);
v___x_1647_ = l_Lean_Meta_Sym_Simp_pullExists___lam__0(v_arg_1348_, v_fst_1637_, v_fst_1638_, v_snd_1639_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1647_) == 0)
{
lean_object* v_a_1648_; 
v_a_1648_ = lean_ctor_get(v___x_1647_, 0);
if (lean_obj_tag(v_a_1648_) == 0)
{
lean_dec_ref_known(v___x_1647_, 1);
v_r_u03b1_1351_ = v_fst_1640_;
v_rb_1352_ = v_fst_1641_;
v_rBinderName_1353_ = v_snd_1642_;
v___y_1354_ = v_a_1332_;
v___y_1355_ = v_a_1333_;
v___y_1356_ = v_a_1334_;
v___y_1357_ = v_a_1335_;
v___y_1358_ = v_a_1336_;
v___y_1359_ = v_a_1337_;
goto v___jp_1350_;
}
else
{
lean_dec(v_snd_1642_);
lean_dec(v_fst_1641_);
lean_dec(v_fst_1640_);
lean_dec_ref(v_arg_1349_);
return v___x_1647_;
}
}
else
{
lean_dec(v_snd_1642_);
lean_dec(v_fst_1641_);
lean_dec(v_fst_1640_);
lean_dec_ref(v_arg_1349_);
return v___x_1647_;
}
}
else
{
uint8_t v___x_1649_; lean_object* v___x_1650_; 
lean_dec(v_snd_1642_);
lean_dec(v_fst_1640_);
lean_dec_ref(v_arg_1349_);
lean_dec_ref(v_arg_1348_);
v___x_1649_ = 0;
lean_inc(v_fst_1637_);
v___x_1650_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_1637_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1652_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 1);
lean_inc(v_fst_1638_);
v___x_1652_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1638_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1652_) == 0)
{
lean_object* v_a_1653_; lean_object* v___x_1654_; 
v_a_1653_ = lean_ctor_get(v___x_1652_, 0);
lean_inc(v_a_1653_);
lean_dec_ref_known(v___x_1652_, 1);
lean_inc(v_fst_1641_);
v___x_1654_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_fst_1641_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1654_) == 0)
{
lean_object* v_a_1655_; lean_object* v___x_1656_; 
v_a_1655_ = lean_ctor_get(v___x_1654_, 0);
lean_inc(v_a_1655_);
lean_dec_ref_known(v___x_1654_, 1);
v___x_1656_ = l_Lean_Meta_Sym_mkOrS(v_a_1653_, v_a_1655_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1656_) == 0)
{
lean_object* v_a_1657_; uint8_t v___x_1658_; lean_object* v___x_1659_; 
v_a_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1656_, 1);
v___x_1658_ = 0;
lean_inc(v_fst_1637_);
v___x_1659_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_pullExists_spec__0___redArg(v_snd_1639_, v___x_1658_, v_fst_1637_, v_a_1657_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1661_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_a_1660_);
lean_dec_ref_known(v___x_1659_, 1);
lean_inc(v_fst_1637_);
lean_inc(v_a_1651_);
v___x_1661_ = l_Lean_Meta_Sym_mkExistsS(v_a_1651_, v_fst_1637_, v_a_1660_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
if (lean_obj_tag(v___x_1661_) == 0)
{
lean_object* v_a_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1677_; 
v_a_1662_ = lean_ctor_get(v___x_1661_, 0);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1661_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1664_ = v___x_1661_;
v_isShared_1665_ = v_isSharedCheck_1677_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_a_1662_);
lean_dec(v___x_1661_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1677_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1669_; 
v___x_1666_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__25));
v___x_1667_ = lean_box(0);
if (v_isShared_1645_ == 0)
{
lean_ctor_set_tag(v___x_1644_, 1);
lean_ctor_set(v___x_1644_, 1, v___x_1667_);
lean_ctor_set(v___x_1644_, 0, v_a_1651_);
v___x_1669_ = v___x_1644_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1651_);
lean_ctor_set(v_reuseFailAlloc_1676_, 1, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1674_; 
v___x_1670_ = l_Lean_mkConst(v___x_1666_, v___x_1669_);
v___x_1671_ = l_Lean_mkApp3(v___x_1670_, v_fst_1637_, v_fst_1638_, v_fst_1641_);
v___x_1672_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1672_, 0, v_a_1662_);
lean_ctor_set(v___x_1672_, 1, v___x_1671_);
lean_ctor_set_uint8(v___x_1672_, sizeof(void*)*2, v___x_1649_);
lean_ctor_set_uint8(v___x_1672_, sizeof(void*)*2 + 1, v___x_1649_);
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 0, v___x_1672_);
v___x_1674_ = v___x_1664_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
}
else
{
lean_object* v_a_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1685_; 
lean_dec(v_a_1651_);
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1678_ = lean_ctor_get(v___x_1661_, 0);
v_isSharedCheck_1685_ = !lean_is_exclusive(v___x_1661_);
if (v_isSharedCheck_1685_ == 0)
{
v___x_1680_ = v___x_1661_;
v_isShared_1681_ = v_isSharedCheck_1685_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_a_1678_);
lean_dec(v___x_1661_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1685_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1683_; 
if (v_isShared_1681_ == 0)
{
v___x_1683_ = v___x_1680_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v_a_1678_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
}
}
else
{
lean_object* v_a_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1693_; 
lean_dec(v_a_1651_);
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1686_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1693_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1693_ == 0)
{
v___x_1688_ = v___x_1659_;
v_isShared_1689_ = v_isSharedCheck_1693_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_a_1686_);
lean_dec(v___x_1659_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1693_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1691_; 
if (v_isShared_1689_ == 0)
{
v___x_1691_ = v___x_1688_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_a_1686_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
return v___x_1691_;
}
}
}
}
else
{
lean_object* v_a_1694_; lean_object* v___x_1696_; uint8_t v_isShared_1697_; uint8_t v_isSharedCheck_1701_; 
lean_dec(v_a_1651_);
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_snd_1639_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1694_ = lean_ctor_get(v___x_1656_, 0);
v_isSharedCheck_1701_ = !lean_is_exclusive(v___x_1656_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1696_ = v___x_1656_;
v_isShared_1697_ = v_isSharedCheck_1701_;
goto v_resetjp_1695_;
}
else
{
lean_inc(v_a_1694_);
lean_dec(v___x_1656_);
v___x_1696_ = lean_box(0);
v_isShared_1697_ = v_isSharedCheck_1701_;
goto v_resetjp_1695_;
}
v_resetjp_1695_:
{
lean_object* v___x_1699_; 
if (v_isShared_1697_ == 0)
{
v___x_1699_ = v___x_1696_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v_a_1694_);
v___x_1699_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
return v___x_1699_;
}
}
}
}
else
{
lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1709_; 
lean_dec(v_a_1653_);
lean_dec(v_a_1651_);
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_snd_1639_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1702_ = lean_ctor_get(v___x_1654_, 0);
v_isSharedCheck_1709_ = !lean_is_exclusive(v___x_1654_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1704_ = v___x_1654_;
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_dec(v___x_1654_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___x_1707_; 
if (v_isShared_1705_ == 0)
{
v___x_1707_ = v___x_1704_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_a_1702_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
else
{
lean_object* v_a_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1717_; 
lean_dec(v_a_1651_);
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_snd_1639_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1710_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1717_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1712_ = v___x_1652_;
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_a_1710_);
lean_dec(v___x_1652_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1715_; 
if (v_isShared_1713_ == 0)
{
v___x_1715_ = v___x_1712_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_a_1710_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
return v___x_1715_;
}
}
}
}
else
{
lean_object* v_a_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1725_; 
lean_del_object(v___x_1644_);
lean_dec(v_fst_1641_);
lean_dec(v_snd_1639_);
lean_dec(v_fst_1638_);
lean_dec(v_fst_1637_);
v_a_1718_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1720_ = v___x_1650_;
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_a_1718_);
lean_dec(v___x_1650_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1723_; 
if (v_isShared_1721_ == 0)
{
v___x_1723_ = v___x_1720_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_a_1718_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
}
}
}
}
}
v___jp_1350_:
{
lean_object* v___x_1360_; 
lean_inc_ref(v_r_u03b1_1351_);
v___x_1360_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_r_u03b1_1351_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1360_) == 0)
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1435_; 
v_a_1361_ = lean_ctor_get(v___x_1360_, 0);
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1363_ = v___x_1360_;
v_isShared_1364_ = v_isSharedCheck_1435_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v___x_1360_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1435_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
if (lean_obj_tag(v_a_1361_) == 1)
{
lean_object* v_val_1365_; lean_object* v___x_1366_; 
lean_del_object(v___x_1363_);
v_val_1365_ = lean_ctor_get(v_a_1361_, 0);
lean_inc(v_val_1365_);
lean_dec_ref_known(v_a_1361_, 1);
lean_inc_ref(v_r_u03b1_1351_);
v___x_1366_ = l_Lean_Meta_Sym_getLevel___redArg(v_r_u03b1_1351_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v___x_1368_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1367_);
lean_dec_ref_known(v___x_1366_, 1);
lean_inc_ref(v_rb_1352_);
v___x_1368_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullExists_beta0(v_rb_1352_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1370_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
lean_inc_ref(v_arg_1349_);
v___x_1370_ = l_Lean_Meta_Sym_mkOrS(v_arg_1349_, v_a_1369_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
lean_dec_ref_known(v___x_1370_, 1);
v___x_1372_ = 0;
lean_inc_ref(v_r_u03b1_1351_);
v___x_1373_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_Simp_minscope_spec__1(v_rBinderName_1353_, v___x_1372_, v_r_u03b1_1351_, v_a_1371_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1373_) == 0)
{
lean_object* v_a_1374_; lean_object* v___x_1375_; 
v_a_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc(v_a_1374_);
lean_dec_ref_known(v___x_1373_, 1);
lean_inc_ref(v_r_u03b1_1351_);
lean_inc(v_a_1367_);
v___x_1375_ = l_Lean_Meta_Sym_mkExistsS(v_a_1367_, v_r_u03b1_1351_, v_a_1374_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1375_) == 0)
{
lean_object* v_a_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1390_; 
v_a_1376_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1390_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1378_ = v___x_1375_;
v_isShared_1379_ = v_isSharedCheck_1390_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_a_1376_);
lean_dec(v___x_1375_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1390_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; uint8_t v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1388_; 
v___x_1380_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__27));
v___x_1381_ = lean_box(0);
v___x_1382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_a_1367_);
lean_ctor_set(v___x_1382_, 1, v___x_1381_);
v___x_1383_ = l_Lean_mkConst(v___x_1380_, v___x_1382_);
v___x_1384_ = l_Lean_mkApp4(v___x_1383_, v_r_u03b1_1351_, v_val_1365_, v_arg_1349_, v_rb_1352_);
v___x_1385_ = 0;
v___x_1386_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1386_, 0, v_a_1376_);
lean_ctor_set(v___x_1386_, 1, v___x_1384_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2, v___x_1385_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2 + 1, v___x_1385_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 0, v___x_1386_);
v___x_1388_ = v___x_1378_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v___x_1386_);
v___x_1388_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
return v___x_1388_;
}
}
}
else
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1398_; 
lean_dec(v_a_1367_);
lean_dec(v_val_1365_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1391_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1393_ = v___x_1375_;
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v___x_1375_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_a_1391_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
}
}
else
{
lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1406_; 
lean_dec(v_a_1367_);
lean_dec(v_val_1365_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1399_ = lean_ctor_get(v___x_1373_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1373_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1401_ = v___x_1373_;
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_dec(v___x_1373_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1404_; 
if (v_isShared_1402_ == 0)
{
v___x_1404_ = v___x_1401_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_a_1399_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
}
else
{
lean_object* v_a_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1414_; 
lean_dec(v_a_1367_);
lean_dec(v_val_1365_);
lean_dec(v_rBinderName_1353_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1407_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1409_ = v___x_1370_;
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_a_1407_);
lean_dec(v___x_1370_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1412_; 
if (v_isShared_1410_ == 0)
{
v___x_1412_ = v___x_1409_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_a_1407_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
}
else
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1422_; 
lean_dec(v_a_1367_);
lean_dec(v_val_1365_);
lean_dec(v_rBinderName_1353_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1415_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1417_ = v___x_1368_;
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1368_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1420_; 
if (v_isShared_1418_ == 0)
{
v___x_1420_ = v___x_1417_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_a_1415_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
else
{
lean_object* v_a_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1430_; 
lean_dec(v_val_1365_);
lean_dec(v_rBinderName_1353_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1423_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1425_ = v___x_1366_;
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_a_1423_);
lean_dec(v___x_1366_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v___x_1428_; 
if (v_isShared_1426_ == 0)
{
v___x_1428_ = v___x_1425_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v_a_1423_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
lean_dec(v_a_1361_);
lean_dec(v_rBinderName_1353_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v___x_1431_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 0, v___x_1431_);
v___x_1433_ = v___x_1363_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
}
}
else
{
lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1443_; 
lean_dec(v_rBinderName_1353_);
lean_dec_ref(v_rb_1352_);
lean_dec_ref(v_r_u03b1_1351_);
lean_dec_ref(v_arg_1349_);
v_a_1436_ = lean_ctor_get(v___x_1360_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1438_ = v___x_1360_;
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1360_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1441_; 
if (v_isShared_1439_ == 0)
{
v___x_1441_ = v___x_1438_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_a_1436_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1734_; 
v_a_1727_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1729_ = v___x_1342_;
v_isShared_1730_ = v_isSharedCheck_1734_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_a_1727_);
lean_dec(v___x_1342_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1734_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v___x_1732_; 
if (v_isShared_1730_ == 0)
{
v___x_1732_ = v___x_1729_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_a_1727_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
return v___x_1732_;
}
}
}
v___jp_1339_:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1340_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v___x_1341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1340_);
return v___x_1341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullExists___boxed(lean_object* v_e_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_){
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l_Lean_Meta_Sym_Simp_pullExists(v_e_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
lean_dec(v_a_1744_);
lean_dec_ref(v_a_1743_);
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
lean_dec(v_a_1740_);
lean_dec_ref(v_a_1739_);
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
lean_dec(v_a_1736_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(lean_object* v_e_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_){
_start:
{
if (lean_obj_tag(v_e_1747_) == 7)
{
lean_object* v_binderName_1753_; lean_object* v_binderType_1754_; lean_object* v_body_1755_; uint8_t v_binderInfo_1756_; lean_object* v___x_1757_; 
v_binderName_1753_ = lean_ctor_get(v_e_1747_, 0);
lean_inc(v_binderName_1753_);
v_binderType_1754_ = lean_ctor_get(v_e_1747_, 1);
lean_inc_ref_n(v_binderType_1754_, 2);
v_body_1755_ = lean_ctor_get(v_e_1747_, 2);
lean_inc_ref(v_body_1755_);
v_binderInfo_1756_ = lean_ctor_get_uint8(v_e_1747_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1747_, 3);
v___x_1757_ = l_Lean_Meta_isProp(v_binderType_1754_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_);
if (lean_obj_tag(v___x_1757_) == 0)
{
lean_object* v_a_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1775_; 
v_a_1758_ = lean_ctor_get(v___x_1757_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1760_ = v___x_1757_;
v_isShared_1761_ = v_isSharedCheck_1775_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_a_1758_);
lean_dec(v___x_1757_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1775_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
uint8_t v___x_1771_; 
v___x_1771_ = l_Lean_Expr_hasLooseBVars(v_body_1755_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; 
v___x_1772_ = lean_unbox(v_a_1758_);
lean_dec(v_a_1758_);
if (v___x_1772_ == 0)
{
goto v___jp_1762_;
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_del_object(v___x_1760_);
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
lean_dec(v_binderName_1753_);
v___x_1773_ = lean_box(0);
v___x_1774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
return v___x_1774_;
}
}
else
{
lean_dec(v_a_1758_);
goto v___jp_1762_;
}
v___jp_1762_:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1769_; 
v___x_1763_ = lean_box(v_binderInfo_1756_);
v___x_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1764_, 0, v_body_1755_);
lean_ctor_set(v___x_1764_, 1, v___x_1763_);
v___x_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1765_, 0, v_binderType_1754_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
v___x_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1766_, 0, v_binderName_1753_);
lean_ctor_set(v___x_1766_, 1, v___x_1765_);
v___x_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 0, v___x_1767_);
v___x_1769_ = v___x_1760_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___x_1767_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
}
}
else
{
lean_object* v_a_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1783_; 
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
lean_dec(v_binderName_1753_);
v_a_1776_ = lean_ctor_get(v___x_1757_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1778_ = v___x_1757_;
v_isShared_1779_ = v_isSharedCheck_1783_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_a_1776_);
lean_dec(v___x_1757_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1783_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1781_; 
if (v_isShared_1779_ == 0)
{
v___x_1781_ = v___x_1778_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_a_1776_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
}
else
{
lean_object* v___x_1784_; lean_object* v___x_1785_; 
lean_dec_ref(v_e_1747_);
v___x_1784_ = lean_box(0);
v___x_1785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1784_);
return v___x_1785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg___boxed(lean_object* v_e_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v_res_1792_; 
v_res_1792_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_e_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_);
lean_dec(v_a_1790_);
lean_dec_ref(v_a_1789_);
lean_dec(v_a_1788_);
lean_dec_ref(v_a_1787_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(lean_object* v_e_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
lean_object* v___x_1801_; 
v___x_1801_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_e_1793_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___boxed(lean_object* v_e_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f(v_e_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_a_1804_);
lean_dec_ref(v_a_1803_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(lean_object* v_x_1811_, uint8_t v_bi_1812_, lean_object* v_t_1813_, lean_object* v_b_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v___y_1823_; lean_object* v___x_1826_; uint8_t v_debug_1827_; 
v___x_1826_ = lean_st_ref_get(v___y_1816_);
v_debug_1827_ = lean_ctor_get_uint8(v___x_1826_, sizeof(void*)*13);
lean_dec(v___x_1826_);
if (v_debug_1827_ == 0)
{
v___y_1823_ = v___y_1816_;
goto v___jp_1822_;
}
else
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1813_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
if (lean_obj_tag(v___x_1828_) == 0)
{
lean_object* v___x_1829_; 
lean_dec_ref_known(v___x_1828_, 1);
v___x_1829_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
if (lean_obj_tag(v___x_1829_) == 0)
{
lean_dec_ref_known(v___x_1829_, 1);
v___y_1823_ = v___y_1816_;
goto v___jp_1822_;
}
else
{
lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1837_; 
lean_dec_ref(v_b_1814_);
lean_dec_ref(v_t_1813_);
lean_dec(v_x_1811_);
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1832_ = v___x_1829_;
v_isShared_1833_ = v_isSharedCheck_1837_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_dec(v___x_1829_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1837_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v___x_1835_; 
if (v_isShared_1833_ == 0)
{
v___x_1835_ = v___x_1832_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_a_1830_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
return v___x_1835_;
}
}
}
}
else
{
lean_object* v_a_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1845_; 
lean_dec_ref(v_b_1814_);
lean_dec_ref(v_t_1813_);
lean_dec(v_x_1811_);
v_a_1838_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1845_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1845_ == 0)
{
v___x_1840_ = v___x_1828_;
v_isShared_1841_ = v_isSharedCheck_1845_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_a_1838_);
lean_dec(v___x_1828_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1845_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v___x_1843_; 
if (v_isShared_1841_ == 0)
{
v___x_1843_ = v___x_1840_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v_a_1838_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
return v___x_1843_;
}
}
}
}
v___jp_1822_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1824_ = l_Lean_Expr_forallE___override(v_x_1811_, v_t_1813_, v_b_1814_, v_bi_1812_);
v___x_1825_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1824_, v___y_1823_);
return v___x_1825_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0___boxed(lean_object* v_x_1846_, lean_object* v_bi_1847_, lean_object* v_t_1848_, lean_object* v_b_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
uint8_t v_bi_boxed_1857_; lean_object* v_res_1858_; 
v_bi_boxed_1857_ = lean_unbox(v_bi_1847_);
v_res_1858_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_x_1846_, v_bi_boxed_1857_, v_t_1848_, v_b_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1851_);
lean_dec_ref(v___y_1850_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(lean_object* v_arg_1859_, uint8_t v___x_1860_, lean_object* v_qn_1861_, lean_object* v_q_u03b1_1862_, lean_object* v_qb_1863_, uint8_t v_qinfo_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
lean_object* v___x_1872_; 
lean_inc_ref(v_q_u03b1_1862_);
v___x_1872_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_q_u03b1_1862_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
if (lean_obj_tag(v___x_1872_) == 0)
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1926_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1926_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1875_ = v___x_1872_;
v_isShared_1876_ = v_isSharedCheck_1926_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v___x_1872_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1926_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
if (lean_obj_tag(v_a_1873_) == 1)
{
lean_object* v_val_1877_; lean_object* v___x_1878_; 
lean_del_object(v___x_1875_);
v_val_1877_ = lean_ctor_get(v_a_1873_, 0);
lean_inc(v_val_1877_);
lean_dec_ref_known(v_a_1873_, 1);
lean_inc_ref(v_q_u03b1_1862_);
v___x_1878_ = l_Lean_Meta_Sym_getLevel___redArg(v_q_u03b1_1862_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
if (lean_obj_tag(v___x_1878_) == 0)
{
lean_object* v_a_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v_a_1879_ = lean_ctor_get(v___x_1878_, 0);
lean_inc(v_a_1879_);
lean_dec_ref_known(v___x_1878_, 1);
lean_inc_ref(v_qb_1863_);
lean_inc_ref(v_q_u03b1_1862_);
lean_inc(v_qn_1861_);
v___x_1880_ = l_Lean_mkLambda(v_qn_1861_, v_qinfo_1864_, v_q_u03b1_1862_, v_qb_1863_);
lean_inc_ref(v_arg_1859_);
v___x_1881_ = l_Lean_Meta_Sym_mkAndS(v_qb_1863_, v_arg_1859_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
if (lean_obj_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; lean_object* v___x_1883_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1882_);
lean_dec_ref_known(v___x_1881_, 1);
lean_inc_ref(v_q_u03b1_1862_);
v___x_1883_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_qn_1861_, v_qinfo_1864_, v_q_u03b1_1862_, v_a_1882_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
if (lean_obj_tag(v___x_1883_) == 0)
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1897_; 
v_a_1884_ = lean_ctor_get(v___x_1883_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1886_ = v___x_1883_;
v_isShared_1887_ = v_isSharedCheck_1897_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1883_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1897_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1895_; 
v___x_1888_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__7));
v___x_1889_ = lean_box(0);
v___x_1890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1890_, 0, v_a_1879_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
v___x_1891_ = l_Lean_mkConst(v___x_1888_, v___x_1890_);
v___x_1892_ = l_Lean_mkApp4(v___x_1891_, v_q_u03b1_1862_, v_val_1877_, v___x_1880_, v_arg_1859_);
v___x_1893_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1893_, 0, v_a_1884_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*2, v___x_1860_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*2 + 1, v___x_1860_);
if (v_isShared_1887_ == 0)
{
lean_ctor_set(v___x_1886_, 0, v___x_1893_);
v___x_1895_ = v___x_1886_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v___x_1893_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
else
{
lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1905_; 
lean_dec_ref(v___x_1880_);
lean_dec(v_a_1879_);
lean_dec(v_val_1877_);
lean_dec_ref(v_q_u03b1_1862_);
lean_dec_ref(v_arg_1859_);
v_a_1898_ = lean_ctor_get(v___x_1883_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1900_ = v___x_1883_;
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_dec(v___x_1883_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1903_; 
if (v_isShared_1901_ == 0)
{
v___x_1903_ = v___x_1900_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_a_1898_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
}
else
{
lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1913_; 
lean_dec_ref(v___x_1880_);
lean_dec(v_a_1879_);
lean_dec(v_val_1877_);
lean_dec_ref(v_q_u03b1_1862_);
lean_dec(v_qn_1861_);
lean_dec_ref(v_arg_1859_);
v_a_1906_ = lean_ctor_get(v___x_1881_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v___x_1881_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1908_ = v___x_1881_;
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_dec(v___x_1881_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1911_; 
if (v_isShared_1909_ == 0)
{
v___x_1911_ = v___x_1908_;
goto v_reusejp_1910_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_a_1906_);
v___x_1911_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1910_;
}
v_reusejp_1910_:
{
return v___x_1911_;
}
}
}
}
else
{
lean_object* v_a_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1921_; 
lean_dec(v_val_1877_);
lean_dec_ref(v_qb_1863_);
lean_dec_ref(v_q_u03b1_1862_);
lean_dec(v_qn_1861_);
lean_dec_ref(v_arg_1859_);
v_a_1914_ = lean_ctor_get(v___x_1878_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___x_1878_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1916_ = v___x_1878_;
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_a_1914_);
lean_dec(v___x_1878_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1919_; 
if (v_isShared_1917_ == 0)
{
v___x_1919_ = v___x_1916_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_a_1914_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
}
else
{
lean_object* v___x_1922_; lean_object* v___x_1924_; 
lean_dec(v_a_1873_);
lean_dec_ref(v_qb_1863_);
lean_dec_ref(v_q_u03b1_1862_);
lean_dec(v_qn_1861_);
lean_dec_ref(v_arg_1859_);
v___x_1922_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1922_, 0, v___x_1860_);
lean_ctor_set_uint8(v___x_1922_, 1, v___x_1860_);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 0, v___x_1922_);
v___x_1924_ = v___x_1875_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
else
{
lean_object* v_a_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1934_; 
lean_dec_ref(v_qb_1863_);
lean_dec_ref(v_q_u03b1_1862_);
lean_dec(v_qn_1861_);
lean_dec_ref(v_arg_1859_);
v_a_1927_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1934_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1934_ == 0)
{
v___x_1929_ = v___x_1872_;
v_isShared_1930_ = v_isSharedCheck_1934_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_a_1927_);
lean_dec(v___x_1872_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1934_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1932_; 
if (v_isShared_1930_ == 0)
{
v___x_1932_ = v___x_1929_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_a_1927_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0___boxed(lean_object* v_arg_1935_, lean_object* v___x_1936_, lean_object* v_qn_1937_, lean_object* v_q_u03b1_1938_, lean_object* v_qb_1939_, lean_object* v_qinfo_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
uint8_t v___x_31434__boxed_1948_; uint8_t v_qinfo_boxed_1949_; lean_object* v_res_1950_; 
v___x_31434__boxed_1948_ = lean_unbox(v___x_1936_);
v_qinfo_boxed_1949_ = lean_unbox(v_qinfo_1940_);
v_res_1950_ = l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1935_, v___x_31434__boxed_1948_, v_qn_1937_, v_q_u03b1_1938_, v_qb_1939_, v_qinfo_boxed_1949_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg(lean_object* v_e_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1951_, v_a_1955_);
if (lean_obj_tag(v___x_1962_) == 0)
{
lean_object* v_a_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; 
v_a_1963_ = lean_ctor_get(v___x_1962_, 0);
lean_inc(v_a_1963_);
lean_dec_ref_known(v___x_1962_, 1);
v___x_1964_ = l_Lean_Expr_cleanupAnnotations(v_a_1963_);
lean_dec(v_a_1963_);
v___x_1965_ = l_Lean_Expr_isApp(v___x_1964_);
if (v___x_1965_ == 0)
{
lean_dec_ref(v___x_1964_);
goto v___jp_1959_;
}
else
{
lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1966_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1964_);
v___x_1967_ = l_Lean_Expr_isApp(v___x_1966_);
if (v___x_1967_ == 0)
{
lean_dec_ref(v___x_1966_);
lean_dec_ref(v___x_1964_);
goto v___jp_1959_;
}
else
{
lean_object* v_arg_1968_; lean_object* v_arg_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; uint8_t v___x_1972_; lean_object* v_rn_1974_; lean_object* v_r_u03b1_1975_; lean_object* v_rb_1976_; uint8_t v_rinfo_1977_; lean_object* v___y_1978_; lean_object* v___y_1979_; lean_object* v___y_1980_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___y_1983_; 
v_arg_1968_ = lean_ctor_get(v___x_1964_, 1);
lean_inc_ref(v_arg_1968_);
lean_dec_ref(v___x_1964_);
v_arg_1969_ = lean_ctor_get(v___x_1966_, 1);
lean_inc_ref(v_arg_1969_);
v___x_1970_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1966_);
lean_dec_ref(v___x_1966_);
v___x_1971_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__15));
v___x_1972_ = l_Lean_Expr_isConstOf(v___x_1970_, v___x_1971_);
if (v___x_1972_ == 0)
{
lean_object* v___x_2047_; uint8_t v___x_2048_; 
v___x_2047_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__17));
v___x_2048_ = l_Lean_Expr_isConstOf(v___x_1970_, v___x_2047_);
lean_dec_ref(v___x_1970_);
if (v___x_2048_ == 0)
{
lean_dec_ref(v_arg_1969_);
lean_dec_ref(v_arg_1968_);
goto v___jp_1959_;
}
else
{
lean_object* v___x_2049_; 
lean_inc_ref(v_arg_1969_);
v___x_2049_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1969_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2049_) == 0)
{
lean_object* v_a_2050_; lean_object* v___x_2051_; 
v_a_2050_ = lean_ctor_get(v___x_2049_, 0);
lean_inc(v_a_2050_);
lean_dec_ref_known(v___x_2049_, 1);
lean_inc_ref(v_arg_1968_);
v___x_2051_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1968_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2051_) == 0)
{
if (lean_obj_tag(v_a_2050_) == 0)
{
lean_object* v_a_2052_; lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2068_; 
lean_dec_ref(v_arg_1968_);
v_a_2052_ = lean_ctor_get(v___x_2051_, 0);
v_isSharedCheck_2068_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2068_ == 0)
{
v___x_2054_ = v___x_2051_;
v_isShared_2055_ = v_isSharedCheck_2068_;
goto v_resetjp_2053_;
}
else
{
lean_inc(v_a_2052_);
lean_dec(v___x_2051_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2068_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
if (lean_obj_tag(v_a_2052_) == 0)
{
lean_object* v___x_2056_; lean_object* v___x_2058_; 
lean_dec_ref(v_arg_1969_);
v___x_2056_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2056_, 0, v___x_1972_);
lean_ctor_set_uint8(v___x_2056_, 1, v___x_1972_);
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 0, v___x_2056_);
v___x_2058_ = v___x_2054_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
}
}
else
{
lean_object* v_val_2060_; lean_object* v_snd_2061_; lean_object* v_snd_2062_; lean_object* v_fst_2063_; lean_object* v_fst_2064_; lean_object* v_fst_2065_; lean_object* v_snd_2066_; uint8_t v___x_2067_; 
lean_del_object(v___x_2054_);
v_val_2060_ = lean_ctor_get(v_a_2052_, 0);
lean_inc(v_val_2060_);
lean_dec_ref_known(v_a_2052_, 1);
v_snd_2061_ = lean_ctor_get(v_val_2060_, 1);
lean_inc(v_snd_2061_);
v_snd_2062_ = lean_ctor_get(v_snd_2061_, 1);
lean_inc(v_snd_2062_);
v_fst_2063_ = lean_ctor_get(v_val_2060_, 0);
lean_inc(v_fst_2063_);
lean_dec(v_val_2060_);
v_fst_2064_ = lean_ctor_get(v_snd_2061_, 0);
lean_inc(v_fst_2064_);
lean_dec(v_snd_2061_);
v_fst_2065_ = lean_ctor_get(v_snd_2062_, 0);
lean_inc(v_fst_2065_);
v_snd_2066_ = lean_ctor_get(v_snd_2062_, 1);
lean_inc(v_snd_2066_);
lean_dec(v_snd_2062_);
v___x_2067_ = lean_unbox(v_snd_2066_);
lean_dec(v_snd_2066_);
v_rn_1974_ = v_fst_2063_;
v_r_u03b1_1975_ = v_fst_2064_;
v_rb_1976_ = v_fst_2065_;
v_rinfo_1977_ = v___x_2067_;
v___y_1978_ = v_a_1952_;
v___y_1979_ = v_a_1953_;
v___y_1980_ = v_a_1954_;
v___y_1981_ = v_a_1955_;
v___y_1982_ = v_a_1956_;
v___y_1983_ = v_a_1957_;
goto v___jp_1973_;
}
}
}
else
{
lean_object* v_val_2069_; lean_object* v_snd_2070_; lean_object* v_snd_2071_; lean_object* v_a_2072_; 
v_val_2069_ = lean_ctor_get(v_a_2050_, 0);
lean_inc(v_val_2069_);
lean_dec_ref_known(v_a_2050_, 1);
v_snd_2070_ = lean_ctor_get(v_val_2069_, 1);
lean_inc(v_snd_2070_);
v_snd_2071_ = lean_ctor_get(v_snd_2070_, 1);
lean_inc(v_snd_2071_);
v_a_2072_ = lean_ctor_get(v___x_2051_, 0);
lean_inc(v_a_2072_);
lean_dec_ref_known(v___x_2051_, 1);
if (lean_obj_tag(v_a_2072_) == 0)
{
lean_object* v_fst_2073_; lean_object* v_fst_2074_; lean_object* v_fst_2075_; lean_object* v_snd_2076_; uint8_t v___x_2077_; lean_object* v___x_2078_; 
lean_dec_ref(v_arg_1969_);
v_fst_2073_ = lean_ctor_get(v_val_2069_, 0);
lean_inc(v_fst_2073_);
lean_dec(v_val_2069_);
v_fst_2074_ = lean_ctor_get(v_snd_2070_, 0);
lean_inc(v_fst_2074_);
lean_dec(v_snd_2070_);
v_fst_2075_ = lean_ctor_get(v_snd_2071_, 0);
lean_inc(v_fst_2075_);
v_snd_2076_ = lean_ctor_get(v_snd_2071_, 1);
lean_inc(v_snd_2076_);
lean_dec(v_snd_2071_);
v___x_2077_ = lean_unbox(v_snd_2076_);
lean_dec(v_snd_2076_);
v___x_2078_ = l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1968_, v___x_1972_, v_fst_2073_, v_fst_2074_, v_fst_2075_, v___x_2077_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
return v___x_2078_;
}
else
{
lean_object* v_val_2079_; lean_object* v_snd_2080_; lean_object* v_snd_2081_; lean_object* v_fst_2082_; lean_object* v_fst_2083_; lean_object* v_fst_2084_; lean_object* v_snd_2085_; lean_object* v_fst_2086_; lean_object* v_fst_2087_; lean_object* v_fst_2088_; lean_object* v_snd_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2148_; 
v_val_2079_ = lean_ctor_get(v_a_2072_, 0);
lean_inc(v_val_2079_);
lean_dec_ref_known(v_a_2072_, 1);
v_snd_2080_ = lean_ctor_get(v_val_2079_, 1);
lean_inc(v_snd_2080_);
v_snd_2081_ = lean_ctor_get(v_snd_2080_, 1);
lean_inc(v_snd_2081_);
v_fst_2082_ = lean_ctor_get(v_val_2069_, 0);
lean_inc(v_fst_2082_);
lean_dec(v_val_2069_);
v_fst_2083_ = lean_ctor_get(v_snd_2070_, 0);
lean_inc(v_fst_2083_);
lean_dec(v_snd_2070_);
v_fst_2084_ = lean_ctor_get(v_snd_2071_, 0);
lean_inc(v_fst_2084_);
v_snd_2085_ = lean_ctor_get(v_snd_2071_, 1);
lean_inc(v_snd_2085_);
lean_dec(v_snd_2071_);
v_fst_2086_ = lean_ctor_get(v_val_2079_, 0);
lean_inc(v_fst_2086_);
lean_dec(v_val_2079_);
v_fst_2087_ = lean_ctor_get(v_snd_2080_, 0);
lean_inc(v_fst_2087_);
lean_dec(v_snd_2080_);
v_fst_2088_ = lean_ctor_get(v_snd_2081_, 0);
v_snd_2089_ = lean_ctor_get(v_snd_2081_, 1);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_snd_2081_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2091_ = v_snd_2081_;
v_isShared_2092_ = v_isSharedCheck_2148_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_snd_2089_);
lean_inc(v_fst_2088_);
lean_dec(v_snd_2081_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2148_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
uint8_t v___x_2093_; 
v___x_2093_ = lean_expr_eqv(v_fst_2083_, v_fst_2087_);
if (v___x_2093_ == 0)
{
uint8_t v___x_2094_; lean_object* v___x_2095_; 
lean_del_object(v___x_2091_);
v___x_2094_ = lean_unbox(v_snd_2085_);
lean_dec(v_snd_2085_);
v___x_2095_ = l_Lean_Meta_Sym_Simp_pullForall___redArg___lam__0(v_arg_1968_, v___x_1972_, v_fst_2082_, v_fst_2083_, v_fst_2084_, v___x_2094_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; 
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
if (lean_obj_tag(v_a_2096_) == 0)
{
uint8_t v___x_2097_; 
lean_dec_ref_known(v___x_2095_, 1);
v___x_2097_ = lean_unbox(v_snd_2089_);
lean_dec(v_snd_2089_);
v_rn_1974_ = v_fst_2086_;
v_r_u03b1_1975_ = v_fst_2087_;
v_rb_1976_ = v_fst_2088_;
v_rinfo_1977_ = v___x_2097_;
v___y_1978_ = v_a_1952_;
v___y_1979_ = v_a_1953_;
v___y_1980_ = v_a_1954_;
v___y_1981_ = v_a_1955_;
v___y_1982_ = v_a_1956_;
v___y_1983_ = v_a_1957_;
goto v___jp_1973_;
}
else
{
lean_dec(v_snd_2089_);
lean_dec(v_fst_2088_);
lean_dec(v_fst_2087_);
lean_dec(v_fst_2086_);
lean_dec_ref(v_arg_1969_);
return v___x_2095_;
}
}
else
{
lean_dec(v_snd_2089_);
lean_dec(v_fst_2088_);
lean_dec(v_fst_2087_);
lean_dec(v_fst_2086_);
lean_dec_ref(v_arg_1969_);
return v___x_2095_;
}
}
else
{
lean_object* v___x_2098_; 
lean_dec_ref(v_arg_1969_);
lean_dec_ref(v_arg_1968_);
lean_inc(v_fst_2083_);
v___x_2098_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_2083_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2098_) == 0)
{
lean_object* v_a_2099_; uint8_t v___x_2100_; lean_object* v___x_2101_; uint8_t v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
v_a_2099_ = lean_ctor_get(v___x_2098_, 0);
lean_inc(v_a_2099_);
lean_dec_ref_known(v___x_2098_, 1);
v___x_2100_ = lean_unbox(v_snd_2085_);
lean_inc(v_fst_2084_);
lean_inc(v_fst_2083_);
lean_inc(v_fst_2082_);
v___x_2101_ = l_Lean_mkLambda(v_fst_2082_, v___x_2100_, v_fst_2083_, v_fst_2084_);
v___x_2102_ = lean_unbox(v_snd_2089_);
lean_dec(v_snd_2089_);
lean_inc(v_fst_2088_);
v___x_2103_ = l_Lean_mkLambda(v_fst_2086_, v___x_2102_, v_fst_2087_, v_fst_2088_);
v___x_2104_ = l_Lean_Meta_Sym_mkAndS(v_fst_2084_, v_fst_2088_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2104_) == 0)
{
lean_object* v_a_2105_; uint8_t v___x_2106_; lean_object* v___x_2107_; 
v_a_2105_ = lean_ctor_get(v___x_2104_, 0);
lean_inc(v_a_2105_);
lean_dec_ref_known(v___x_2104_, 1);
v___x_2106_ = lean_unbox(v_snd_2085_);
lean_dec(v_snd_2085_);
lean_inc(v_fst_2083_);
v___x_2107_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_2082_, v___x_2106_, v_fst_2083_, v_a_2105_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2107_) == 0)
{
lean_object* v_a_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2123_; 
v_a_2108_ = lean_ctor_get(v___x_2107_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2107_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2110_ = v___x_2107_;
v_isShared_2111_ = v_isSharedCheck_2123_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_a_2108_);
lean_dec(v___x_2107_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2123_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2115_; 
v___x_2112_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__3));
v___x_2113_ = lean_box(0);
if (v_isShared_2092_ == 0)
{
lean_ctor_set_tag(v___x_2091_, 1);
lean_ctor_set(v___x_2091_, 1, v___x_2113_);
lean_ctor_set(v___x_2091_, 0, v_a_2099_);
v___x_2115_ = v___x_2091_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2099_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v___x_2113_);
v___x_2115_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2120_; 
v___x_2116_ = l_Lean_mkConst(v___x_2112_, v___x_2115_);
v___x_2117_ = l_Lean_mkApp3(v___x_2116_, v_fst_2083_, v___x_2101_, v___x_2103_);
v___x_2118_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2118_, 0, v_a_2108_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
lean_ctor_set_uint8(v___x_2118_, sizeof(void*)*2, v___x_1972_);
lean_ctor_set_uint8(v___x_2118_, sizeof(void*)*2 + 1, v___x_1972_);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 0, v___x_2118_);
v___x_2120_ = v___x_2110_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
else
{
lean_object* v_a_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2131_; 
lean_dec_ref(v___x_2103_);
lean_dec_ref(v___x_2101_);
lean_dec(v_a_2099_);
lean_del_object(v___x_2091_);
lean_dec(v_fst_2083_);
v_a_2124_ = lean_ctor_get(v___x_2107_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2107_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2126_ = v___x_2107_;
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_a_2124_);
lean_dec(v___x_2107_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___x_2129_; 
if (v_isShared_2127_ == 0)
{
v___x_2129_ = v___x_2126_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_a_2124_);
v___x_2129_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
return v___x_2129_;
}
}
}
}
else
{
lean_object* v_a_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2139_; 
lean_dec_ref(v___x_2103_);
lean_dec_ref(v___x_2101_);
lean_dec(v_a_2099_);
lean_del_object(v___x_2091_);
lean_dec(v_snd_2085_);
lean_dec(v_fst_2083_);
lean_dec(v_fst_2082_);
v_a_2132_ = lean_ctor_get(v___x_2104_, 0);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2104_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2134_ = v___x_2104_;
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_a_2132_);
lean_dec(v___x_2104_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2137_; 
if (v_isShared_2135_ == 0)
{
v___x_2137_ = v___x_2134_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_a_2132_);
v___x_2137_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
return v___x_2137_;
}
}
}
}
else
{
lean_object* v_a_2140_; lean_object* v___x_2142_; uint8_t v_isShared_2143_; uint8_t v_isSharedCheck_2147_; 
lean_del_object(v___x_2091_);
lean_dec(v_snd_2089_);
lean_dec(v_fst_2088_);
lean_dec(v_fst_2087_);
lean_dec(v_fst_2086_);
lean_dec(v_snd_2085_);
lean_dec(v_fst_2084_);
lean_dec(v_fst_2083_);
lean_dec(v_fst_2082_);
v_a_2140_ = lean_ctor_get(v___x_2098_, 0);
v_isSharedCheck_2147_ = !lean_is_exclusive(v___x_2098_);
if (v_isSharedCheck_2147_ == 0)
{
v___x_2142_ = v___x_2098_;
v_isShared_2143_ = v_isSharedCheck_2147_;
goto v_resetjp_2141_;
}
else
{
lean_inc(v_a_2140_);
lean_dec(v___x_2098_);
v___x_2142_ = lean_box(0);
v_isShared_2143_ = v_isSharedCheck_2147_;
goto v_resetjp_2141_;
}
v_resetjp_2141_:
{
lean_object* v___x_2145_; 
if (v_isShared_2143_ == 0)
{
v___x_2145_ = v___x_2142_;
goto v_reusejp_2144_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_a_2140_);
v___x_2145_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2144_;
}
v_reusejp_2144_:
{
return v___x_2145_;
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
lean_object* v_a_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2156_; 
lean_dec(v_a_2050_);
lean_dec_ref(v_arg_1969_);
lean_dec_ref(v_arg_1968_);
v_a_2149_ = lean_ctor_get(v___x_2051_, 0);
v_isSharedCheck_2156_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2156_ == 0)
{
v___x_2151_ = v___x_2051_;
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_a_2149_);
lean_dec(v___x_2051_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2154_; 
if (v_isShared_2152_ == 0)
{
v___x_2154_ = v___x_2151_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v_a_2149_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
return v___x_2154_;
}
}
}
}
else
{
lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2164_; 
lean_dec_ref(v_arg_1969_);
lean_dec_ref(v_arg_1968_);
v_a_2157_ = lean_ctor_get(v___x_2049_, 0);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2159_ = v___x_2049_;
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_dec(v___x_2049_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
if (v_isShared_2160_ == 0)
{
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_a_2157_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
}
}
}
else
{
lean_object* v___x_2165_; 
lean_dec_ref(v___x_1970_);
lean_inc_ref(v_arg_1969_);
v___x_2165_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1969_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2165_) == 0)
{
lean_object* v_a_2166_; 
v_a_2166_ = lean_ctor_get(v___x_2165_, 0);
lean_inc(v_a_2166_);
lean_dec_ref_known(v___x_2165_, 1);
if (lean_obj_tag(v_a_2166_) == 1)
{
lean_object* v_val_2167_; lean_object* v_snd_2168_; lean_object* v_snd_2169_; lean_object* v_fst_2170_; lean_object* v_fst_2171_; lean_object* v_fst_2172_; lean_object* v_snd_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2226_; 
lean_dec_ref(v_arg_1969_);
v_val_2167_ = lean_ctor_get(v_a_2166_, 0);
lean_inc(v_val_2167_);
lean_dec_ref_known(v_a_2166_, 1);
v_snd_2168_ = lean_ctor_get(v_val_2167_, 1);
lean_inc(v_snd_2168_);
v_snd_2169_ = lean_ctor_get(v_snd_2168_, 1);
lean_inc(v_snd_2169_);
v_fst_2170_ = lean_ctor_get(v_val_2167_, 0);
lean_inc(v_fst_2170_);
lean_dec(v_val_2167_);
v_fst_2171_ = lean_ctor_get(v_snd_2168_, 0);
lean_inc(v_fst_2171_);
lean_dec(v_snd_2168_);
v_fst_2172_ = lean_ctor_get(v_snd_2169_, 0);
v_snd_2173_ = lean_ctor_get(v_snd_2169_, 1);
v_isSharedCheck_2226_ = !lean_is_exclusive(v_snd_2169_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2175_ = v_snd_2169_;
v_isShared_2176_ = v_isSharedCheck_2226_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_snd_2173_);
lean_inc(v_fst_2172_);
lean_dec(v_snd_2169_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2226_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v___x_2177_; 
lean_inc(v_fst_2171_);
v___x_2177_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_2171_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2177_) == 0)
{
lean_object* v_a_2178_; uint8_t v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v_a_2178_ = lean_ctor_get(v___x_2177_, 0);
lean_inc(v_a_2178_);
lean_dec_ref_known(v___x_2177_, 1);
v___x_2179_ = lean_unbox(v_snd_2173_);
lean_inc(v_fst_2172_);
lean_inc(v_fst_2171_);
lean_inc(v_fst_2170_);
v___x_2180_ = l_Lean_mkLambda(v_fst_2170_, v___x_2179_, v_fst_2171_, v_fst_2172_);
lean_inc_ref(v_arg_1968_);
v___x_2181_ = l_Lean_Meta_Sym_mkOrS(v_fst_2172_, v_arg_1968_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2181_) == 0)
{
lean_object* v_a_2182_; uint8_t v___x_2183_; lean_object* v___x_2184_; 
v_a_2182_ = lean_ctor_get(v___x_2181_, 0);
lean_inc(v_a_2182_);
lean_dec_ref_known(v___x_2181_, 1);
v___x_2183_ = lean_unbox(v_snd_2173_);
lean_dec(v_snd_2173_);
lean_inc(v_fst_2171_);
v___x_2184_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_2170_, v___x_2183_, v_fst_2171_, v_a_2182_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2184_) == 0)
{
lean_object* v_a_2185_; lean_object* v___x_2187_; uint8_t v_isShared_2188_; uint8_t v_isSharedCheck_2201_; 
v_a_2185_ = lean_ctor_get(v___x_2184_, 0);
v_isSharedCheck_2201_ = !lean_is_exclusive(v___x_2184_);
if (v_isSharedCheck_2201_ == 0)
{
v___x_2187_ = v___x_2184_;
v_isShared_2188_ = v_isSharedCheck_2201_;
goto v_resetjp_2186_;
}
else
{
lean_inc(v_a_2185_);
lean_dec(v___x_2184_);
v___x_2187_ = lean_box(0);
v_isShared_2188_ = v_isSharedCheck_2201_;
goto v_resetjp_2186_;
}
v_resetjp_2186_:
{
lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2192_; 
v___x_2189_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__19));
v___x_2190_ = lean_box(0);
if (v_isShared_2176_ == 0)
{
lean_ctor_set_tag(v___x_2175_, 1);
lean_ctor_set(v___x_2175_, 1, v___x_2190_);
lean_ctor_set(v___x_2175_, 0, v_a_2178_);
v___x_2192_ = v___x_2175_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2200_; 
v_reuseFailAlloc_2200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2200_, 0, v_a_2178_);
lean_ctor_set(v_reuseFailAlloc_2200_, 1, v___x_2190_);
v___x_2192_ = v_reuseFailAlloc_2200_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; uint8_t v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2198_; 
v___x_2193_ = l_Lean_mkConst(v___x_2189_, v___x_2192_);
v___x_2194_ = l_Lean_mkApp3(v___x_2193_, v_fst_2171_, v___x_2180_, v_arg_1968_);
v___x_2195_ = 0;
v___x_2196_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2196_, 0, v_a_2185_);
lean_ctor_set(v___x_2196_, 1, v___x_2194_);
lean_ctor_set_uint8(v___x_2196_, sizeof(void*)*2, v___x_2195_);
lean_ctor_set_uint8(v___x_2196_, sizeof(void*)*2 + 1, v___x_2195_);
if (v_isShared_2188_ == 0)
{
lean_ctor_set(v___x_2187_, 0, v___x_2196_);
v___x_2198_ = v___x_2187_;
goto v_reusejp_2197_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v___x_2196_);
v___x_2198_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2197_;
}
v_reusejp_2197_:
{
return v___x_2198_;
}
}
}
}
else
{
lean_object* v_a_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2209_; 
lean_dec_ref(v___x_2180_);
lean_dec(v_a_2178_);
lean_del_object(v___x_2175_);
lean_dec(v_fst_2171_);
lean_dec_ref(v_arg_1968_);
v_a_2202_ = lean_ctor_get(v___x_2184_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v___x_2184_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2204_ = v___x_2184_;
v_isShared_2205_ = v_isSharedCheck_2209_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_a_2202_);
lean_dec(v___x_2184_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2209_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2207_; 
if (v_isShared_2205_ == 0)
{
v___x_2207_ = v___x_2204_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v_a_2202_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
}
else
{
lean_object* v_a_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2217_; 
lean_dec_ref(v___x_2180_);
lean_dec(v_a_2178_);
lean_del_object(v___x_2175_);
lean_dec(v_snd_2173_);
lean_dec(v_fst_2171_);
lean_dec(v_fst_2170_);
lean_dec_ref(v_arg_1968_);
v_a_2210_ = lean_ctor_get(v___x_2181_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2181_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2212_ = v___x_2181_;
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_a_2210_);
lean_dec(v___x_2181_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_a_2210_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
else
{
lean_object* v_a_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2225_; 
lean_del_object(v___x_2175_);
lean_dec(v_snd_2173_);
lean_dec(v_fst_2172_);
lean_dec(v_fst_2171_);
lean_dec(v_fst_2170_);
lean_dec_ref(v_arg_1968_);
v_a_2218_ = lean_ctor_get(v___x_2177_, 0);
v_isSharedCheck_2225_ = !lean_is_exclusive(v___x_2177_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2220_ = v___x_2177_;
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_a_2218_);
lean_dec(v___x_2177_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v___x_2223_; 
if (v_isShared_2221_ == 0)
{
v___x_2223_ = v___x_2220_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_a_2218_);
v___x_2223_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
return v___x_2223_;
}
}
}
}
}
else
{
lean_object* v___x_2227_; 
lean_dec(v_a_2166_);
v___x_2227_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_pullForall_matchForall_x3f___redArg(v_arg_1968_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2227_) == 0)
{
lean_object* v_a_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2296_; 
v_a_2228_ = lean_ctor_get(v___x_2227_, 0);
v_isSharedCheck_2296_ = !lean_is_exclusive(v___x_2227_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2230_ = v___x_2227_;
v_isShared_2231_ = v_isSharedCheck_2296_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_a_2228_);
lean_dec(v___x_2227_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2296_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
if (lean_obj_tag(v_a_2228_) == 1)
{
lean_object* v_val_2232_; lean_object* v_snd_2233_; lean_object* v_snd_2234_; lean_object* v_fst_2235_; lean_object* v_fst_2236_; lean_object* v_fst_2237_; lean_object* v_snd_2238_; lean_object* v___x_2240_; uint8_t v_isShared_2241_; uint8_t v_isSharedCheck_2291_; 
lean_del_object(v___x_2230_);
v_val_2232_ = lean_ctor_get(v_a_2228_, 0);
lean_inc(v_val_2232_);
lean_dec_ref_known(v_a_2228_, 1);
v_snd_2233_ = lean_ctor_get(v_val_2232_, 1);
lean_inc(v_snd_2233_);
v_snd_2234_ = lean_ctor_get(v_snd_2233_, 1);
lean_inc(v_snd_2234_);
v_fst_2235_ = lean_ctor_get(v_val_2232_, 0);
lean_inc(v_fst_2235_);
lean_dec(v_val_2232_);
v_fst_2236_ = lean_ctor_get(v_snd_2233_, 0);
lean_inc(v_fst_2236_);
lean_dec(v_snd_2233_);
v_fst_2237_ = lean_ctor_get(v_snd_2234_, 0);
v_snd_2238_ = lean_ctor_get(v_snd_2234_, 1);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_snd_2234_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2240_ = v_snd_2234_;
v_isShared_2241_ = v_isSharedCheck_2291_;
goto v_resetjp_2239_;
}
else
{
lean_inc(v_snd_2238_);
lean_inc(v_fst_2237_);
lean_dec(v_snd_2234_);
v___x_2240_ = lean_box(0);
v_isShared_2241_ = v_isSharedCheck_2291_;
goto v_resetjp_2239_;
}
v_resetjp_2239_:
{
lean_object* v___x_2242_; 
lean_inc(v_fst_2236_);
v___x_2242_ = l_Lean_Meta_Sym_getLevel___redArg(v_fst_2236_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2242_) == 0)
{
lean_object* v_a_2243_; uint8_t v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v_a_2243_ = lean_ctor_get(v___x_2242_, 0);
lean_inc(v_a_2243_);
lean_dec_ref_known(v___x_2242_, 1);
v___x_2244_ = lean_unbox(v_snd_2238_);
lean_inc(v_fst_2237_);
lean_inc(v_fst_2236_);
lean_inc(v_fst_2235_);
v___x_2245_ = l_Lean_mkLambda(v_fst_2235_, v___x_2244_, v_fst_2236_, v_fst_2237_);
lean_inc_ref(v_arg_1969_);
v___x_2246_ = l_Lean_Meta_Sym_mkOrS(v_arg_1969_, v_fst_2237_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2246_) == 0)
{
lean_object* v_a_2247_; uint8_t v___x_2248_; lean_object* v___x_2249_; 
v_a_2247_ = lean_ctor_get(v___x_2246_, 0);
lean_inc(v_a_2247_);
lean_dec_ref_known(v___x_2246_, 1);
v___x_2248_ = lean_unbox(v_snd_2238_);
lean_dec(v_snd_2238_);
lean_inc(v_fst_2236_);
v___x_2249_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_minscope_spec__0___redArg(v_fst_2235_, v___x_2248_, v_fst_2236_, v_a_2247_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_2249_) == 0)
{
lean_object* v_a_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2266_; 
v_a_2250_ = lean_ctor_get(v___x_2249_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2252_ = v___x_2249_;
v_isShared_2253_ = v_isSharedCheck_2266_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_a_2250_);
lean_dec(v___x_2249_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2266_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2257_; 
v___x_2254_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__21));
v___x_2255_ = lean_box(0);
if (v_isShared_2241_ == 0)
{
lean_ctor_set_tag(v___x_2240_, 1);
lean_ctor_set(v___x_2240_, 1, v___x_2255_);
lean_ctor_set(v___x_2240_, 0, v_a_2243_);
v___x_2257_ = v___x_2240_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_a_2243_);
lean_ctor_set(v_reuseFailAlloc_2265_, 1, v___x_2255_);
v___x_2257_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; uint8_t v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2263_; 
v___x_2258_ = l_Lean_mkConst(v___x_2254_, v___x_2257_);
v___x_2259_ = l_Lean_mkApp3(v___x_2258_, v_fst_2236_, v_arg_1969_, v___x_2245_);
v___x_2260_ = 0;
v___x_2261_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2261_, 0, v_a_2250_);
lean_ctor_set(v___x_2261_, 1, v___x_2259_);
lean_ctor_set_uint8(v___x_2261_, sizeof(void*)*2, v___x_2260_);
lean_ctor_set_uint8(v___x_2261_, sizeof(void*)*2 + 1, v___x_2260_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 0, v___x_2261_);
v___x_2263_ = v___x_2252_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2261_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
}
}
}
}
else
{
lean_object* v_a_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2274_; 
lean_dec_ref(v___x_2245_);
lean_dec(v_a_2243_);
lean_del_object(v___x_2240_);
lean_dec(v_fst_2236_);
lean_dec_ref(v_arg_1969_);
v_a_2267_ = lean_ctor_get(v___x_2249_, 0);
v_isSharedCheck_2274_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2274_ == 0)
{
v___x_2269_ = v___x_2249_;
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_a_2267_);
lean_dec(v___x_2249_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
lean_object* v___x_2272_; 
if (v_isShared_2270_ == 0)
{
v___x_2272_ = v___x_2269_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v_a_2267_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
else
{
lean_object* v_a_2275_; lean_object* v___x_2277_; uint8_t v_isShared_2278_; uint8_t v_isSharedCheck_2282_; 
lean_dec_ref(v___x_2245_);
lean_dec(v_a_2243_);
lean_del_object(v___x_2240_);
lean_dec(v_snd_2238_);
lean_dec(v_fst_2236_);
lean_dec(v_fst_2235_);
lean_dec_ref(v_arg_1969_);
v_a_2275_ = lean_ctor_get(v___x_2246_, 0);
v_isSharedCheck_2282_ = !lean_is_exclusive(v___x_2246_);
if (v_isSharedCheck_2282_ == 0)
{
v___x_2277_ = v___x_2246_;
v_isShared_2278_ = v_isSharedCheck_2282_;
goto v_resetjp_2276_;
}
else
{
lean_inc(v_a_2275_);
lean_dec(v___x_2246_);
v___x_2277_ = lean_box(0);
v_isShared_2278_ = v_isSharedCheck_2282_;
goto v_resetjp_2276_;
}
v_resetjp_2276_:
{
lean_object* v___x_2280_; 
if (v_isShared_2278_ == 0)
{
v___x_2280_ = v___x_2277_;
goto v_reusejp_2279_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v_a_2275_);
v___x_2280_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2279_;
}
v_reusejp_2279_:
{
return v___x_2280_;
}
}
}
}
else
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2290_; 
lean_del_object(v___x_2240_);
lean_dec(v_snd_2238_);
lean_dec(v_fst_2237_);
lean_dec(v_fst_2236_);
lean_dec(v_fst_2235_);
lean_dec_ref(v_arg_1969_);
v_a_2283_ = lean_ctor_get(v___x_2242_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2242_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2285_ = v___x_2242_;
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2242_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2288_; 
if (v_isShared_2286_ == 0)
{
v___x_2288_ = v___x_2285_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_a_2283_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
}
}
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2294_; 
lean_dec(v_a_2228_);
lean_dec_ref(v_arg_1969_);
v___x_2292_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 0, v___x_2292_);
v___x_2294_ = v___x_2230_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v___x_2292_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
return v___x_2294_;
}
}
}
}
else
{
lean_object* v_a_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2304_; 
lean_dec_ref(v_arg_1969_);
v_a_2297_ = lean_ctor_get(v___x_2227_, 0);
v_isSharedCheck_2304_ = !lean_is_exclusive(v___x_2227_);
if (v_isSharedCheck_2304_ == 0)
{
v___x_2299_ = v___x_2227_;
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_a_2297_);
lean_dec(v___x_2227_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v___x_2302_; 
if (v_isShared_2300_ == 0)
{
v___x_2302_ = v___x_2299_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_a_2297_);
v___x_2302_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
return v___x_2302_;
}
}
}
}
}
else
{
lean_object* v_a_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2312_; 
lean_dec_ref(v_arg_1969_);
lean_dec_ref(v_arg_1968_);
v_a_2305_ = lean_ctor_get(v___x_2165_, 0);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2165_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2307_ = v___x_2165_;
v_isShared_2308_ = v_isSharedCheck_2312_;
goto v_resetjp_2306_;
}
else
{
lean_inc(v_a_2305_);
lean_dec(v___x_2165_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2312_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
lean_object* v___x_2310_; 
if (v_isShared_2308_ == 0)
{
v___x_2310_ = v___x_2307_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v_a_2305_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
}
}
v___jp_1973_:
{
lean_object* v___x_1984_; 
lean_inc_ref(v_r_u03b1_1975_);
v___x_1984_ = l___private_Lean_Meta_Sym_Simp_Prenex_0__Lean_Meta_Sym_Simp_synthNonempty_x3f(v_r_u03b1_1975_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
if (lean_obj_tag(v___x_1984_) == 0)
{
lean_object* v_a_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2038_; 
v_a_1985_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_1987_ = v___x_1984_;
v_isShared_1988_ = v_isSharedCheck_2038_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_a_1985_);
lean_dec(v___x_1984_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2038_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
if (lean_obj_tag(v_a_1985_) == 1)
{
lean_object* v_val_1989_; lean_object* v___x_1990_; 
lean_del_object(v___x_1987_);
v_val_1989_ = lean_ctor_get(v_a_1985_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v_a_1985_, 1);
lean_inc_ref(v_r_u03b1_1975_);
v___x_1990_ = l_Lean_Meta_Sym_getLevel___redArg(v_r_u03b1_1975_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
if (lean_obj_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
lean_inc(v_a_1991_);
lean_dec_ref_known(v___x_1990_, 1);
lean_inc_ref(v_rb_1976_);
lean_inc_ref(v_r_u03b1_1975_);
lean_inc(v_rn_1974_);
v___x_1992_ = l_Lean_mkLambda(v_rn_1974_, v_rinfo_1977_, v_r_u03b1_1975_, v_rb_1976_);
lean_inc_ref(v_arg_1969_);
v___x_1993_ = l_Lean_Meta_Sym_mkAndS(v_arg_1969_, v_rb_1976_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
if (lean_obj_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v___x_1995_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_1994_);
lean_dec_ref_known(v___x_1993_, 1);
lean_inc_ref(v_r_u03b1_1975_);
v___x_1995_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_pullForall_spec__0(v_rn_1974_, v_rinfo_1977_, v_r_u03b1_1975_, v_a_1994_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
if (lean_obj_tag(v___x_1995_) == 0)
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2009_; 
v_a_1996_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_1998_ = v___x_1995_;
v_isShared_1999_ = v_isSharedCheck_2009_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1995_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2009_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2000_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__5));
v___x_2001_ = lean_box(0);
v___x_2002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2002_, 0, v_a_1991_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___x_2003_ = l_Lean_mkConst(v___x_2000_, v___x_2002_);
v___x_2004_ = l_Lean_mkApp4(v___x_2003_, v_r_u03b1_1975_, v_val_1989_, v_arg_1969_, v___x_1992_);
v___x_2005_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2005_, 0, v_a_1996_);
lean_ctor_set(v___x_2005_, 1, v___x_2004_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*2, v___x_1972_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*2 + 1, v___x_1972_);
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 0, v___x_2005_);
v___x_2007_ = v___x_1998_;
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
lean_dec_ref(v___x_1992_);
lean_dec(v_a_1991_);
lean_dec(v_val_1989_);
lean_dec_ref(v_r_u03b1_1975_);
lean_dec_ref(v_arg_1969_);
v_a_2010_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2012_ = v___x_1995_;
v_isShared_2013_ = v_isSharedCheck_2017_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_1995_);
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
lean_dec_ref(v___x_1992_);
lean_dec(v_a_1991_);
lean_dec(v_val_1989_);
lean_dec_ref(v_r_u03b1_1975_);
lean_dec(v_rn_1974_);
lean_dec_ref(v_arg_1969_);
v_a_2018_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2020_ = v___x_1993_;
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v___x_1993_);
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
lean_dec(v_val_1989_);
lean_dec_ref(v_rb_1976_);
lean_dec_ref(v_r_u03b1_1975_);
lean_dec(v_rn_1974_);
lean_dec_ref(v_arg_1969_);
v_a_2026_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2028_ = v___x_1990_;
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_a_2026_);
lean_dec(v___x_1990_);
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
else
{
lean_object* v___x_2034_; lean_object* v___x_2036_; 
lean_dec(v_a_1985_);
lean_dec_ref(v_rb_1976_);
lean_dec_ref(v_r_u03b1_1975_);
lean_dec(v_rn_1974_);
lean_dec_ref(v_arg_1969_);
v___x_2034_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2034_, 0, v___x_1972_);
lean_ctor_set_uint8(v___x_2034_, 1, v___x_1972_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v___x_2034_);
v___x_2036_ = v___x_1987_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v___x_2034_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
}
else
{
lean_object* v_a_2039_; lean_object* v___x_2041_; uint8_t v_isShared_2042_; uint8_t v_isSharedCheck_2046_; 
lean_dec_ref(v_rb_1976_);
lean_dec_ref(v_r_u03b1_1975_);
lean_dec(v_rn_1974_);
lean_dec_ref(v_arg_1969_);
v_a_2039_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_2046_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2041_ = v___x_1984_;
v_isShared_2042_ = v_isSharedCheck_2046_;
goto v_resetjp_2040_;
}
else
{
lean_inc(v_a_2039_);
lean_dec(v___x_1984_);
v___x_2041_ = lean_box(0);
v_isShared_2042_ = v_isSharedCheck_2046_;
goto v_resetjp_2040_;
}
v_resetjp_2040_:
{
lean_object* v___x_2044_; 
if (v_isShared_2042_ == 0)
{
v___x_2044_ = v___x_2041_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v_a_2039_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
return v___x_2044_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2313_; lean_object* v___x_2315_; uint8_t v_isShared_2316_; uint8_t v_isSharedCheck_2320_; 
v_a_2313_ = lean_ctor_get(v___x_1962_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v___x_1962_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2315_ = v___x_1962_;
v_isShared_2316_ = v_isSharedCheck_2320_;
goto v_resetjp_2314_;
}
else
{
lean_inc(v_a_2313_);
lean_dec(v___x_1962_);
v___x_2315_ = lean_box(0);
v_isShared_2316_ = v_isSharedCheck_2320_;
goto v_resetjp_2314_;
}
v_resetjp_2314_:
{
lean_object* v___x_2318_; 
if (v_isShared_2316_ == 0)
{
v___x_2318_ = v___x_2315_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v_a_2313_);
v___x_2318_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
return v___x_2318_;
}
}
}
v___jp_1959_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
v___x_1960_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_minscope___closed__8));
v___x_1961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
return v___x_1961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___redArg___boxed(lean_object* v_e_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_){
_start:
{
lean_object* v_res_2329_; 
v_res_2329_ = l_Lean_Meta_Sym_Simp_pullForall___redArg(v_e_2321_, v_a_2322_, v_a_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_);
lean_dec(v_a_2327_);
lean_dec_ref(v_a_2326_);
lean_dec(v_a_2325_);
lean_dec_ref(v_a_2324_);
lean_dec(v_a_2323_);
lean_dec_ref(v_a_2322_);
return v_res_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall(lean_object* v_e_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_){
_start:
{
lean_object* v___x_2341_; 
v___x_2341_ = l_Lean_Meta_Sym_Simp_pullForall___redArg(v_e_2330_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_, v_a_2338_, v_a_2339_);
return v___x_2341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_pullForall___boxed(lean_object* v_e_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_){
_start:
{
lean_object* v_res_2353_; 
v_res_2353_ = l_Lean_Meta_Sym_Simp_pullForall(v_e_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
lean_dec(v_a_2351_);
lean_dec_ref(v_a_2350_);
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
lean_dec(v_a_2347_);
lean_dec_ref(v_a_2346_);
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
return v_res_2353_;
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
