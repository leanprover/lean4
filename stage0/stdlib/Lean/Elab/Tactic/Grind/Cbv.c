// Lean compiler output
// Module: Lean.Elab.Tactic.Grind.Cbv
// Imports: import Lean.Elab.Tactic.Grind.Basic import Lean.Meta.Tactic.Cbv.Main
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_ensureSym___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_liftGrindM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_Grind_grindTacElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "symCbv"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(36, 127, 132, 126, 172, 148, 105, 118)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__7_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__8_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__11_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(243, 88, 6, 248, 93, 59, 25, 68)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Cbv"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__12_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(13, 243, 229, 135, 51, 1, 103, 236)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(120, 210, 159, 84, 81, 29, 199, 54)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__15 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__15_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 46, 90, 65, 171, 6, 40, 84)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__16 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__16_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(79, 189, 82, 19, 33, 186, 209, 122)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__17 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__17_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(158, 249, 251, 166, 171, 222, 99, 92)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__18 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__18_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(44, 45, 178, 140, 188, 63, 67, 107)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__19 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "evalSymCbv"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__20 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__20_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__19_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(169, 127, 109, 100, 162, 59, 237, 233)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__21 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__21_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0(lean_object* v_mvarId_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
return l_Lean_Meta_Tactic_Cbv_cbvGoalCore(v_mvarId_1_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0___boxed(lean_object* v_mvarId_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0(v_mvarId_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1(lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
lean_object* v___y_35_; uint8_t v___y_36_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_ensureSym___redArg(v___y_26_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
v___y_35_ = _res.v0;
v___y_36_ = _res.v1;
}
if (v___y_36_ == 0)
{
lean_object* v___y_37_; uint8_t v___y_38_; 
lean_dec(v___y_35_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(v___y_27_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
lean_object* v_toGoalState_39_; lean_object* v_mvarId_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_59_; 
v_toGoalState_39_ = lean_ctor_get(v___y_37_, 0);
v_mvarId_40_ = lean_ctor_get(v___y_37_, 1);
v_isSharedCheck_59_ = !lean_is_exclusive(v___y_37_);
if (v_isSharedCheck_59_ == 0)
{
v___x_42_ = v___y_37_;
v_isShared_43_ = v_isSharedCheck_59_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_mvarId_40_);
lean_inc(v_toGoalState_39_);
lean_dec(v___y_37_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_59_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___f_44_; lean_object* v___y_45_; uint8_t v___y_46_; 
v___f_44_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__0___boxed), 11, 1);
lean_closure_set(v___f_44_, 0, v_mvarId_40_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_liftGrindM___redArg(v___f_44_, v___y_26_, v___y_27_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
if (v___y_46_ == 0)
{
if (!lean_is_scalar(v___y_45_))
{
lean_object* v_val_50_; lean_object* v___x_52_; 
v_val_50_ = lean_ctor_get(v___y_45_, 0);
lean_inc(v_val_50_);
lean_dec_ref_known(v___y_45_, 1);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v_val_50_);
v___x_52_ = v___x_42_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v_toGoalState_39_);
lean_ctor_set(v_reuseFailAlloc_57_, 1, v_val_50_);
v___x_52_ = v_reuseFailAlloc_57_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_box(0);
v___x_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set(v___x_54_, 1, v___x_53_);
return l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(v___x_54_, v___y_27_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
}
}
else
{
lean_object* v___x_47_; 
lean_del_object(v___x_42_);
lean_dec_ref(v_toGoalState_39_);
v___x_47_ = lean_box(0);
return l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(v___x_47_, v___y_27_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
}
}
else
{
uint8_t v_tag_58_; 
lean_del_object(v___x_42_);
lean_dec_ref(v_toGoalState_39_);
v_tag_58_ = 1;
struct lean_results_1 _res = {v___y_45_, v_tag_58_};
return _res;
}
}
}
else
{
uint8_t v_tag_60_; 
v_tag_60_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_60_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_35_, v___y_36_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1___boxed(lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___lam__1(v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg(lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v___f_81_; 
v___f_81_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___closed__0));
return l_Lean_Elab_Tactic_Grind_withMainContext___redArg(v___f_81_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg___boxed(lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg(v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec(v_a_87_);
lean_dec_ref(v_a_86_);
lean_dec(v_a_85_);
lean_dec_ref(v_a_84_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv(lean_object* v_x_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
return l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___redArg(v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___boxed(lean_object* v_x_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv(v_x_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_x_106_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1(){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_169_ = l_Lean_Elab_Tactic_Grind_grindTacElabAttribute;
v___x_170_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__5));
v___x_171_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___closed__21));
v___x_172_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_169_, v___x_170_, v___x_171_, v___x_172_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___boxed(lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1();
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
return v_res_176_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Cbv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv___regBuiltin___private_Lean_Elab_Tactic_Grind_Cbv_0__Lean_Elab_Tactic_Grind_evalSymCbv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Grind_Cbv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Grind_Cbv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_Cbv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Grind_Cbv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Grind_Cbv(builtin);
}
#ifdef __cplusplus
}
#endif
