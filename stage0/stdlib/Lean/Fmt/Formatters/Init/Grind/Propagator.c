// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Grind.Propagator
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Init.Simproc meta import Init.Grind.Propagator import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Fmt_fmtSimprocLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtGrindPropagator___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "command_Grind_propagator___(_):=_"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__5_value),LEAN_SCALAR_PTR_LITERAL(235, 223, 252, 70, 89, 119, 69, 113)}};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__7_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPropagator___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__8_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagator___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__9_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__8_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtGrindPropagator___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagator___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGrindPropagator"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(33, 208, 199, 74, 226, 10, 141, 205)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "command_Builtin_grind_propagator____:=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 208, 41, 172, 144, 30, 112, 198)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "fmtBuiltinGrindPropagator"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 140, 254, 152, 87, 168, 125, 134)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "grindPropagatorBuiltinAttr"};
static const lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 229, 199, 232, 226, 194, 54, 34)}};
static const lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "fmtGrindPropagatorBuiltinAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindPropagator___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 12, 71, 211, 139, 11, 43, 77)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagator(lean_object* v_x_20_, lean_object* v_a_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_docComment_x3f_24_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_54_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__6));
lean_inc(v_x_20_);
v___x_55_ = l_Lean_Syntax_isOfKind(v_x_20_, v___x_54_);
if (v___x_55_ == 0)
{
lean_object* v___x_56_; lean_object* v___x_57_; 
lean_dec(v_x_20_);
v___x_56_ = l_Lean_Fmt_Error_partialFormatter;
v___x_57_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
lean_ctor_set(v___x_57_, 1, v_a_22_);
return v___x_57_;
}
else
{
lean_object* v___x_58_; lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_58_ = lean_unsigned_to_nat(0u);
v___x_59_ = l_Lean_Syntax_getArg(v_x_20_, v___x_58_);
v___x_60_ = l_Lean_Syntax_isNone(v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; uint8_t v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_59_);
v___x_62_ = l_Lean_Syntax_matchesNull(v___x_59_, v___x_61_);
if (v___x_62_ == 0)
{
lean_object* v___x_63_; lean_object* v___x_64_; 
lean_dec(v___x_59_);
lean_dec(v_x_20_);
v___x_63_ = l_Lean_Fmt_Error_partialFormatter;
v___x_64_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v_a_22_);
return v___x_64_;
}
else
{
lean_object* v_docComment_x3f_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v_docComment_x3f_65_ = l_Lean_Syntax_getArg(v___x_59_, v___x_58_);
lean_dec(v___x_59_);
v___x_66_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__9));
lean_inc(v_docComment_x3f_65_);
v___x_67_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_65_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; lean_object* v___x_69_; 
lean_dec(v_docComment_x3f_65_);
lean_dec(v_x_20_);
v___x_68_ = l_Lean_Fmt_Error_partialFormatter;
v___x_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v_a_22_);
return v___x_69_;
}
else
{
lean_object* v___x_70_; 
v___x_70_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_70_, 0, v_docComment_x3f_65_);
v_docComment_x3f_24_ = v___x_70_;
v___y_25_ = v_a_21_;
v___y_26_ = v_a_22_;
goto v___jp_23_;
}
}
}
else
{
lean_object* v___x_71_; 
lean_dec(v___x_59_);
v___x_71_ = lean_box(0);
v_docComment_x3f_24_ = v___x_71_;
v___y_25_ = v_a_21_;
v___y_26_ = v_a_22_;
goto v___jp_23_;
}
}
v___jp_23_:
{
lean_object* v___x_27_; lean_object* v_declId_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_27_ = lean_unsigned_to_nat(3u);
v_declId_28_ = l_Lean_Syntax_getArg(v_x_20_, v___x_27_);
v___x_29_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__1));
lean_inc(v_declId_28_);
v___x_30_ = l_Lean_Syntax_isOfKind(v_declId_28_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; lean_object* v___x_32_; 
lean_dec(v_declId_28_);
lean_dec(v_docComment_x3f_24_);
lean_dec(v_x_20_);
v___x_31_ = l_Lean_Fmt_Error_partialFormatter;
v___x_32_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v___y_26_);
return v___x_32_;
}
else
{
lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; 
v___x_33_ = lean_unsigned_to_nat(5u);
v___x_34_ = l_Lean_Syntax_getArg(v_x_20_, v___x_33_);
lean_inc(v___x_34_);
v___x_35_ = l_Lean_Syntax_isOfKind(v___x_34_, v___x_29_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; lean_object* v___x_37_; 
lean_dec(v___x_34_);
lean_dec(v_declId_28_);
lean_dec(v_docComment_x3f_24_);
lean_dec(v_x_20_);
v___x_36_ = l_Lean_Fmt_Error_partialFormatter;
v___x_37_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_37_, 0, v___x_36_);
lean_ctor_set(v___x_37_, 1, v___y_26_);
return v___x_37_;
}
else
{
lean_object* v___x_38_; lean_object* v_grindPropagatorTk_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v_lparenTk_43_; lean_object* v___x_44_; lean_object* v_rparenTk_45_; lean_object* v___x_46_; lean_object* v_colonEqTk_47_; lean_object* v___x_48_; lean_object* v_body_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_38_ = lean_unsigned_to_nat(1u);
v_grindPropagatorTk_39_ = l_Lean_Syntax_getArg(v_x_20_, v___x_38_);
v___x_40_ = lean_unsigned_to_nat(2u);
v___x_41_ = l_Lean_Syntax_getArg(v_x_20_, v___x_40_);
v___x_42_ = lean_unsigned_to_nat(4u);
v_lparenTk_43_ = l_Lean_Syntax_getArg(v_x_20_, v___x_42_);
v___x_44_ = lean_unsigned_to_nat(6u);
v_rparenTk_45_ = l_Lean_Syntax_getArg(v_x_20_, v___x_44_);
v___x_46_ = lean_unsigned_to_nat(7u);
v_colonEqTk_47_ = l_Lean_Syntax_getArg(v_x_20_, v___x_46_);
v___x_48_ = lean_unsigned_to_nat(8u);
v_body_49_ = l_Lean_Syntax_getArg(v_x_20_, v___x_48_);
lean_dec(v_x_20_);
v___x_50_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__2));
v___x_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_51_, 0, v___x_41_);
v___x_52_ = lean_box(0);
v___x_53_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_24_, v___x_50_, v_grindPropagatorTk_39_, v___x_51_, v___x_52_, v___x_52_, v___x_52_, v_declId_28_, v_lparenTk_43_, v___x_34_, v_rparenTk_45_, v_colonEqTk_47_, v_body_49_, v___y_25_, v___y_26_);
return v___x_53_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagator___boxed(lean_object* v_x_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_Lean_Fmt_fmtGrindPropagator(v_x_72_, v_a_73_, v_a_74_);
lean_dec_ref(v_a_73_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1(){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_83_ = l_Lean_Fmt_fmtAttribute;
v___x_84_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__6));
v___x_85_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___closed__2));
v___x_86_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindPropagator___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_83_, v___x_84_, v___x_85_, v___x_86_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___boxed(lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1();
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator(lean_object* v_x_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v___x_99_; uint8_t v___x_100_; lean_object* v_docComment_x3f_102_; lean_object* v___y_103_; lean_object* v___y_104_; 
v___x_99_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1));
lean_inc(v_x_96_);
v___x_100_ = l_Lean_Syntax_isOfKind(v_x_96_, v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec(v_x_96_);
v___x_155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v_a_98_);
return v___x_156_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = l_Lean_Syntax_getArg(v_x_96_, v___x_157_);
v___x_159_ = l_Lean_Syntax_isNone(v___x_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_160_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_158_);
v___x_161_ = l_Lean_Syntax_matchesNull(v___x_158_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v___x_158_);
lean_dec(v_x_96_);
v___x_162_ = l_Lean_Fmt_Error_partialFormatter;
v___x_163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
lean_ctor_set(v___x_163_, 1, v_a_98_);
return v___x_163_;
}
else
{
lean_object* v_docComment_x3f_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v_docComment_x3f_164_ = l_Lean_Syntax_getArg(v___x_158_, v___x_157_);
lean_dec(v___x_158_);
v___x_165_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__9));
lean_inc(v_docComment_x3f_164_);
v___x_166_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_164_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; 
lean_dec(v_docComment_x3f_164_);
lean_dec(v_x_96_);
v___x_167_ = l_Lean_Fmt_Error_partialFormatter;
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v_a_98_);
return v___x_168_;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_169_, 0, v_docComment_x3f_164_);
v_docComment_x3f_102_ = v___x_169_;
v___y_103_ = v_a_97_;
v___y_104_ = v_a_98_;
goto v___jp_101_;
}
}
}
else
{
lean_object* v___x_170_; 
lean_dec(v___x_158_);
v___x_170_ = lean_box(0);
v_docComment_x3f_102_ = v___x_170_;
v___y_103_ = v_a_97_;
v___y_104_ = v_a_98_;
goto v___jp_101_;
}
}
v___jp_101_:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_105_ = lean_unsigned_to_nat(2u);
v___x_106_ = l_Lean_Syntax_getArg(v_x_96_, v___x_105_);
v___x_107_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__1));
lean_inc(v___x_106_);
v___x_108_ = l_Lean_Syntax_isOfKind(v___x_106_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; 
lean_dec(v___x_106_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
v___x_109_ = l_Lean_Fmt_Error_partialFormatter;
v___x_110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v___y_104_);
return v___x_110_;
}
else
{
lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_111_ = lean_unsigned_to_nat(4u);
v___x_112_ = l_Lean_Syntax_getArg(v_x_96_, v___x_111_);
lean_inc(v___x_112_);
v___x_113_ = l_Lean_Syntax_isOfKind(v___x_112_, v___x_107_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; 
lean_dec(v___x_112_);
lean_dec(v___x_106_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
v___x_114_ = l_Lean_Fmt_Error_partialFormatter;
v___x_115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v___y_104_);
return v___x_115_;
}
else
{
lean_object* v___x_116_; lean_object* v_builtinGrindPropagatorTk_117_; lean_object* v___x_118_; 
v___x_116_ = lean_unsigned_to_nat(1u);
v_builtinGrindPropagatorTk_117_ = l_Lean_Syntax_getArg(v_x_96_, v___x_116_);
v___x_118_ = l_Lean_Fmt_fmt(v_builtinGrindPropagatorTk_117_, v___y_103_, v___y_104_);
if (lean_ptr_tag(v___x_118_) == 0)
{
lean_object* v_a_119_; lean_object* v_a_120_; lean_object* v___x_121_; 
v_a_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_a_119_);
v_a_120_ = lean_ctor_get(v___x_118_, 1);
lean_inc(v_a_120_);
lean_dec_ref_known(v___x_118_, 2);
v___x_121_ = l_Lean_Fmt_fmt(v___x_106_, v___y_103_, v_a_120_);
if (lean_ptr_tag(v___x_121_) == 0)
{
lean_object* v_a_122_; lean_object* v_a_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v_a_122_ = lean_ctor_get(v___x_121_, 0);
lean_inc(v_a_122_);
v_a_123_ = lean_ctor_get(v___x_121_, 1);
lean_inc(v_a_123_);
lean_dec_ref_known(v___x_121_, 2);
v___x_124_ = lean_unsigned_to_nat(3u);
v___x_125_ = l_Lean_Syntax_getArg(v_x_96_, v___x_124_);
v___x_126_ = l_Lean_Fmt_fmt(v___x_125_, v___y_103_, v_a_123_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
v_a_128_ = lean_ctor_get(v___x_126_, 1);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_126_, 2);
v___x_129_ = l_Lean_Fmt_fmt(v___x_112_, v___y_103_, v_a_128_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v_a_131_; lean_object* v___x_132_; lean_object* v_colonEqTk_133_; lean_object* v___x_134_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
v_a_131_ = lean_ctor_get(v___x_129_, 1);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_129_, 2);
v___x_132_ = lean_unsigned_to_nat(5u);
v_colonEqTk_133_ = l_Lean_Syntax_getArg(v_x_96_, v___x_132_);
v___x_134_ = l_Lean_Fmt_fmt(v_colonEqTk_133_, v___y_103_, v_a_131_);
if (lean_ptr_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; lean_object* v_a_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_a_135_);
v_a_136_ = lean_ctor_get(v___x_134_, 1);
lean_inc(v_a_136_);
lean_dec_ref_known(v___x_134_, 2);
v___x_137_ = lean_unsigned_to_nat(6u);
v___x_138_ = l_Lean_Syntax_getArg(v_x_96_, v___x_137_);
lean_dec(v_x_96_);
v___x_139_ = l_Lean_Fmt_fmt(v___x_138_, v___y_103_, v_a_136_);
if (lean_ptr_tag(v___x_139_) == 0)
{
lean_object* v_a_140_; lean_object* v_a_141_; uint8_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_140_);
v_a_141_ = lean_ctor_get(v___x_139_, 1);
lean_inc(v_a_141_);
lean_dec_ref_known(v___x_139_, 2);
v___x_142_ = 2;
v___x_143_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_127_, v_a_130_, v___x_142_);
v___x_144_ = lean_mk_empty_array_with_capacity(v___x_124_);
v___x_145_ = lean_array_push(v___x_144_, v_a_119_);
v___x_146_ = lean_array_push(v___x_145_, v_a_122_);
v___x_147_ = lean_array_push(v___x_146_, v___x_143_);
v___x_148_ = 0;
v___x_149_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_149_, 0, v___x_100_);
lean_ctor_set_uint8(v___x_149_, 1, v___x_148_);
lean_ctor_set_uint8(v___x_149_, 2, v___x_148_);
lean_ctor_set_uint8(v___x_149_, 3, v___x_148_);
v___x_150_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_147_, v___x_149_);
v___x_151_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_150_, v_a_135_, v_a_140_, v___x_148_);
v___x_152_ = lean_box(0);
v___x_153_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__2));
v___x_154_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_102_, v___x_152_, v___x_153_, v___x_151_, v___y_103_, v_a_141_);
return v___x_154_;
}
else
{
lean_dec(v_a_135_);
lean_dec(v_a_130_);
lean_dec(v_a_127_);
lean_dec(v_a_122_);
lean_dec(v_a_119_);
lean_dec(v_docComment_x3f_102_);
return v___x_139_;
}
}
else
{
lean_dec(v_a_130_);
lean_dec(v_a_127_);
lean_dec(v_a_122_);
lean_dec(v_a_119_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
return v___x_134_;
}
}
else
{
lean_dec(v_a_127_);
lean_dec(v_a_122_);
lean_dec(v_a_119_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
return v___x_129_;
}
}
else
{
lean_dec(v_a_122_);
lean_dec(v_a_119_);
lean_dec(v___x_112_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
return v___x_126_;
}
}
else
{
lean_dec(v_a_119_);
lean_dec(v___x_112_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
return v___x_121_;
}
}
else
{
lean_dec(v___x_112_);
lean_dec(v___x_106_);
lean_dec(v_docComment_x3f_102_);
lean_dec(v_x_96_);
return v___x_118_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinGrindPropagator___boxed(lean_object* v_x_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_Lean_Fmt_fmtBuiltinGrindPropagator(v_x_171_, v_a_172_, v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1(){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_181_ = l_Lean_Fmt_fmtAttribute;
v___x_182_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinGrindPropagator___closed__1));
v___x_183_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___closed__1));
v___x_184_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinGrindPropagator___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_181_, v___x_182_, v___x_183_, v___x_184_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___boxed(lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1();
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr(lean_object* v_x_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v___x_197_; uint8_t v___x_198_; 
v___x_197_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1));
lean_inc(v_x_194_);
v___x_198_ = l_Lean_Syntax_isOfKind(v_x_194_, v___x_197_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; lean_object* v___x_200_; 
lean_dec(v_x_194_);
v___x_199_ = l_Lean_Fmt_Error_partialFormatter;
v___x_200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v_a_196_);
return v___x_200_;
}
else
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_201_ = lean_unsigned_to_nat(2u);
v___x_202_ = l_Lean_Syntax_getArg(v_x_194_, v___x_201_);
v___x_203_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagator___closed__1));
lean_inc(v___x_202_);
v___x_204_ = l_Lean_Syntax_isOfKind(v___x_202_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec(v___x_202_);
lean_dec(v_x_194_);
v___x_205_ = l_Lean_Fmt_Error_partialFormatter;
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v_a_196_);
return v___x_206_;
}
else
{
lean_object* v___x_207_; lean_object* v_builtinGrindPropagatorTk_208_; lean_object* v___x_209_; 
v___x_207_ = lean_unsigned_to_nat(0u);
v_builtinGrindPropagatorTk_208_ = l_Lean_Syntax_getArg(v_x_194_, v___x_207_);
v___x_209_ = l_Lean_Fmt_fmt(v_builtinGrindPropagatorTk_208_, v_a_195_, v_a_196_);
if (lean_ptr_tag(v___x_209_) == 0)
{
lean_object* v_a_210_; lean_object* v_a_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_a_210_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_a_210_);
v_a_211_ = lean_ctor_get(v___x_209_, 1);
lean_inc(v_a_211_);
lean_dec_ref_known(v___x_209_, 2);
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = l_Lean_Syntax_getArg(v_x_194_, v___x_212_);
lean_dec(v_x_194_);
v___x_214_ = l_Lean_Fmt_fmt(v___x_213_, v_a_195_, v_a_211_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v_a_216_; lean_object* v___x_217_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_215_);
v_a_216_ = lean_ctor_get(v___x_214_, 1);
lean_inc(v_a_216_);
lean_dec_ref_known(v___x_214_, 2);
v___x_217_ = l_Lean_Fmt_fmt(v___x_202_, v_a_195_, v_a_216_);
if (lean_ptr_tag(v___x_217_) == 0)
{
lean_object* v_a_218_; lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_235_; 
v_a_218_ = lean_ctor_get(v___x_217_, 0);
v_a_219_ = lean_ctor_get(v___x_217_, 1);
v_isSharedCheck_235_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_235_ == 0)
{
v___x_221_ = v___x_217_;
v_isShared_222_ = v_isSharedCheck_235_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_inc(v_a_218_);
lean_dec(v___x_217_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_235_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_223_ = lean_mk_empty_array_with_capacity(v___x_201_);
lean_inc_ref(v___x_223_);
v___x_224_ = lean_array_push(v___x_223_, v_a_210_);
v___x_225_ = lean_array_push(v___x_224_, v_a_215_);
v___x_226_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_225_);
lean_dec_ref(v___x_225_);
v___x_227_ = lean_array_push(v___x_223_, v___x_226_);
v___x_228_ = lean_array_push(v___x_227_, v_a_218_);
v___x_229_ = 0;
v___x_230_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_230_, 0, v___x_204_);
lean_ctor_set_uint8(v___x_230_, 1, v___x_229_);
lean_ctor_set_uint8(v___x_230_, 2, v___x_229_);
lean_ctor_set_uint8(v___x_230_, 3, v___x_229_);
v___x_231_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_228_, v___x_230_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_231_);
v___x_233_ = v___x_221_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_a_219_);
v___x_233_ = v_reuseFailAlloc_234_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
return v___x_233_;
}
}
}
else
{
lean_dec(v_a_215_);
lean_dec(v_a_210_);
return v___x_217_;
}
}
else
{
lean_dec(v_a_210_);
lean_dec(v___x_202_);
return v___x_214_;
}
}
else
{
lean_dec(v___x_202_);
lean_dec(v_x_194_);
return v___x_209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___boxed(lean_object* v_x_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr(v_x_236_, v_a_237_, v_a_238_);
lean_dec_ref(v_a_237_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1(){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_246_ = l_Lean_Fmt_fmtAttribute;
v___x_247_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___closed__1));
v___x_248_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___closed__1));
v___x_249_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindPropagatorBuiltinAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_246_, v___x_247_, v___x_248_, v___x_249_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___boxed(lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1();
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
return v_res_253_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagator___regBuiltin_Lean_Fmt_fmtGrindPropagator__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtBuiltinGrindPropagator___regBuiltin_Lean_Fmt_fmtBuiltinGrindPropagator__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Propagator_0__Lean_Fmt_fmtGrindPropagatorBuiltinAttr___regBuiltin_Lean_Fmt_fmtGrindPropagatorBuiltinAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin);
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Grind_Propagator(builtin);
}
#ifdef __cplusplus
}
#endif
