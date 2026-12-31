// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Meta
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Meta import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtRwLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimpLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAppLike(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_tacticOptConfigItems___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtEvalPrec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtEvalPrec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtEvalPrec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termEval_prec_"};
static const lean_object* l_Lean_Fmt_fmtEvalPrec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtEvalPrec___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEvalPrec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(55, 225, 125, 23, 245, 187, 1, 255)}};
static const lean_object* l_Lean_Fmt_fmtEvalPrec___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtEvalPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(228, 91, 226, 44, 149, 217, 170, 138)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtEvalPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termEval_prio_"};
static const lean_object* l_Lean_Fmt_fmtEvalPrio___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEvalPrio___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtEvalPrio___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEvalPrio___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEvalPrio___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEvalPrio___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 155, 229, 233, 248, 162, 206, 174)}};
static const lean_object* l_Lean_Fmt_fmtEvalPrio___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtEvalPrio___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrio___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtEvalPrio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 76, 110, 55, 176, 174, 143, 253)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtErw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtErw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtErw___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tacticErw___"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtErw___closed__2_value),LEAN_SCALAR_PTR_LITERAL(209, 238, 24, 88, 158, 88, 125, 211)}};
static const lean_object* l_Lean_Fmt_fmtErw___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtErw___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtErw___closed__4_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtErw___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtErw___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rwRuleSeq"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__7_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__7_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__7_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtErw___closed__6_value),LEAN_SCALAR_PTR_LITERAL(170, 212, 96, 120, 212, 17, 101, 100)}};
static const lean_object* l_Lean_Fmt_fmtErw___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__7_value;
static const lean_string_object l_Lean_Fmt_fmtErw___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Lean_Fmt_fmtErw___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__8_value;
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__9_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__9_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtErw___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtErw___closed__9_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtErw___closed__8_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Lean_Fmt_fmtErw___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtErw___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtErw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtErw___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "fmtErw"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 126, 248, 121, 223, 57, 173, 151)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpAllKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "simpAllKind"};
static const lean_object* l_Lean_Fmt_fmtSimpAllKind___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 105, 142, 36, 223, 225, 123, 184)}};
static const lean_object* l_Lean_Fmt_fmtSimpAllKind___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllKind___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllKind(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllKind___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSimpAllKind"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 134, 255, 84, 243, 149, 58, 228)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDsimpKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "dsimpKind"};
static const lean_object* l_Lean_Fmt_fmtDsimpKind___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtDsimpKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 20, 82, 166, 5, 15, 155, 11)}};
static const lean_object* l_Lean_Fmt_fmtDsimpKind___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDsimpKind___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDsimpKind(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDsimpKind___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDsimpKind"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(36, 100, 98, 144, 239, 82, 118, 4)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "declareSimpLikeTactic"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 29, 238, 199, 239, 152, 213, 112)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__4_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__7_value;
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__9_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__9_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtDeclareSimpLikeTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 134, 221, 204, 214, 202, 57, 62)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simpAutoUnfold"};
static const lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 205, 236, 180, 188, 29, 173, 240)}};
static const lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "discharger"};
static const lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__2_value),LEAN_SCALAR_PTR_LITERAL(233, 186, 255, 143, 150, 72, 152, 71)}};
static const lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSimpAutoUnfold___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAutoUnfold(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtSimpAutoUnfold"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 229, 149, 59, 227, 155, 195, 183)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpArith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpArith"};
static const lean_object* l_Lean_Fmt_fmtSimpArith___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 47, 198, 44, 197, 94, 244, 200)}};
static const lean_object* l_Lean_Fmt_fmtSimpArith___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpArith___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArith___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtSimpArith"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 122, 183, 165, 149, 58, 2, 204)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpArithBang___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "simpArithBang"};
static const lean_object* l_Lean_Fmt_fmtSimpArithBang___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpArithBang___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 151, 237, 27, 117, 76, 215, 64)}};
static const lean_object* l_Lean_Fmt_fmtSimpArithBang___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpArithBang___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArithBang(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArithBang___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtSimpArithBang"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 123, 224, 135, 13, 148, 191, 255)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "simpAllAutoUnfold"};
static const lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 140, 78, 27, 53, 62, 238, 147)}};
static const lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSimpAllAutoUnfold"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 87, 50, 154, 121, 183, 22, 10)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpAllArith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "simpAllArith"};
static const lean_object* l_Lean_Fmt_fmtSimpAllArith___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 202, 96, 76, 254, 39, 20, 47)}};
static const lean_object* l_Lean_Fmt_fmtSimpAllArith___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllArith___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArith___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSimpAllArith"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 166, 164, 101, 15, 3, 43, 41)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpAllArithBang___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "simpAllArithBang"};
static const lean_object* l_Lean_Fmt_fmtSimpAllArithBang___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 196, 181, 251, 41, 107, 56, 49)}};
static const lean_object* l_Lean_Fmt_fmtSimpAllArithBang___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpAllArithBang___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArithBang(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArithBang___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtSimpAllArithBang"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 69, 188, 78, 188, 96, 120, 85)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimpAutoUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dsimpAutoUnfold"};
static const lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtErw___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 242, 55, 207, 18, 232, 241, 249)}};
static const lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtDSimpAutoUnfold"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEvalPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 89, 252, 179, 40, 250, 131, 209)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrec(lean_object* v_x_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_9_; uint8_t v___x_10_; 
v___x_9_ = ((lean_object*)(l_Lean_Fmt_fmtEvalPrec___closed__2));
lean_inc(v_x_6_);
v___x_10_ = l_Lean_Syntax_isOfKind(v_x_6_, v___x_9_);
if (v___x_10_ == 0)
{
lean_object* v___x_11_; lean_object* v___x_12_; 
lean_dec(v_x_6_);
v___x_11_ = l_Lean_Fmt_Error_partialFormatter;
v___x_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v_a_8_);
return v___x_12_;
}
else
{
lean_object* v___x_13_; lean_object* v_evalPrecTk_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_13_ = lean_unsigned_to_nat(0u);
v_evalPrecTk_14_ = l_Lean_Syntax_getArg(v_x_6_, v___x_13_);
v___x_15_ = lean_unsigned_to_nat(1u);
v___x_16_ = l_Lean_Syntax_getArg(v_x_6_, v___x_15_);
lean_dec(v_x_6_);
v___x_17_ = lean_unsigned_to_nat(2u);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
v___x_19_ = lean_array_push(v___x_18_, v_evalPrecTk_14_);
v___x_20_ = lean_array_push(v___x_19_, v___x_16_);
v___x_21_ = l_Lean_Fmt_fmtAppLike(v___x_20_, v_a_7_, v_a_8_);
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrec___boxed(lean_object* v_x_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_Fmt_fmtEvalPrec(v_x_22_, v_a_23_, v_a_24_);
lean_dec_ref(v_a_23_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1(){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_33_ = l_Lean_Fmt_fmtAttribute;
v___x_34_ = ((lean_object*)(l_Lean_Fmt_fmtEvalPrec___closed__2));
v___x_35_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___closed__2));
v___x_36_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtEvalPrec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_33_, v___x_34_, v___x_35_, v___x_36_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___boxed(lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1();
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrio(lean_object* v_x_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = ((lean_object*)(l_Lean_Fmt_fmtEvalPrio___closed__1));
lean_inc(v_x_45_);
v___x_49_ = l_Lean_Syntax_isOfKind(v_x_45_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; 
lean_dec(v_x_45_);
v___x_50_ = l_Lean_Fmt_Error_partialFormatter;
v___x_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
lean_ctor_set(v___x_51_, 1, v_a_47_);
return v___x_51_;
}
else
{
lean_object* v___x_52_; lean_object* v_evalPrioTk_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_52_ = lean_unsigned_to_nat(0u);
v_evalPrioTk_53_ = l_Lean_Syntax_getArg(v_x_45_, v___x_52_);
v___x_54_ = lean_unsigned_to_nat(1u);
v___x_55_ = l_Lean_Syntax_getArg(v_x_45_, v___x_54_);
lean_dec(v_x_45_);
v___x_56_ = lean_unsigned_to_nat(2u);
v___x_57_ = lean_mk_empty_array_with_capacity(v___x_56_);
v___x_58_ = lean_array_push(v___x_57_, v_evalPrioTk_53_);
v___x_59_ = lean_array_push(v___x_58_, v___x_55_);
v___x_60_ = l_Lean_Fmt_fmtAppLike(v___x_59_, v_a_46_, v_a_47_);
return v___x_60_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEvalPrio___boxed(lean_object* v_x_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Fmt_fmtEvalPrio(v_x_61_, v_a_62_, v_a_63_);
lean_dec_ref(v_a_62_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1(){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_71_ = l_Lean_Fmt_fmtAttribute;
v___x_72_ = ((lean_object*)(l_Lean_Fmt_fmtEvalPrio___closed__1));
v___x_73_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___closed__1));
v___x_74_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtEvalPrio___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_71_, v___x_72_, v___x_73_, v___x_74_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___boxed(lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1();
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtErw(lean_object* v_x_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_108_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__3));
lean_inc(v_x_105_);
v___x_109_ = l_Lean_Syntax_isOfKind(v_x_105_, v___x_108_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; 
lean_dec(v_x_105_);
v___x_110_ = l_Lean_Fmt_Error_partialFormatter;
v___x_111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v_a_107_);
return v___x_111_;
}
else
{
lean_object* v___x_112_; lean_object* v_cfg_113_; lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_112_ = lean_unsigned_to_nat(1u);
v_cfg_113_ = l_Lean_Syntax_getArg(v_x_105_, v___x_112_);
v___x_114_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_113_);
v___x_115_ = l_Lean_Syntax_isOfKind(v_cfg_113_, v___x_114_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
lean_dec(v_cfg_113_);
lean_dec(v_x_105_);
v___x_116_ = l_Lean_Fmt_Error_partialFormatter;
v___x_117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
lean_ctor_set(v___x_117_, 1, v_a_107_);
return v___x_117_;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_118_ = lean_unsigned_to_nat(2u);
v___x_119_ = l_Lean_Syntax_getArg(v_x_105_, v___x_118_);
v___x_120_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__7));
lean_inc(v___x_119_);
v___x_121_ = l_Lean_Syntax_isOfKind(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; 
lean_dec(v___x_119_);
lean_dec(v_cfg_113_);
lean_dec(v_x_105_);
v___x_122_ = l_Lean_Fmt_Error_partialFormatter;
v___x_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v_a_107_);
return v___x_123_;
}
else
{
lean_object* v___x_124_; lean_object* v_erwTk_125_; lean_object* v_loc_x3f_127_; lean_object* v___y_128_; lean_object* v___y_129_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_124_ = lean_unsigned_to_nat(0u);
v_erwTk_125_ = l_Lean_Syntax_getArg(v_x_105_, v___x_124_);
v___x_132_ = lean_unsigned_to_nat(3u);
v___x_133_ = l_Lean_Syntax_getArg(v_x_105_, v___x_132_);
lean_dec(v_x_105_);
v___x_134_ = l_Lean_Syntax_isNone(v___x_133_);
if (v___x_134_ == 0)
{
uint8_t v___x_135_; 
lean_inc(v___x_133_);
v___x_135_ = l_Lean_Syntax_matchesNull(v___x_133_, v___x_112_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec(v___x_133_);
lean_dec(v_erwTk_125_);
lean_dec(v___x_119_);
lean_dec(v_cfg_113_);
v___x_136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v_a_107_);
return v___x_137_;
}
else
{
lean_object* v_loc_x3f_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v_loc_x3f_138_ = l_Lean_Syntax_getArg(v___x_133_, v___x_124_);
lean_dec(v___x_133_);
v___x_139_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__9));
lean_inc(v_loc_x3f_138_);
v___x_140_ = l_Lean_Syntax_isOfKind(v_loc_x3f_138_, v___x_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
lean_dec(v_loc_x3f_138_);
lean_dec(v_erwTk_125_);
lean_dec(v___x_119_);
lean_dec(v_cfg_113_);
v___x_141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v_a_107_);
return v___x_142_;
}
else
{
lean_object* v___x_143_; 
v___x_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_143_, 0, v_loc_x3f_138_);
v_loc_x3f_127_ = v___x_143_;
v___y_128_ = v_a_106_;
v___y_129_ = v_a_107_;
goto v___jp_126_;
}
}
}
else
{
lean_object* v___x_144_; 
lean_dec(v___x_133_);
v___x_144_ = lean_box(0);
v_loc_x3f_127_ = v___x_144_;
v___y_128_ = v_a_106_;
v___y_129_ = v_a_107_;
goto v___jp_126_;
}
v___jp_126_:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_130_, 0, v_cfg_113_);
v___x_131_ = l_Lean_Fmt_fmtRwLike(v_erwTk_125_, v___x_130_, v___x_119_, v_loc_x3f_127_, v___y_128_, v___y_129_);
return v___x_131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtErw___boxed(lean_object* v_x_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Fmt_fmtErw(v_x_145_, v_a_146_, v_a_147_);
lean_dec_ref(v_a_146_);
return v_res_148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1(){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_155_ = l_Lean_Fmt_fmtAttribute;
v___x_156_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__3));
v___x_157_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___closed__1));
v___x_158_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtErw___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_155_, v___x_156_, v___x_157_, v___x_158_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___boxed(lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1();
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllKind(lean_object* v_x_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllKind___closed__1));
lean_inc(v_x_169_);
v___x_173_ = l_Lean_Syntax_isOfKind(v_x_169_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_dec(v_x_169_);
v___x_174_ = l_Lean_Fmt_Error_partialFormatter;
v___x_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v_a_171_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; lean_object* v_lbTk_177_; lean_object* v___x_178_; lean_object* v_allTk_179_; lean_object* v___x_180_; lean_object* v_colonEqTk_181_; lean_object* v___x_182_; lean_object* v_trueTk_183_; lean_object* v___x_184_; lean_object* v_rbTk_185_; lean_object* v___x_186_; 
v___x_176_ = lean_unsigned_to_nat(0u);
v_lbTk_177_ = l_Lean_Syntax_getArg(v_x_169_, v___x_176_);
v___x_178_ = lean_unsigned_to_nat(1u);
v_allTk_179_ = l_Lean_Syntax_getArg(v_x_169_, v___x_178_);
v___x_180_ = lean_unsigned_to_nat(2u);
v_colonEqTk_181_ = l_Lean_Syntax_getArg(v_x_169_, v___x_180_);
v___x_182_ = lean_unsigned_to_nat(3u);
v_trueTk_183_ = l_Lean_Syntax_getArg(v_x_169_, v___x_182_);
v___x_184_ = lean_unsigned_to_nat(4u);
v_rbTk_185_ = l_Lean_Syntax_getArg(v_x_169_, v___x_184_);
lean_dec(v_x_169_);
v___x_186_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_177_, v_allTk_179_, v_colonEqTk_181_, v_trueTk_183_, v_rbTk_185_, v_a_170_, v_a_171_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllKind___boxed(lean_object* v_x_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Lean_Fmt_fmtSimpAllKind(v_x_187_, v_a_188_, v_a_189_);
lean_dec_ref(v_a_188_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1(){
_start:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_197_ = l_Lean_Fmt_fmtAttribute;
v___x_198_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllKind___closed__1));
v___x_199_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___closed__1));
v___x_200_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpAllKind___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_197_, v___x_198_, v___x_199_, v___x_200_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___boxed(lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1();
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDsimpKind(lean_object* v_x_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_214_ = ((lean_object*)(l_Lean_Fmt_fmtDsimpKind___closed__1));
lean_inc(v_x_211_);
v___x_215_ = l_Lean_Syntax_isOfKind(v_x_211_, v___x_214_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; 
lean_dec(v_x_211_);
v___x_216_ = l_Lean_Fmt_Error_partialFormatter;
v___x_217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v_a_213_);
return v___x_217_;
}
else
{
lean_object* v___x_218_; lean_object* v_lbTk_219_; lean_object* v___x_220_; lean_object* v_dsimpTk_221_; lean_object* v___x_222_; lean_object* v_colonEqTk_223_; lean_object* v___x_224_; lean_object* v_trueTk_225_; lean_object* v___x_226_; lean_object* v_rbTk_227_; lean_object* v___x_228_; 
v___x_218_ = lean_unsigned_to_nat(0u);
v_lbTk_219_ = l_Lean_Syntax_getArg(v_x_211_, v___x_218_);
v___x_220_ = lean_unsigned_to_nat(1u);
v_dsimpTk_221_ = l_Lean_Syntax_getArg(v_x_211_, v___x_220_);
v___x_222_ = lean_unsigned_to_nat(2u);
v_colonEqTk_223_ = l_Lean_Syntax_getArg(v_x_211_, v___x_222_);
v___x_224_ = lean_unsigned_to_nat(3u);
v_trueTk_225_ = l_Lean_Syntax_getArg(v_x_211_, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(4u);
v_rbTk_227_ = l_Lean_Syntax_getArg(v_x_211_, v___x_226_);
lean_dec(v_x_211_);
v___x_228_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_219_, v_dsimpTk_221_, v_colonEqTk_223_, v_trueTk_225_, v_rbTk_227_, v_a_212_, v_a_213_);
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDsimpKind___boxed(lean_object* v_x_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lean_Fmt_fmtDsimpKind(v_x_229_, v_a_230_, v_a_231_);
lean_dec_ref(v_a_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1(){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_239_ = l_Lean_Fmt_fmtAttribute;
v___x_240_ = ((lean_object*)(l_Lean_Fmt_fmtDsimpKind___closed__1));
v___x_241_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___closed__1));
v___x_242_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDsimpKind___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_239_, v___x_240_, v___x_241_, v___x_242_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___boxed(lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1();
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0(size_t v_sz_247_, size_t v_i_248_, lean_object* v_bs_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
uint8_t v___x_252_; 
v___x_252_ = lean_usize_dec_lt(v_i_248_, v_sz_247_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; 
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v_bs_249_);
lean_ctor_set(v___x_253_, 1, v___y_251_);
return v___x_253_;
}
else
{
lean_object* v_v_254_; lean_object* v___x_255_; 
v_v_254_ = lean_array_uget_borrowed(v_bs_249_, v_i_248_);
lean_inc(v_v_254_);
v___x_255_ = l_Lean_Fmt_fmt(v_v_254_, v___y_250_, v___y_251_);
if (lean_ptr_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; lean_object* v_a_257_; lean_object* v___x_258_; lean_object* v_bs_x27_259_; size_t v___x_260_; size_t v___x_261_; lean_object* v___x_262_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_256_);
v_a_257_ = lean_ctor_get(v___x_255_, 1);
lean_inc(v_a_257_);
lean_dec_ref_known(v___x_255_, 2);
v___x_258_ = lean_unsigned_to_nat(0u);
v_bs_x27_259_ = lean_array_uset(v_bs_249_, v_i_248_, v___x_258_);
v___x_260_ = ((size_t)1ULL);
v___x_261_ = lean_usize_add(v_i_248_, v___x_260_);
v___x_262_ = lean_array_uset(v_bs_x27_259_, v_i_248_, v_a_256_);
v_i_248_ = v___x_261_;
v_bs_249_ = v___x_262_;
v___y_251_ = v_a_257_;
goto _start;
}
else
{
lean_object* v_a_264_; lean_object* v_a_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_272_; 
lean_dec_ref(v_bs_249_);
v_a_264_ = lean_ctor_get(v___x_255_, 0);
v_a_265_ = lean_ctor_get(v___x_255_, 1);
v_isSharedCheck_272_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_272_ == 0)
{
v___x_267_ = v___x_255_;
v_isShared_268_ = v_isSharedCheck_272_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_a_265_);
lean_inc(v_a_264_);
lean_dec(v___x_255_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_272_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v___x_270_; 
if (v_isShared_268_ == 0)
{
v___x_270_ = v___x_267_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_a_264_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_a_265_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0___boxed(lean_object* v_sz_273_, lean_object* v_i_274_, lean_object* v_bs_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
size_t v_sz_boxed_278_; size_t v_i_boxed_279_; lean_object* v_res_280_; 
v_sz_boxed_278_ = lean_unbox_usize(v_sz_273_);
lean_dec(v_sz_273_);
v_i_boxed_279_ = lean_unbox_usize(v_i_274_);
lean_dec(v_i_274_);
v_res_280_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0(v_sz_boxed_278_, v_i_boxed_279_, v_bs_275_, v___y_276_, v___y_277_);
lean_dec_ref(v___y_276_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic(lean_object* v_x_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v___x_306_; uint8_t v___x_307_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___y_314_; lean_object* v___y_315_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v_opt_x3f_406_; lean_object* v___y_407_; lean_object* v___y_408_; 
v___x_306_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1));
lean_inc(v_x_303_);
v___x_307_ = l_Lean_Syntax_isOfKind(v_x_303_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v_x_303_);
v___x_452_ = l_Lean_Fmt_Error_partialFormatter;
v___x_453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
lean_ctor_set(v___x_453_, 1, v_a_305_);
return v___x_453_;
}
else
{
lean_object* v___x_454_; lean_object* v_doc_x3f_456_; lean_object* v___y_457_; lean_object* v___y_458_; lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_454_ = lean_unsigned_to_nat(0u);
v___x_470_ = l_Lean_Syntax_getArg(v_x_303_, v___x_454_);
v___x_471_ = l_Lean_Syntax_isNone(v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_472_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_470_);
v___x_473_ = l_Lean_Syntax_matchesNull(v___x_470_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; lean_object* v___x_475_; 
lean_dec(v___x_470_);
lean_dec(v_x_303_);
v___x_474_ = l_Lean_Fmt_Error_partialFormatter;
v___x_475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
lean_ctor_set(v___x_475_, 1, v_a_305_);
return v___x_475_;
}
else
{
lean_object* v_doc_x3f_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_doc_x3f_476_ = l_Lean_Syntax_getArg(v___x_470_, v___x_454_);
lean_dec(v___x_470_);
v___x_477_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__10));
lean_inc(v_doc_x3f_476_);
v___x_478_ = l_Lean_Syntax_isOfKind(v_doc_x3f_476_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; lean_object* v___x_480_; 
lean_dec(v_doc_x3f_476_);
lean_dec(v_x_303_);
v___x_479_ = l_Lean_Fmt_Error_partialFormatter;
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v_a_305_);
return v___x_480_;
}
else
{
lean_object* v___x_481_; 
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v_doc_x3f_476_);
v_doc_x3f_456_ = v___x_481_;
v___y_457_ = v_a_304_;
v___y_458_ = v_a_305_;
goto v___jp_455_;
}
}
}
else
{
lean_object* v___x_482_; 
lean_dec(v___x_470_);
v___x_482_ = lean_box(0);
v_doc_x3f_456_ = v___x_482_;
v___y_457_ = v_a_304_;
v___y_458_ = v_a_305_;
goto v___jp_455_;
}
v___jp_455_:
{
lean_object* v___x_459_; lean_object* v_declTk_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_459_ = lean_unsigned_to_nat(1u);
v_declTk_460_ = l_Lean_Syntax_getArg(v_x_303_, v___x_459_);
v___x_461_ = lean_unsigned_to_nat(2u);
v___x_462_ = l_Lean_Syntax_getArg(v_x_303_, v___x_461_);
v___x_463_ = l_Lean_Syntax_isNone(v___x_462_);
if (v___x_463_ == 0)
{
uint8_t v___x_464_; 
lean_inc(v___x_462_);
v___x_464_ = l_Lean_Syntax_matchesNull(v___x_462_, v___x_459_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___x_466_; 
lean_dec(v___x_462_);
lean_dec(v_declTk_460_);
lean_dec(v_doc_x3f_456_);
lean_dec(v_x_303_);
v___x_465_ = l_Lean_Fmt_Error_partialFormatter;
v___x_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v___y_458_);
return v___x_466_;
}
else
{
lean_object* v_opt_x3f_467_; lean_object* v___x_468_; 
v_opt_x3f_467_ = l_Lean_Syntax_getArg(v___x_462_, v___x_454_);
lean_dec(v___x_462_);
v___x_468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_468_, 0, v_opt_x3f_467_);
v___y_404_ = v_doc_x3f_456_;
v___y_405_ = v_declTk_460_;
v_opt_x3f_406_ = v___x_468_;
v___y_407_ = v___y_457_;
v___y_408_ = v___y_458_;
goto v___jp_403_;
}
}
else
{
lean_object* v___x_469_; 
lean_dec(v___x_462_);
v___x_469_ = lean_box(0);
v___y_404_ = v_doc_x3f_456_;
v___y_405_ = v_declTk_460_;
v_opt_x3f_406_ = v___x_469_;
v___y_407_ = v___y_457_;
v___y_408_ = v___y_458_;
goto v___jp_403_;
}
}
}
v___jp_308_:
{
lean_object* v___x_318_; 
v___x_318_ = l_Lean_Fmt_fmt_x3f(v___y_317_, v___y_314_, v___y_312_);
if (lean_ptr_tag(v___x_318_) == 0)
{
lean_object* v_a_319_; lean_object* v_a_320_; uint8_t v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_a_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_a_319_);
v_a_320_ = lean_ctor_get(v___x_318_, 1);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_318_, 2);
v___x_321_ = 0;
v___x_322_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_322_, 0, v___x_307_);
lean_ctor_set_uint8(v___x_322_, 1, v___x_321_);
lean_ctor_set_uint8(v___x_322_, 2, v___x_321_);
lean_ctor_set_uint8(v___x_322_, 3, v___x_321_);
v___x_323_ = l_Lean_Fmt_fmt(v___y_311_, v___y_314_, v_a_320_);
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; lean_object* v_a_325_; lean_object* v___x_326_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
v_a_325_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_a_325_);
lean_dec_ref_known(v___x_323_, 2);
v___x_326_ = l_Lean_Fmt_fmt(v___y_313_, v___y_314_, v_a_325_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v___x_329_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc(v_a_327_);
v_a_328_ = lean_ctor_get(v___x_326_, 1);
lean_inc(v_a_328_);
lean_dec_ref_known(v___x_326_, 2);
v___x_329_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v___y_309_, v_a_328_);
if (lean_ptr_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v_a_331_; size_t v_sz_332_; size_t v___x_333_; lean_object* v___x_334_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
lean_inc(v_a_330_);
v_a_331_ = lean_ctor_get(v___x_329_, 1);
lean_inc(v_a_331_);
lean_dec_ref_known(v___x_329_, 2);
v_sz_332_ = lean_array_size(v_a_330_);
v___x_333_ = ((size_t)0ULL);
v___x_334_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDeclareSimpLikeTactic_spec__0(v_sz_332_, v___x_333_, v_a_330_, v___y_314_, v_a_331_);
if (lean_ptr_tag(v___x_334_) == 0)
{
lean_object* v_a_335_; lean_object* v_a_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_357_; 
v_a_335_ = lean_ctor_get(v___x_334_, 0);
v_a_336_ = lean_ctor_get(v___x_334_, 1);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_334_);
if (v_isSharedCheck_357_ == 0)
{
v___x_338_ = v___x_334_;
v_isShared_339_ = v_isSharedCheck_357_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_a_336_);
lean_inc(v_a_335_);
lean_dec(v___x_334_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_357_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_340_ = lean_unsigned_to_nat(2u);
v___x_341_ = lean_mk_empty_array_with_capacity(v___x_340_);
lean_inc_ref(v___x_341_);
v___x_342_ = lean_array_push(v___x_341_, v___y_310_);
v___x_343_ = lean_array_push(v___x_342_, v_a_319_);
lean_inc_ref(v___x_322_);
v___x_344_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_343_, v___x_322_);
v___x_345_ = lean_mk_empty_array_with_capacity(v___y_316_);
v___x_346_ = lean_array_push(v___x_345_, v___x_344_);
v___x_347_ = lean_array_push(v___x_346_, v_a_324_);
v___x_348_ = lean_array_push(v___x_347_, v_a_327_);
v___x_349_ = l_Array_append___redArg(v___x_348_, v_a_335_);
lean_dec(v_a_335_);
v___x_350_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_349_, v___x_322_);
v___x_351_ = lean_array_push(v___x_341_, v___y_315_);
v___x_352_ = lean_array_push(v___x_351_, v___x_350_);
v___x_353_ = l_Lean_Fmt_Layouts_lines(v___x_352_);
lean_dec_ref(v___x_352_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_353_);
v___x_355_ = v___x_338_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_a_336_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
return v___x_355_;
}
}
}
else
{
lean_object* v_a_358_; lean_object* v_a_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_366_; 
lean_dec(v_a_327_);
lean_dec(v_a_324_);
lean_dec_ref_known(v___x_322_, 0);
lean_dec(v_a_319_);
lean_dec_ref(v___y_315_);
lean_dec_ref(v___y_310_);
v_a_358_ = lean_ctor_get(v___x_334_, 0);
v_a_359_ = lean_ctor_get(v___x_334_, 1);
v_isSharedCheck_366_ = !lean_is_exclusive(v___x_334_);
if (v_isSharedCheck_366_ == 0)
{
v___x_361_ = v___x_334_;
v_isShared_362_ = v_isSharedCheck_366_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_a_359_);
lean_inc(v_a_358_);
lean_dec(v___x_334_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_366_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_364_; 
if (v_isShared_362_ == 0)
{
v___x_364_ = v___x_361_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_a_358_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_a_359_);
v___x_364_ = v_reuseFailAlloc_365_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
return v___x_364_;
}
}
}
}
else
{
lean_object* v_a_367_; lean_object* v_a_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_375_; 
lean_dec(v_a_327_);
lean_dec(v_a_324_);
lean_dec_ref_known(v___x_322_, 0);
lean_dec(v_a_319_);
lean_dec_ref(v___y_315_);
lean_dec_ref(v___y_310_);
v_a_367_ = lean_ctor_get(v___x_329_, 0);
v_a_368_ = lean_ctor_get(v___x_329_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_375_ == 0)
{
v___x_370_ = v___x_329_;
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_a_368_);
lean_inc(v_a_367_);
lean_dec(v___x_329_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_373_; 
if (v_isShared_371_ == 0)
{
v___x_373_ = v___x_370_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_a_367_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_a_368_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
else
{
lean_dec(v_a_324_);
lean_dec_ref_known(v___x_322_, 0);
lean_dec(v_a_319_);
lean_dec_ref(v___y_315_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
return v___x_326_;
}
}
else
{
lean_dec_ref_known(v___x_322_, 0);
lean_dec(v_a_319_);
lean_dec_ref(v___y_315_);
lean_dec(v___y_313_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
return v___x_323_;
}
}
else
{
lean_dec_ref(v___y_315_);
lean_dec(v___y_313_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
return v___x_318_;
}
}
v___jp_376_:
{
lean_object* v___x_386_; 
v___x_386_ = l_Lean_Fmt_fmt_x3f(v___y_385_, v___y_382_, v___y_378_);
if (lean_ptr_tag(v___x_386_) == 0)
{
lean_object* v_a_387_; lean_object* v_a_388_; lean_object* v___x_389_; 
v_a_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_a_387_);
v_a_388_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_386_, 2);
v___x_389_ = l_Lean_Fmt_fmt(v___y_383_, v___y_382_, v_a_388_);
if (lean_ptr_tag(v___x_389_) == 0)
{
if (!lean_is_scalar(v___y_381_))
{
lean_object* v_a_393_; lean_object* v_a_394_; lean_object* v_val_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_402_; 
v_a_393_ = lean_ctor_get(v___x_389_, 0);
lean_inc(v_a_393_);
v_a_394_ = lean_ctor_get(v___x_389_, 1);
lean_inc(v_a_394_);
lean_dec_ref_known(v___x_389_, 2);
v_val_395_ = lean_ctor_get(v___y_381_, 0);
v_isSharedCheck_402_ = !lean_is_exclusive(v___y_381_);
if (v_isSharedCheck_402_ == 0)
{
v___x_397_ = v___y_381_;
v_isShared_398_ = v_isSharedCheck_402_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_val_395_);
lean_dec(v___y_381_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_402_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_400_; 
if (v_isShared_398_ == 0)
{
v___x_400_ = v___x_397_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_val_395_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
v___y_309_ = v___y_377_;
v___y_310_ = v_a_393_;
v___y_311_ = v___y_379_;
v___y_312_ = v_a_394_;
v___y_313_ = v___y_380_;
v___y_314_ = v___y_382_;
v___y_315_ = v_a_387_;
v___y_316_ = v___y_384_;
v___y_317_ = v___x_400_;
goto v___jp_308_;
}
}
}
else
{
lean_object* v_a_390_; lean_object* v_a_391_; lean_object* v___x_392_; 
v_a_390_ = lean_ctor_get(v___x_389_, 0);
lean_inc(v_a_390_);
v_a_391_ = lean_ctor_get(v___x_389_, 1);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_389_, 2);
v___x_392_ = lean_box(0);
v___y_309_ = v___y_377_;
v___y_310_ = v_a_390_;
v___y_311_ = v___y_379_;
v___y_312_ = v_a_391_;
v___y_313_ = v___y_380_;
v___y_314_ = v___y_382_;
v___y_315_ = v_a_387_;
v___y_316_ = v___y_384_;
v___y_317_ = v___x_392_;
goto v___jp_308_;
}
}
else
{
lean_dec(v_a_387_);
lean_dec(v___y_381_);
lean_dec(v___y_380_);
lean_dec(v___y_379_);
lean_dec(v___y_377_);
return v___x_389_;
}
}
else
{
lean_dec(v___y_383_);
lean_dec(v___y_381_);
lean_dec(v___y_380_);
lean_dec(v___y_379_);
lean_dec(v___y_377_);
return v___x_386_;
}
}
v___jp_403_:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_409_ = lean_unsigned_to_nat(3u);
v___x_410_ = l_Lean_Syntax_getArg(v_x_303_, v___x_409_);
v___x_411_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__3));
v___x_412_ = l_Lean_Syntax_isOfKind(v___x_410_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
lean_dec(v_x_303_);
v___x_413_ = l_Lean_Fmt_Error_partialFormatter;
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v___y_408_);
return v___x_414_;
}
else
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_415_ = lean_unsigned_to_nat(4u);
v___x_416_ = l_Lean_Syntax_getArg(v_x_303_, v___x_415_);
v___x_417_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__5));
lean_inc(v___x_416_);
v___x_418_ = l_Lean_Syntax_isOfKind(v___x_416_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; 
lean_dec(v___x_416_);
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
lean_dec(v_x_303_);
v___x_419_ = l_Lean_Fmt_Error_partialFormatter;
v___x_420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_419_);
lean_ctor_set(v___x_420_, 1, v___y_408_);
return v___x_420_;
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_421_ = lean_unsigned_to_nat(5u);
v___x_422_ = l_Lean_Syntax_getArg(v_x_303_, v___x_421_);
v___x_423_ = l_Lean_Syntax_isOfKind(v___x_422_, v___x_411_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; 
lean_dec(v___x_416_);
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
lean_dec(v_x_303_);
v___x_424_ = l_Lean_Fmt_Error_partialFormatter;
v___x_425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___y_408_);
return v___x_425_;
}
else
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_426_ = lean_unsigned_to_nat(6u);
v___x_427_ = l_Lean_Syntax_getArg(v_x_303_, v___x_426_);
v___x_428_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__7));
lean_inc(v___x_427_);
v___x_429_ = l_Lean_Syntax_isOfKind(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; 
lean_dec(v___x_427_);
lean_dec(v___x_416_);
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
lean_dec(v_x_303_);
v___x_430_ = l_Lean_Fmt_Error_partialFormatter;
v___x_431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
lean_ctor_set(v___x_431_, 1, v___y_408_);
return v___x_431_;
}
else
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_unsigned_to_nat(7u);
v___x_433_ = l_Lean_Syntax_getArg(v_x_303_, v___x_432_);
v___x_434_ = l_Lean_Syntax_isOfKind(v___x_433_, v___x_411_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_436_; 
lean_dec(v___x_427_);
lean_dec(v___x_416_);
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
lean_dec(v_x_303_);
v___x_435_ = l_Lean_Fmt_Error_partialFormatter;
v___x_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___y_408_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; lean_object* v_cfg_438_; lean_object* v___x_439_; uint8_t v___x_440_; 
v___x_437_ = lean_unsigned_to_nat(8u);
v_cfg_438_ = l_Lean_Syntax_getArg(v_x_303_, v___x_437_);
lean_dec(v_x_303_);
v___x_439_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_438_);
v___x_440_ = l_Lean_Syntax_isOfKind(v_cfg_438_, v___x_439_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; lean_object* v___x_442_; 
lean_dec(v_cfg_438_);
lean_dec(v___x_427_);
lean_dec(v___x_416_);
lean_dec(v_opt_x3f_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
v___x_441_ = l_Lean_Fmt_Error_partialFormatter;
v___x_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v___y_408_);
return v___x_442_;
}
else
{
if (!lean_is_scalar(v___y_404_))
{
lean_object* v_val_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_451_; 
v_val_444_ = lean_ctor_get(v___y_404_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___y_404_);
if (v_isSharedCheck_451_ == 0)
{
v___x_446_ = v___y_404_;
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_val_444_);
lean_dec(v___y_404_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_val_444_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
v___y_377_ = v_cfg_438_;
v___y_378_ = v___y_408_;
v___y_379_ = v___x_416_;
v___y_380_ = v___x_427_;
v___y_381_ = v_opt_x3f_406_;
v___y_382_ = v___y_407_;
v___y_383_ = v___y_405_;
v___y_384_ = v___x_409_;
v___y_385_ = v___x_449_;
goto v___jp_376_;
}
}
}
else
{
lean_object* v___x_443_; 
v___x_443_ = lean_box(0);
v___y_377_ = v_cfg_438_;
v___y_378_ = v___y_408_;
v___y_379_ = v___x_416_;
v___y_380_ = v___x_427_;
v___y_381_ = v_opt_x3f_406_;
v___y_382_ = v___y_407_;
v___y_383_ = v___y_405_;
v___y_384_ = v___x_409_;
v___y_385_ = v___x_443_;
goto v___jp_376_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSimpLikeTactic___boxed(lean_object* v_x_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_Lean_Fmt_fmtDeclareSimpLikeTactic(v_x_483_, v_a_484_, v_a_485_);
lean_dec_ref(v_a_484_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1(){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_493_ = l_Lean_Fmt_fmtAttribute;
v___x_494_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___closed__1));
v___x_495_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___closed__1));
v___x_496_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareSimpLikeTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_493_, v___x_494_, v___x_495_, v___x_496_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___boxed(lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1();
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAutoUnfold(lean_object* v_x_513_, lean_object* v_a_514_, lean_object* v_a_515_){
_start:
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__1));
lean_inc(v_x_513_);
v___x_517_ = l_Lean_Syntax_isOfKind(v_x_513_, v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; lean_object* v___x_519_; 
lean_dec(v_x_513_);
v___x_518_ = l_Lean_Fmt_Error_partialFormatter;
v___x_519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
lean_ctor_set(v___x_519_, 1, v_a_515_);
return v___x_519_;
}
else
{
lean_object* v___x_520_; lean_object* v_cfg_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_520_ = lean_unsigned_to_nat(1u);
v_cfg_521_ = l_Lean_Syntax_getArg(v_x_513_, v___x_520_);
v___x_522_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_521_);
v___x_523_ = l_Lean_Syntax_isOfKind(v_cfg_521_, v___x_522_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v_cfg_521_);
lean_dec(v_x_513_);
v___x_524_ = l_Lean_Fmt_Error_partialFormatter;
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
lean_ctor_set(v___x_525_, 1, v_a_515_);
return v___x_525_;
}
else
{
lean_object* v___x_526_; lean_object* v_tk_527_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v_loc_x3f_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v_lbTk_x3f_553_; lean_object* v_args_x3f_554_; lean_object* v_rbTk_x3f_555_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___x_571_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v_only_x3f_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v_disch_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_526_ = lean_unsigned_to_nat(0u);
v_tk_527_ = l_Lean_Syntax_getArg(v_x_513_, v___x_526_);
v___x_571_ = lean_unsigned_to_nat(2u);
v___x_605_ = l_Lean_Syntax_getArg(v_x_513_, v___x_571_);
v___x_606_ = l_Lean_Syntax_isNone(v___x_605_);
if (v___x_606_ == 0)
{
uint8_t v___x_607_; 
lean_inc(v___x_605_);
v___x_607_ = l_Lean_Syntax_matchesNull(v___x_605_, v___x_520_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; 
lean_dec(v___x_605_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
lean_dec(v_x_513_);
v___x_608_ = l_Lean_Fmt_Error_partialFormatter;
v___x_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
lean_ctor_set(v___x_609_, 1, v_a_515_);
return v___x_609_;
}
else
{
lean_object* v_disch_610_; lean_object* v___x_611_; uint8_t v___x_612_; 
v_disch_610_ = l_Lean_Syntax_getArg(v___x_605_, v___x_526_);
lean_dec(v___x_605_);
v___x_611_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_610_);
v___x_612_ = l_Lean_Syntax_isOfKind(v_disch_610_, v___x_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; lean_object* v___x_614_; 
lean_dec(v_disch_610_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
lean_dec(v_x_513_);
v___x_613_ = l_Lean_Fmt_Error_partialFormatter;
v___x_614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
lean_ctor_set(v___x_614_, 1, v_a_515_);
return v___x_614_;
}
else
{
lean_object* v___x_615_; 
v___x_615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_615_, 0, v_disch_610_);
v_disch_593_ = v___x_615_;
v___y_594_ = v_a_514_;
v___y_595_ = v_a_515_;
goto v___jp_592_;
}
}
}
else
{
lean_object* v___x_616_; 
lean_dec(v___x_605_);
v___x_616_ = lean_box(0);
v_disch_593_ = v___x_616_;
v___y_594_ = v_a_514_;
v___y_595_ = v_a_515_;
goto v___jp_592_;
}
v___jp_528_:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_mk_empty_array_with_capacity(v___x_520_);
v___x_538_ = lean_array_push(v___x_537_, v_tk_527_);
if (!lean_is_scalar(v___y_532_))
{
lean_object* v_val_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_549_; 
v_val_541_ = lean_ctor_get(v___y_532_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___y_532_);
if (v_isSharedCheck_549_ == 0)
{
v___x_543_ = v___y_532_;
v_isShared_544_ = v_isSharedCheck_549_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_val_541_);
lean_dec(v___y_532_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_549_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_val_541_);
v___x_546_ = v_reuseFailAlloc_548_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
lean_object* v___x_547_; 
v___x_547_ = l_Lean_Fmt_fmtSimpLike(v___x_538_, v_cfg_521_, v___y_530_, v___y_531_, v___y_529_, v___x_546_, v___y_533_, v_loc_x3f_534_, v___y_535_, v___y_536_);
return v___x_547_;
}
}
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_539_ = lean_box(0);
v___x_540_ = l_Lean_Fmt_fmtSimpLike(v___x_538_, v_cfg_521_, v___y_530_, v___y_531_, v___y_529_, v___x_539_, v___y_533_, v_loc_x3f_534_, v___y_535_, v___y_536_);
return v___x_540_;
}
}
v___jp_550_:
{
lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v___x_558_ = lean_unsigned_to_nat(5u);
v___x_559_ = l_Lean_Syntax_getArg(v_x_513_, v___x_558_);
lean_dec(v_x_513_);
v___x_560_ = l_Lean_Syntax_isNone(v___x_559_);
if (v___x_560_ == 0)
{
uint8_t v___x_561_; 
lean_inc(v___x_559_);
v___x_561_ = l_Lean_Syntax_matchesNull(v___x_559_, v___x_520_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; lean_object* v___x_563_; 
lean_dec(v___x_559_);
lean_dec(v_rbTk_x3f_555_);
lean_dec(v_args_x3f_554_);
lean_dec(v_lbTk_x3f_553_);
lean_dec(v___y_552_);
lean_dec(v___y_551_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
v___x_562_ = l_Lean_Fmt_Error_partialFormatter;
v___x_563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
lean_ctor_set(v___x_563_, 1, v___y_557_);
return v___x_563_;
}
else
{
lean_object* v_loc_x3f_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v_loc_x3f_564_ = l_Lean_Syntax_getArg(v___x_559_, v___x_526_);
lean_dec(v___x_559_);
v___x_565_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__9));
lean_inc(v_loc_x3f_564_);
v___x_566_ = l_Lean_Syntax_isOfKind(v_loc_x3f_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_dec(v_loc_x3f_564_);
lean_dec(v_rbTk_x3f_555_);
lean_dec(v_args_x3f_554_);
lean_dec(v_lbTk_x3f_553_);
lean_dec(v___y_552_);
lean_dec(v___y_551_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
v___x_567_ = l_Lean_Fmt_Error_partialFormatter;
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v___y_557_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; 
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v_loc_x3f_564_);
v___y_529_ = v_lbTk_x3f_553_;
v___y_530_ = v___y_551_;
v___y_531_ = v___y_552_;
v___y_532_ = v_args_x3f_554_;
v___y_533_ = v_rbTk_x3f_555_;
v_loc_x3f_534_ = v___x_569_;
v___y_535_ = v___y_556_;
v___y_536_ = v___y_557_;
goto v___jp_528_;
}
}
}
else
{
lean_object* v___x_570_; 
lean_dec(v___x_559_);
v___x_570_ = lean_box(0);
v___y_529_ = v_lbTk_x3f_553_;
v___y_530_ = v___y_551_;
v___y_531_ = v___y_552_;
v___y_532_ = v_args_x3f_554_;
v___y_533_ = v_rbTk_x3f_555_;
v_loc_x3f_534_ = v___x_570_;
v___y_535_ = v___y_556_;
v___y_536_ = v___y_557_;
goto v___jp_528_;
}
}
v___jp_572_:
{
lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_578_ = lean_unsigned_to_nat(4u);
v___x_579_ = l_Lean_Syntax_getArg(v_x_513_, v___x_578_);
v___x_580_ = l_Lean_Syntax_isNone(v___x_579_);
if (v___x_580_ == 0)
{
uint8_t v___x_581_; 
lean_inc(v___x_579_);
v___x_581_ = l_Lean_Syntax_matchesNull(v___x_579_, v___y_573_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_583_; 
lean_dec(v___x_579_);
lean_dec(v_only_x3f_575_);
lean_dec(v___y_574_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
lean_dec(v_x_513_);
v___x_582_ = l_Lean_Fmt_Error_partialFormatter;
v___x_583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_583_, 0, v___x_582_);
lean_ctor_set(v___x_583_, 1, v___y_577_);
return v___x_583_;
}
else
{
lean_object* v_lbTk_x3f_584_; lean_object* v___x_585_; lean_object* v_rbTk_x3f_586_; lean_object* v_args_x3f_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v_lbTk_x3f_584_ = l_Lean_Syntax_getArg(v___x_579_, v___x_526_);
v___x_585_ = l_Lean_Syntax_getArg(v___x_579_, v___x_520_);
v_rbTk_x3f_586_ = l_Lean_Syntax_getArg(v___x_579_, v___x_571_);
lean_dec(v___x_579_);
v_args_x3f_587_ = l_Lean_Syntax_getArgs(v___x_585_);
lean_dec(v___x_585_);
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v_lbTk_x3f_584_);
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v_args_x3f_587_);
v___x_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_590_, 0, v_rbTk_x3f_586_);
v___y_551_ = v___y_574_;
v___y_552_ = v_only_x3f_575_;
v_lbTk_x3f_553_ = v___x_588_;
v_args_x3f_554_ = v___x_589_;
v_rbTk_x3f_555_ = v___x_590_;
v___y_556_ = v___y_576_;
v___y_557_ = v___y_577_;
goto v___jp_550_;
}
}
else
{
lean_object* v___x_591_; 
lean_dec(v___x_579_);
v___x_591_ = lean_box(0);
v___y_551_ = v___y_574_;
v___y_552_ = v_only_x3f_575_;
v_lbTk_x3f_553_ = v___x_591_;
v_args_x3f_554_ = v___x_591_;
v_rbTk_x3f_555_ = v___x_591_;
v___y_556_ = v___y_576_;
v___y_557_ = v___y_577_;
goto v___jp_550_;
}
}
v___jp_592_:
{
lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_596_ = lean_unsigned_to_nat(3u);
v___x_597_ = l_Lean_Syntax_getArg(v_x_513_, v___x_596_);
v___x_598_ = l_Lean_Syntax_isNone(v___x_597_);
if (v___x_598_ == 0)
{
uint8_t v___x_599_; 
lean_inc(v___x_597_);
v___x_599_ = l_Lean_Syntax_matchesNull(v___x_597_, v___x_520_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; 
lean_dec(v___x_597_);
lean_dec(v_disch_593_);
lean_dec(v_tk_527_);
lean_dec(v_cfg_521_);
lean_dec(v_x_513_);
v___x_600_ = l_Lean_Fmt_Error_partialFormatter;
v___x_601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
lean_ctor_set(v___x_601_, 1, v___y_595_);
return v___x_601_;
}
else
{
lean_object* v_only_x3f_602_; lean_object* v___x_603_; 
v_only_x3f_602_ = l_Lean_Syntax_getArg(v___x_597_, v___x_526_);
lean_dec(v___x_597_);
v___x_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_603_, 0, v_only_x3f_602_);
v___y_573_ = v___x_596_;
v___y_574_ = v_disch_593_;
v_only_x3f_575_ = v___x_603_;
v___y_576_ = v___y_594_;
v___y_577_ = v___y_595_;
goto v___jp_572_;
}
}
else
{
lean_object* v___x_604_; 
lean_dec(v___x_597_);
v___x_604_ = lean_box(0);
v___y_573_ = v___x_596_;
v___y_574_ = v_disch_593_;
v_only_x3f_575_ = v___x_604_;
v___y_576_ = v___y_594_;
v___y_577_ = v___y_595_;
goto v___jp_572_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAutoUnfold___boxed(lean_object* v_x_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Lean_Fmt_fmtSimpAutoUnfold(v_x_617_, v_a_618_, v_a_619_);
lean_dec_ref(v_a_618_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1(){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_627_ = l_Lean_Fmt_fmtAttribute;
v___x_628_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__1));
v___x_629_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___closed__1));
v___x_630_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpAutoUnfold___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_627_, v___x_628_, v___x_629_, v___x_630_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___boxed(lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1();
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArith(lean_object* v_x_641_, lean_object* v_a_642_, lean_object* v_a_643_){
_start:
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = ((lean_object*)(l_Lean_Fmt_fmtSimpArith___closed__1));
lean_inc(v_x_641_);
v___x_645_ = l_Lean_Syntax_isOfKind(v_x_641_, v___x_644_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___x_647_; 
lean_dec(v_x_641_);
v___x_646_ = l_Lean_Fmt_Error_partialFormatter;
v___x_647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
lean_ctor_set(v___x_647_, 1, v_a_643_);
return v___x_647_;
}
else
{
lean_object* v___x_648_; lean_object* v_cfg_649_; lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_648_ = lean_unsigned_to_nat(1u);
v_cfg_649_ = l_Lean_Syntax_getArg(v_x_641_, v___x_648_);
v___x_650_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_649_);
v___x_651_ = l_Lean_Syntax_isOfKind(v_cfg_649_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; 
lean_dec(v_cfg_649_);
lean_dec(v_x_641_);
v___x_652_ = l_Lean_Fmt_Error_partialFormatter;
v___x_653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
lean_ctor_set(v___x_653_, 1, v_a_643_);
return v___x_653_;
}
else
{
lean_object* v___x_654_; lean_object* v_tk_655_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v_loc_x3f_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v_lbTk_x3f_681_; lean_object* v_args_x3f_682_; lean_object* v_rbTk_x3f_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___x_699_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v_only_x3f_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v_disch_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v_tk_655_ = l_Lean_Syntax_getArg(v_x_641_, v___x_654_);
v___x_699_ = lean_unsigned_to_nat(2u);
v___x_733_ = l_Lean_Syntax_getArg(v_x_641_, v___x_699_);
v___x_734_ = l_Lean_Syntax_isNone(v___x_733_);
if (v___x_734_ == 0)
{
uint8_t v___x_735_; 
lean_inc(v___x_733_);
v___x_735_ = l_Lean_Syntax_matchesNull(v___x_733_, v___x_648_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_737_; 
lean_dec(v___x_733_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
lean_dec(v_x_641_);
v___x_736_ = l_Lean_Fmt_Error_partialFormatter;
v___x_737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_ctor_set(v___x_737_, 1, v_a_643_);
return v___x_737_;
}
else
{
lean_object* v_disch_738_; lean_object* v___x_739_; uint8_t v___x_740_; 
v_disch_738_ = l_Lean_Syntax_getArg(v___x_733_, v___x_654_);
lean_dec(v___x_733_);
v___x_739_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_738_);
v___x_740_ = l_Lean_Syntax_isOfKind(v_disch_738_, v___x_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; 
lean_dec(v_disch_738_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
lean_dec(v_x_641_);
v___x_741_ = l_Lean_Fmt_Error_partialFormatter;
v___x_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
lean_ctor_set(v___x_742_, 1, v_a_643_);
return v___x_742_;
}
else
{
lean_object* v___x_743_; 
v___x_743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_743_, 0, v_disch_738_);
v_disch_721_ = v___x_743_;
v___y_722_ = v_a_642_;
v___y_723_ = v_a_643_;
goto v___jp_720_;
}
}
}
else
{
lean_object* v___x_744_; 
lean_dec(v___x_733_);
v___x_744_ = lean_box(0);
v_disch_721_ = v___x_744_;
v___y_722_ = v_a_642_;
v___y_723_ = v_a_643_;
goto v___jp_720_;
}
v___jp_656_:
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = lean_mk_empty_array_with_capacity(v___x_648_);
v___x_666_ = lean_array_push(v___x_665_, v_tk_655_);
if (!lean_is_scalar(v___y_658_))
{
lean_object* v_val_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_677_; 
v_val_669_ = lean_ctor_get(v___y_658_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___y_658_);
if (v_isSharedCheck_677_ == 0)
{
v___x_671_ = v___y_658_;
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_val_669_);
lean_dec(v___y_658_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_val_669_);
v___x_674_ = v_reuseFailAlloc_676_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; 
v___x_675_ = l_Lean_Fmt_fmtSimpLike(v___x_666_, v_cfg_649_, v___y_659_, v___y_661_, v___y_657_, v___x_674_, v___y_660_, v_loc_x3f_662_, v___y_663_, v___y_664_);
return v___x_675_;
}
}
}
else
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = lean_box(0);
v___x_668_ = l_Lean_Fmt_fmtSimpLike(v___x_666_, v_cfg_649_, v___y_659_, v___y_661_, v___y_657_, v___x_667_, v___y_660_, v_loc_x3f_662_, v___y_663_, v___y_664_);
return v___x_668_;
}
}
v___jp_678_:
{
lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_686_ = lean_unsigned_to_nat(5u);
v___x_687_ = l_Lean_Syntax_getArg(v_x_641_, v___x_686_);
lean_dec(v_x_641_);
v___x_688_ = l_Lean_Syntax_isNone(v___x_687_);
if (v___x_688_ == 0)
{
uint8_t v___x_689_; 
lean_inc(v___x_687_);
v___x_689_ = l_Lean_Syntax_matchesNull(v___x_687_, v___x_648_);
if (v___x_689_ == 0)
{
lean_object* v___x_690_; lean_object* v___x_691_; 
lean_dec(v___x_687_);
lean_dec(v_rbTk_x3f_683_);
lean_dec(v_args_x3f_682_);
lean_dec(v_lbTk_x3f_681_);
lean_dec(v___y_680_);
lean_dec(v___y_679_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
v___x_690_ = l_Lean_Fmt_Error_partialFormatter;
v___x_691_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
lean_ctor_set(v___x_691_, 1, v___y_685_);
return v___x_691_;
}
else
{
lean_object* v_loc_x3f_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_loc_x3f_692_ = l_Lean_Syntax_getArg(v___x_687_, v___x_654_);
lean_dec(v___x_687_);
v___x_693_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__9));
lean_inc(v_loc_x3f_692_);
v___x_694_ = l_Lean_Syntax_isOfKind(v_loc_x3f_692_, v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; 
lean_dec(v_loc_x3f_692_);
lean_dec(v_rbTk_x3f_683_);
lean_dec(v_args_x3f_682_);
lean_dec(v_lbTk_x3f_681_);
lean_dec(v___y_680_);
lean_dec(v___y_679_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
v___x_695_ = l_Lean_Fmt_Error_partialFormatter;
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___y_685_);
return v___x_696_;
}
else
{
lean_object* v___x_697_; 
v___x_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_697_, 0, v_loc_x3f_692_);
v___y_657_ = v_lbTk_x3f_681_;
v___y_658_ = v_args_x3f_682_;
v___y_659_ = v___y_679_;
v___y_660_ = v_rbTk_x3f_683_;
v___y_661_ = v___y_680_;
v_loc_x3f_662_ = v___x_697_;
v___y_663_ = v___y_684_;
v___y_664_ = v___y_685_;
goto v___jp_656_;
}
}
}
else
{
lean_object* v___x_698_; 
lean_dec(v___x_687_);
v___x_698_ = lean_box(0);
v___y_657_ = v_lbTk_x3f_681_;
v___y_658_ = v_args_x3f_682_;
v___y_659_ = v___y_679_;
v___y_660_ = v_rbTk_x3f_683_;
v___y_661_ = v___y_680_;
v_loc_x3f_662_ = v___x_698_;
v___y_663_ = v___y_684_;
v___y_664_ = v___y_685_;
goto v___jp_656_;
}
}
v___jp_700_:
{
lean_object* v___x_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_706_ = lean_unsigned_to_nat(4u);
v___x_707_ = l_Lean_Syntax_getArg(v_x_641_, v___x_706_);
v___x_708_ = l_Lean_Syntax_isNone(v___x_707_);
if (v___x_708_ == 0)
{
uint8_t v___x_709_; 
lean_inc(v___x_707_);
v___x_709_ = l_Lean_Syntax_matchesNull(v___x_707_, v___y_701_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; 
lean_dec(v___x_707_);
lean_dec(v_only_x3f_703_);
lean_dec(v___y_702_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
lean_dec(v_x_641_);
v___x_710_ = l_Lean_Fmt_Error_partialFormatter;
v___x_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v___y_705_);
return v___x_711_;
}
else
{
lean_object* v_lbTk_x3f_712_; lean_object* v___x_713_; lean_object* v_rbTk_x3f_714_; lean_object* v_args_x3f_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v_lbTk_x3f_712_ = l_Lean_Syntax_getArg(v___x_707_, v___x_654_);
v___x_713_ = l_Lean_Syntax_getArg(v___x_707_, v___x_648_);
v_rbTk_x3f_714_ = l_Lean_Syntax_getArg(v___x_707_, v___x_699_);
lean_dec(v___x_707_);
v_args_x3f_715_ = l_Lean_Syntax_getArgs(v___x_713_);
lean_dec(v___x_713_);
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v_lbTk_x3f_712_);
v___x_717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_717_, 0, v_args_x3f_715_);
v___x_718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_718_, 0, v_rbTk_x3f_714_);
v___y_679_ = v___y_702_;
v___y_680_ = v_only_x3f_703_;
v_lbTk_x3f_681_ = v___x_716_;
v_args_x3f_682_ = v___x_717_;
v_rbTk_x3f_683_ = v___x_718_;
v___y_684_ = v___y_704_;
v___y_685_ = v___y_705_;
goto v___jp_678_;
}
}
else
{
lean_object* v___x_719_; 
lean_dec(v___x_707_);
v___x_719_ = lean_box(0);
v___y_679_ = v___y_702_;
v___y_680_ = v_only_x3f_703_;
v_lbTk_x3f_681_ = v___x_719_;
v_args_x3f_682_ = v___x_719_;
v_rbTk_x3f_683_ = v___x_719_;
v___y_684_ = v___y_704_;
v___y_685_ = v___y_705_;
goto v___jp_678_;
}
}
v___jp_720_:
{
lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_724_ = lean_unsigned_to_nat(3u);
v___x_725_ = l_Lean_Syntax_getArg(v_x_641_, v___x_724_);
v___x_726_ = l_Lean_Syntax_isNone(v___x_725_);
if (v___x_726_ == 0)
{
uint8_t v___x_727_; 
lean_inc(v___x_725_);
v___x_727_ = l_Lean_Syntax_matchesNull(v___x_725_, v___x_648_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; 
lean_dec(v___x_725_);
lean_dec(v_disch_721_);
lean_dec(v_tk_655_);
lean_dec(v_cfg_649_);
lean_dec(v_x_641_);
v___x_728_ = l_Lean_Fmt_Error_partialFormatter;
v___x_729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
lean_ctor_set(v___x_729_, 1, v___y_723_);
return v___x_729_;
}
else
{
lean_object* v_only_x3f_730_; lean_object* v___x_731_; 
v_only_x3f_730_ = l_Lean_Syntax_getArg(v___x_725_, v___x_654_);
lean_dec(v___x_725_);
v___x_731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_731_, 0, v_only_x3f_730_);
v___y_701_ = v___x_724_;
v___y_702_ = v_disch_721_;
v_only_x3f_703_ = v___x_731_;
v___y_704_ = v___y_722_;
v___y_705_ = v___y_723_;
goto v___jp_700_;
}
}
else
{
lean_object* v___x_732_; 
lean_dec(v___x_725_);
v___x_732_ = lean_box(0);
v___y_701_ = v___x_724_;
v___y_702_ = v_disch_721_;
v_only_x3f_703_ = v___x_732_;
v___y_704_ = v___y_722_;
v___y_705_ = v___y_723_;
goto v___jp_700_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArith___boxed(lean_object* v_x_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Lean_Fmt_fmtSimpArith(v_x_745_, v_a_746_, v_a_747_);
lean_dec_ref(v_a_746_);
return v_res_748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1(){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_755_ = l_Lean_Fmt_fmtAttribute;
v___x_756_ = ((lean_object*)(l_Lean_Fmt_fmtSimpArith___closed__1));
v___x_757_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___closed__1));
v___x_758_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpArith___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_755_, v___x_756_, v___x_757_, v___x_758_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___boxed(lean_object* v_a_761_){
_start:
{
lean_object* v_res_762_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1();
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArithBang(lean_object* v_x_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_772_ = ((lean_object*)(l_Lean_Fmt_fmtSimpArithBang___closed__1));
lean_inc(v_x_769_);
v___x_773_ = l_Lean_Syntax_isOfKind(v_x_769_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; 
lean_dec(v_x_769_);
v___x_774_ = l_Lean_Fmt_Error_partialFormatter;
v___x_775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_775_, 0, v___x_774_);
lean_ctor_set(v___x_775_, 1, v_a_771_);
return v___x_775_;
}
else
{
lean_object* v___x_776_; lean_object* v_cfg_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_776_ = lean_unsigned_to_nat(1u);
v_cfg_777_ = l_Lean_Syntax_getArg(v_x_769_, v___x_776_);
v___x_778_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_777_);
v___x_779_ = l_Lean_Syntax_isOfKind(v_cfg_777_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; lean_object* v___x_781_; 
lean_dec(v_cfg_777_);
lean_dec(v_x_769_);
v___x_780_ = l_Lean_Fmt_Error_partialFormatter;
v___x_781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
lean_ctor_set(v___x_781_, 1, v_a_771_);
return v___x_781_;
}
else
{
lean_object* v___x_782_; lean_object* v_tk_783_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v_loc_x3f_790_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v_lbTk_x3f_809_; lean_object* v_args_x3f_810_; lean_object* v_rbTk_x3f_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___x_827_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v_only_x3f_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v_disch_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v_tk_783_ = l_Lean_Syntax_getArg(v_x_769_, v___x_782_);
v___x_827_ = lean_unsigned_to_nat(2u);
v___x_861_ = l_Lean_Syntax_getArg(v_x_769_, v___x_827_);
v___x_862_ = l_Lean_Syntax_isNone(v___x_861_);
if (v___x_862_ == 0)
{
uint8_t v___x_863_; 
lean_inc(v___x_861_);
v___x_863_ = l_Lean_Syntax_matchesNull(v___x_861_, v___x_776_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; lean_object* v___x_865_; 
lean_dec(v___x_861_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
lean_dec(v_x_769_);
v___x_864_ = l_Lean_Fmt_Error_partialFormatter;
v___x_865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v_a_771_);
return v___x_865_;
}
else
{
lean_object* v_disch_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v_disch_866_ = l_Lean_Syntax_getArg(v___x_861_, v___x_782_);
lean_dec(v___x_861_);
v___x_867_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_866_);
v___x_868_ = l_Lean_Syntax_isOfKind(v_disch_866_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; 
lean_dec(v_disch_866_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
lean_dec(v_x_769_);
v___x_869_ = l_Lean_Fmt_Error_partialFormatter;
v___x_870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_870_, 0, v___x_869_);
lean_ctor_set(v___x_870_, 1, v_a_771_);
return v___x_870_;
}
else
{
lean_object* v___x_871_; 
v___x_871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_871_, 0, v_disch_866_);
v_disch_849_ = v___x_871_;
v___y_850_ = v_a_770_;
v___y_851_ = v_a_771_;
goto v___jp_848_;
}
}
}
else
{
lean_object* v___x_872_; 
lean_dec(v___x_861_);
v___x_872_ = lean_box(0);
v_disch_849_ = v___x_872_;
v___y_850_ = v_a_770_;
v___y_851_ = v_a_771_;
goto v___jp_848_;
}
v___jp_784_:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = lean_mk_empty_array_with_capacity(v___x_776_);
v___x_794_ = lean_array_push(v___x_793_, v_tk_783_);
if (!lean_is_scalar(v___y_788_))
{
lean_object* v_val_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_805_; 
v_val_797_ = lean_ctor_get(v___y_788_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v___y_788_);
if (v_isSharedCheck_805_ == 0)
{
v___x_799_ = v___y_788_;
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_val_797_);
lean_dec(v___y_788_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_802_; 
if (v_isShared_800_ == 0)
{
v___x_802_ = v___x_799_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_val_797_);
v___x_802_ = v_reuseFailAlloc_804_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_803_; 
v___x_803_ = l_Lean_Fmt_fmtSimpLike(v___x_794_, v_cfg_777_, v___y_787_, v___y_785_, v___y_786_, v___x_802_, v___y_789_, v_loc_x3f_790_, v___y_791_, v___y_792_);
return v___x_803_;
}
}
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = lean_box(0);
v___x_796_ = l_Lean_Fmt_fmtSimpLike(v___x_794_, v_cfg_777_, v___y_787_, v___y_785_, v___y_786_, v___x_795_, v___y_789_, v_loc_x3f_790_, v___y_791_, v___y_792_);
return v___x_796_;
}
}
v___jp_806_:
{
lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_814_ = lean_unsigned_to_nat(5u);
v___x_815_ = l_Lean_Syntax_getArg(v_x_769_, v___x_814_);
lean_dec(v_x_769_);
v___x_816_ = l_Lean_Syntax_isNone(v___x_815_);
if (v___x_816_ == 0)
{
uint8_t v___x_817_; 
lean_inc(v___x_815_);
v___x_817_ = l_Lean_Syntax_matchesNull(v___x_815_, v___x_776_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; 
lean_dec(v___x_815_);
lean_dec(v_rbTk_x3f_811_);
lean_dec(v_args_x3f_810_);
lean_dec(v_lbTk_x3f_809_);
lean_dec(v___y_808_);
lean_dec(v___y_807_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
v___x_818_ = l_Lean_Fmt_Error_partialFormatter;
v___x_819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___y_813_);
return v___x_819_;
}
else
{
lean_object* v_loc_x3f_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v_loc_x3f_820_ = l_Lean_Syntax_getArg(v___x_815_, v___x_782_);
lean_dec(v___x_815_);
v___x_821_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__9));
lean_inc(v_loc_x3f_820_);
v___x_822_ = l_Lean_Syntax_isOfKind(v_loc_x3f_820_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v_loc_x3f_820_);
lean_dec(v_rbTk_x3f_811_);
lean_dec(v_args_x3f_810_);
lean_dec(v_lbTk_x3f_809_);
lean_dec(v___y_808_);
lean_dec(v___y_807_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
v___x_823_ = l_Lean_Fmt_Error_partialFormatter;
v___x_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___y_813_);
return v___x_824_;
}
else
{
lean_object* v___x_825_; 
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v_loc_x3f_820_);
v___y_785_ = v___y_807_;
v___y_786_ = v_lbTk_x3f_809_;
v___y_787_ = v___y_808_;
v___y_788_ = v_args_x3f_810_;
v___y_789_ = v_rbTk_x3f_811_;
v_loc_x3f_790_ = v___x_825_;
v___y_791_ = v___y_812_;
v___y_792_ = v___y_813_;
goto v___jp_784_;
}
}
}
else
{
lean_object* v___x_826_; 
lean_dec(v___x_815_);
v___x_826_ = lean_box(0);
v___y_785_ = v___y_807_;
v___y_786_ = v_lbTk_x3f_809_;
v___y_787_ = v___y_808_;
v___y_788_ = v_args_x3f_810_;
v___y_789_ = v_rbTk_x3f_811_;
v_loc_x3f_790_ = v___x_826_;
v___y_791_ = v___y_812_;
v___y_792_ = v___y_813_;
goto v___jp_784_;
}
}
v___jp_828_:
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_834_ = lean_unsigned_to_nat(4u);
v___x_835_ = l_Lean_Syntax_getArg(v_x_769_, v___x_834_);
v___x_836_ = l_Lean_Syntax_isNone(v___x_835_);
if (v___x_836_ == 0)
{
uint8_t v___x_837_; 
lean_inc(v___x_835_);
v___x_837_ = l_Lean_Syntax_matchesNull(v___x_835_, v___y_829_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; lean_object* v___x_839_; 
lean_dec(v___x_835_);
lean_dec(v_only_x3f_831_);
lean_dec(v___y_830_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
lean_dec(v_x_769_);
v___x_838_ = l_Lean_Fmt_Error_partialFormatter;
v___x_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v___y_833_);
return v___x_839_;
}
else
{
lean_object* v_lbTk_x3f_840_; lean_object* v___x_841_; lean_object* v_rbTk_x3f_842_; lean_object* v_args_x3f_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v_lbTk_x3f_840_ = l_Lean_Syntax_getArg(v___x_835_, v___x_782_);
v___x_841_ = l_Lean_Syntax_getArg(v___x_835_, v___x_776_);
v_rbTk_x3f_842_ = l_Lean_Syntax_getArg(v___x_835_, v___x_827_);
lean_dec(v___x_835_);
v_args_x3f_843_ = l_Lean_Syntax_getArgs(v___x_841_);
lean_dec(v___x_841_);
v___x_844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_844_, 0, v_lbTk_x3f_840_);
v___x_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_845_, 0, v_args_x3f_843_);
v___x_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_846_, 0, v_rbTk_x3f_842_);
v___y_807_ = v_only_x3f_831_;
v___y_808_ = v___y_830_;
v_lbTk_x3f_809_ = v___x_844_;
v_args_x3f_810_ = v___x_845_;
v_rbTk_x3f_811_ = v___x_846_;
v___y_812_ = v___y_832_;
v___y_813_ = v___y_833_;
goto v___jp_806_;
}
}
else
{
lean_object* v___x_847_; 
lean_dec(v___x_835_);
v___x_847_ = lean_box(0);
v___y_807_ = v_only_x3f_831_;
v___y_808_ = v___y_830_;
v_lbTk_x3f_809_ = v___x_847_;
v_args_x3f_810_ = v___x_847_;
v_rbTk_x3f_811_ = v___x_847_;
v___y_812_ = v___y_832_;
v___y_813_ = v___y_833_;
goto v___jp_806_;
}
}
v___jp_848_:
{
lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(3u);
v___x_853_ = l_Lean_Syntax_getArg(v_x_769_, v___x_852_);
v___x_854_ = l_Lean_Syntax_isNone(v___x_853_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
lean_inc(v___x_853_);
v___x_855_ = l_Lean_Syntax_matchesNull(v___x_853_, v___x_776_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v___x_853_);
lean_dec(v_disch_849_);
lean_dec(v_tk_783_);
lean_dec(v_cfg_777_);
lean_dec(v_x_769_);
v___x_856_ = l_Lean_Fmt_Error_partialFormatter;
v___x_857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
lean_ctor_set(v___x_857_, 1, v___y_851_);
return v___x_857_;
}
else
{
lean_object* v_only_x3f_858_; lean_object* v___x_859_; 
v_only_x3f_858_ = l_Lean_Syntax_getArg(v___x_853_, v___x_782_);
lean_dec(v___x_853_);
v___x_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_859_, 0, v_only_x3f_858_);
v___y_829_ = v___x_852_;
v___y_830_ = v_disch_849_;
v_only_x3f_831_ = v___x_859_;
v___y_832_ = v___y_850_;
v___y_833_ = v___y_851_;
goto v___jp_828_;
}
}
else
{
lean_object* v___x_860_; 
lean_dec(v___x_853_);
v___x_860_ = lean_box(0);
v___y_829_ = v___x_852_;
v___y_830_ = v_disch_849_;
v_only_x3f_831_ = v___x_860_;
v___y_832_ = v___y_850_;
v___y_833_ = v___y_851_;
goto v___jp_828_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpArithBang___boxed(lean_object* v_x_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Lean_Fmt_fmtSimpArithBang(v_x_873_, v_a_874_, v_a_875_);
lean_dec_ref(v_a_874_);
return v_res_876_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1(){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_883_ = l_Lean_Fmt_fmtAttribute;
v___x_884_ = ((lean_object*)(l_Lean_Fmt_fmtSimpArithBang___closed__1));
v___x_885_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___closed__1));
v___x_886_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpArithBang___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_883_, v___x_884_, v___x_885_, v___x_886_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___boxed(lean_object* v_a_889_){
_start:
{
lean_object* v_res_890_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1();
v_res_890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_890_, 0, _res.v0);
}
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold(lean_object* v_x_897_, lean_object* v_a_898_, lean_object* v_a_899_){
_start:
{
lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_900_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1));
lean_inc(v_x_897_);
v___x_901_ = l_Lean_Syntax_isOfKind(v_x_897_, v___x_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___x_903_; 
lean_dec(v_x_897_);
v___x_902_ = l_Lean_Fmt_Error_partialFormatter;
v___x_903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v_a_899_);
return v___x_903_;
}
else
{
lean_object* v___x_904_; lean_object* v_cfg_905_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_904_ = lean_unsigned_to_nat(1u);
v_cfg_905_ = l_Lean_Syntax_getArg(v_x_897_, v___x_904_);
v___x_917_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_905_);
v___x_918_ = l_Lean_Syntax_isOfKind(v_cfg_905_, v___x_917_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; 
lean_dec(v_cfg_905_);
lean_dec(v_x_897_);
v___x_919_ = l_Lean_Fmt_Error_partialFormatter;
v___x_920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v_a_899_);
return v___x_920_;
}
else
{
lean_object* v___x_921_; lean_object* v_tk_922_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v_lbTk_x3f_926_; lean_object* v_args_x3f_927_; lean_object* v_rbTk_x3f_928_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___x_942_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v_only_x3f_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v_disch_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_921_ = lean_unsigned_to_nat(0u);
v_tk_922_ = l_Lean_Syntax_getArg(v_x_897_, v___x_921_);
v___x_942_ = lean_unsigned_to_nat(2u);
v___x_976_ = l_Lean_Syntax_getArg(v_x_897_, v___x_942_);
v___x_977_ = l_Lean_Syntax_isNone(v___x_976_);
if (v___x_977_ == 0)
{
uint8_t v___x_978_; 
lean_inc(v___x_976_);
v___x_978_ = l_Lean_Syntax_matchesNull(v___x_976_, v___x_904_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; 
lean_dec(v___x_976_);
lean_dec(v_tk_922_);
lean_dec(v_cfg_905_);
lean_dec(v_x_897_);
v___x_979_ = l_Lean_Fmt_Error_partialFormatter;
v___x_980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v_a_899_);
return v___x_980_;
}
else
{
lean_object* v_disch_981_; lean_object* v___x_982_; uint8_t v___x_983_; 
v_disch_981_ = l_Lean_Syntax_getArg(v___x_976_, v___x_921_);
lean_dec(v___x_976_);
v___x_982_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_981_);
v___x_983_ = l_Lean_Syntax_isOfKind(v_disch_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___x_985_; 
lean_dec(v_disch_981_);
lean_dec(v_tk_922_);
lean_dec(v_cfg_905_);
lean_dec(v_x_897_);
v___x_984_ = l_Lean_Fmt_Error_partialFormatter;
v___x_985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_985_, 0, v___x_984_);
lean_ctor_set(v___x_985_, 1, v_a_899_);
return v___x_985_;
}
else
{
lean_object* v___x_986_; 
v___x_986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_986_, 0, v_disch_981_);
v_disch_964_ = v___x_986_;
v___y_965_ = v_a_898_;
v___y_966_ = v_a_899_;
goto v___jp_963_;
}
}
}
else
{
lean_object* v___x_987_; 
lean_dec(v___x_976_);
v___x_987_ = lean_box(0);
v_disch_964_ = v___x_987_;
v___y_965_ = v_a_898_;
v___y_966_ = v_a_899_;
goto v___jp_963_;
}
v___jp_923_:
{
lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_931_ = lean_mk_empty_array_with_capacity(v___x_904_);
v___x_932_ = lean_array_push(v___x_931_, v_tk_922_);
if (!lean_is_scalar(v_args_x3f_927_))
{
lean_object* v_val_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_941_; 
v_val_934_ = lean_ctor_get(v_args_x3f_927_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v_args_x3f_927_);
if (v_isSharedCheck_941_ == 0)
{
v___x_936_ = v_args_x3f_927_;
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_val_934_);
lean_dec(v_args_x3f_927_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_939_; 
if (v_isShared_937_ == 0)
{
v___x_939_ = v___x_936_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_val_934_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
v___y_907_ = v_rbTk_x3f_928_;
v___y_908_ = v___y_930_;
v___y_909_ = v___y_924_;
v___y_910_ = v___y_925_;
v___y_911_ = v_lbTk_x3f_926_;
v___y_912_ = v___y_929_;
v___y_913_ = v___x_932_;
v___y_914_ = v___x_939_;
goto v___jp_906_;
}
}
}
else
{
lean_object* v___x_933_; 
v___x_933_ = lean_box(0);
v___y_907_ = v_rbTk_x3f_928_;
v___y_908_ = v___y_930_;
v___y_909_ = v___y_924_;
v___y_910_ = v___y_925_;
v___y_911_ = v_lbTk_x3f_926_;
v___y_912_ = v___y_929_;
v___y_913_ = v___x_932_;
v___y_914_ = v___x_933_;
goto v___jp_906_;
}
}
v___jp_943_:
{
lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_949_ = lean_unsigned_to_nat(4u);
v___x_950_ = l_Lean_Syntax_getArg(v_x_897_, v___x_949_);
lean_dec(v_x_897_);
v___x_951_ = l_Lean_Syntax_isNone(v___x_950_);
if (v___x_951_ == 0)
{
uint8_t v___x_952_; 
lean_inc(v___x_950_);
v___x_952_ = l_Lean_Syntax_matchesNull(v___x_950_, v___y_944_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; 
lean_dec(v___x_950_);
lean_dec(v_only_x3f_946_);
lean_dec(v___y_945_);
lean_dec(v_tk_922_);
lean_dec(v_cfg_905_);
v___x_953_ = l_Lean_Fmt_Error_partialFormatter;
v___x_954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
lean_ctor_set(v___x_954_, 1, v___y_948_);
return v___x_954_;
}
else
{
lean_object* v_lbTk_x3f_955_; lean_object* v___x_956_; lean_object* v_rbTk_x3f_957_; lean_object* v_args_x3f_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v_lbTk_x3f_955_ = l_Lean_Syntax_getArg(v___x_950_, v___x_921_);
v___x_956_ = l_Lean_Syntax_getArg(v___x_950_, v___x_904_);
v_rbTk_x3f_957_ = l_Lean_Syntax_getArg(v___x_950_, v___x_942_);
lean_dec(v___x_950_);
v_args_x3f_958_ = l_Lean_Syntax_getArgs(v___x_956_);
lean_dec(v___x_956_);
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v_lbTk_x3f_955_);
v___x_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_960_, 0, v_args_x3f_958_);
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v_rbTk_x3f_957_);
v___y_924_ = v___y_945_;
v___y_925_ = v_only_x3f_946_;
v_lbTk_x3f_926_ = v___x_959_;
v_args_x3f_927_ = v___x_960_;
v_rbTk_x3f_928_ = v___x_961_;
v___y_929_ = v___y_947_;
v___y_930_ = v___y_948_;
goto v___jp_923_;
}
}
else
{
lean_object* v___x_962_; 
lean_dec(v___x_950_);
v___x_962_ = lean_box(0);
v___y_924_ = v___y_945_;
v___y_925_ = v_only_x3f_946_;
v_lbTk_x3f_926_ = v___x_962_;
v_args_x3f_927_ = v___x_962_;
v_rbTk_x3f_928_ = v___x_962_;
v___y_929_ = v___y_947_;
v___y_930_ = v___y_948_;
goto v___jp_923_;
}
}
v___jp_963_:
{
lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_967_ = lean_unsigned_to_nat(3u);
v___x_968_ = l_Lean_Syntax_getArg(v_x_897_, v___x_967_);
v___x_969_ = l_Lean_Syntax_isNone(v___x_968_);
if (v___x_969_ == 0)
{
uint8_t v___x_970_; 
lean_inc(v___x_968_);
v___x_970_ = l_Lean_Syntax_matchesNull(v___x_968_, v___x_904_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec(v___x_968_);
lean_dec(v_disch_964_);
lean_dec(v_tk_922_);
lean_dec(v_cfg_905_);
lean_dec(v_x_897_);
v___x_971_ = l_Lean_Fmt_Error_partialFormatter;
v___x_972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
lean_ctor_set(v___x_972_, 1, v___y_966_);
return v___x_972_;
}
else
{
lean_object* v_only_x3f_973_; lean_object* v___x_974_; 
v_only_x3f_973_ = l_Lean_Syntax_getArg(v___x_968_, v___x_921_);
lean_dec(v___x_968_);
v___x_974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_974_, 0, v_only_x3f_973_);
v___y_944_ = v___x_967_;
v___y_945_ = v_disch_964_;
v_only_x3f_946_ = v___x_974_;
v___y_947_ = v___y_965_;
v___y_948_ = v___y_966_;
goto v___jp_943_;
}
}
else
{
lean_object* v___x_975_; 
lean_dec(v___x_968_);
v___x_975_ = lean_box(0);
v___y_944_ = v___x_967_;
v___y_945_ = v_disch_964_;
v_only_x3f_946_ = v___x_975_;
v___y_947_ = v___y_965_;
v___y_948_ = v___y_966_;
goto v___jp_943_;
}
}
}
v___jp_906_:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = lean_box(0);
v___x_916_ = l_Lean_Fmt_fmtSimpLike(v___y_913_, v_cfg_905_, v___y_909_, v___y_910_, v___y_911_, v___y_914_, v___y_907_, v___x_915_, v___y_912_, v___y_908_);
return v___x_916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllAutoUnfold___boxed(lean_object* v_x_988_, lean_object* v_a_989_, lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l_Lean_Fmt_fmtSimpAllAutoUnfold(v_x_988_, v_a_989_, v_a_990_);
lean_dec_ref(v_a_989_);
return v_res_991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1(){
_start:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_998_ = l_Lean_Fmt_fmtAttribute;
v___x_999_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllAutoUnfold___closed__1));
v___x_1000_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___closed__1));
v___x_1001_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpAllAutoUnfold___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_998_, v___x_999_, v___x_1000_, v___x_1001_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___boxed(lean_object* v_a_1004_){
_start:
{
lean_object* v_res_1005_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1();
v_res_1005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1005_, 0, _res.v0);
}
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArith(lean_object* v_x_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1015_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllArith___closed__1));
lean_inc(v_x_1012_);
v___x_1016_ = l_Lean_Syntax_isOfKind(v_x_1012_, v___x_1015_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
lean_dec(v_x_1012_);
v___x_1017_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
lean_ctor_set(v___x_1018_, 1, v_a_1014_);
return v___x_1018_;
}
else
{
lean_object* v___x_1019_; lean_object* v_cfg_1020_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v___x_1019_ = lean_unsigned_to_nat(1u);
v_cfg_1020_ = l_Lean_Syntax_getArg(v_x_1012_, v___x_1019_);
v___x_1032_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_1020_);
v___x_1033_ = l_Lean_Syntax_isOfKind(v_cfg_1020_, v___x_1032_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_dec(v_cfg_1020_);
lean_dec(v_x_1012_);
v___x_1034_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_ctor_set(v___x_1035_, 1, v_a_1014_);
return v___x_1035_;
}
else
{
lean_object* v___x_1036_; lean_object* v_tk_1037_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v_lbTk_x3f_1041_; lean_object* v_args_x3f_1042_; lean_object* v_rbTk_x3f_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___x_1057_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v_only_x3f_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v_disch_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v___x_1036_ = lean_unsigned_to_nat(0u);
v_tk_1037_ = l_Lean_Syntax_getArg(v_x_1012_, v___x_1036_);
v___x_1057_ = lean_unsigned_to_nat(2u);
v___x_1091_ = l_Lean_Syntax_getArg(v_x_1012_, v___x_1057_);
v___x_1092_ = l_Lean_Syntax_isNone(v___x_1091_);
if (v___x_1092_ == 0)
{
uint8_t v___x_1093_; 
lean_inc(v___x_1091_);
v___x_1093_ = l_Lean_Syntax_matchesNull(v___x_1091_, v___x_1019_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
lean_dec(v___x_1091_);
lean_dec(v_tk_1037_);
lean_dec(v_cfg_1020_);
lean_dec(v_x_1012_);
v___x_1094_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1095_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
lean_ctor_set(v___x_1095_, 1, v_a_1014_);
return v___x_1095_;
}
else
{
lean_object* v_disch_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; 
v_disch_1096_ = l_Lean_Syntax_getArg(v___x_1091_, v___x_1036_);
lean_dec(v___x_1091_);
v___x_1097_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_1096_);
v___x_1098_ = l_Lean_Syntax_isOfKind(v_disch_1096_, v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
lean_dec(v_disch_1096_);
lean_dec(v_tk_1037_);
lean_dec(v_cfg_1020_);
lean_dec(v_x_1012_);
v___x_1099_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
lean_ctor_set(v___x_1100_, 1, v_a_1014_);
return v___x_1100_;
}
else
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1101_, 0, v_disch_1096_);
v_disch_1079_ = v___x_1101_;
v___y_1080_ = v_a_1013_;
v___y_1081_ = v_a_1014_;
goto v___jp_1078_;
}
}
}
else
{
lean_object* v___x_1102_; 
lean_dec(v___x_1091_);
v___x_1102_ = lean_box(0);
v_disch_1079_ = v___x_1102_;
v___y_1080_ = v_a_1013_;
v___y_1081_ = v_a_1014_;
goto v___jp_1078_;
}
v___jp_1038_:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = lean_mk_empty_array_with_capacity(v___x_1019_);
v___x_1047_ = lean_array_push(v___x_1046_, v_tk_1037_);
if (!lean_is_scalar(v_args_x3f_1042_))
{
lean_object* v_val_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1056_; 
v_val_1049_ = lean_ctor_get(v_args_x3f_1042_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_args_x3f_1042_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1051_ = v_args_x3f_1042_;
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_val_1049_);
lean_dec(v_args_x3f_1042_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; 
if (v_isShared_1052_ == 0)
{
v___x_1054_ = v___x_1051_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_val_1049_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
v___y_1022_ = v_lbTk_x3f_1041_;
v___y_1023_ = v___y_1039_;
v___y_1024_ = v___x_1047_;
v___y_1025_ = v___y_1044_;
v___y_1026_ = v___y_1040_;
v___y_1027_ = v_rbTk_x3f_1043_;
v___y_1028_ = v___y_1045_;
v___y_1029_ = v___x_1054_;
goto v___jp_1021_;
}
}
}
else
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_box(0);
v___y_1022_ = v_lbTk_x3f_1041_;
v___y_1023_ = v___y_1039_;
v___y_1024_ = v___x_1047_;
v___y_1025_ = v___y_1044_;
v___y_1026_ = v___y_1040_;
v___y_1027_ = v_rbTk_x3f_1043_;
v___y_1028_ = v___y_1045_;
v___y_1029_ = v___x_1048_;
goto v___jp_1021_;
}
}
v___jp_1058_:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v___x_1064_ = lean_unsigned_to_nat(4u);
v___x_1065_ = l_Lean_Syntax_getArg(v_x_1012_, v___x_1064_);
lean_dec(v_x_1012_);
v___x_1066_ = l_Lean_Syntax_isNone(v___x_1065_);
if (v___x_1066_ == 0)
{
uint8_t v___x_1067_; 
lean_inc(v___x_1065_);
v___x_1067_ = l_Lean_Syntax_matchesNull(v___x_1065_, v___y_1060_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
lean_dec(v___x_1065_);
lean_dec(v_only_x3f_1061_);
lean_dec(v___y_1059_);
lean_dec(v_tk_1037_);
lean_dec(v_cfg_1020_);
v___x_1068_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1068_);
lean_ctor_set(v___x_1069_, 1, v___y_1063_);
return v___x_1069_;
}
else
{
lean_object* v_lbTk_x3f_1070_; lean_object* v___x_1071_; lean_object* v_rbTk_x3f_1072_; lean_object* v_args_x3f_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_lbTk_x3f_1070_ = l_Lean_Syntax_getArg(v___x_1065_, v___x_1036_);
v___x_1071_ = l_Lean_Syntax_getArg(v___x_1065_, v___x_1019_);
v_rbTk_x3f_1072_ = l_Lean_Syntax_getArg(v___x_1065_, v___x_1057_);
lean_dec(v___x_1065_);
v_args_x3f_1073_ = l_Lean_Syntax_getArgs(v___x_1071_);
lean_dec(v___x_1071_);
v___x_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1074_, 0, v_lbTk_x3f_1070_);
v___x_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1075_, 0, v_args_x3f_1073_);
v___x_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1076_, 0, v_rbTk_x3f_1072_);
v___y_1039_ = v_only_x3f_1061_;
v___y_1040_ = v___y_1059_;
v_lbTk_x3f_1041_ = v___x_1074_;
v_args_x3f_1042_ = v___x_1075_;
v_rbTk_x3f_1043_ = v___x_1076_;
v___y_1044_ = v___y_1062_;
v___y_1045_ = v___y_1063_;
goto v___jp_1038_;
}
}
else
{
lean_object* v___x_1077_; 
lean_dec(v___x_1065_);
v___x_1077_ = lean_box(0);
v___y_1039_ = v_only_x3f_1061_;
v___y_1040_ = v___y_1059_;
v_lbTk_x3f_1041_ = v___x_1077_;
v_args_x3f_1042_ = v___x_1077_;
v_rbTk_x3f_1043_ = v___x_1077_;
v___y_1044_ = v___y_1062_;
v___y_1045_ = v___y_1063_;
goto v___jp_1038_;
}
}
v___jp_1078_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1082_ = lean_unsigned_to_nat(3u);
v___x_1083_ = l_Lean_Syntax_getArg(v_x_1012_, v___x_1082_);
v___x_1084_ = l_Lean_Syntax_isNone(v___x_1083_);
if (v___x_1084_ == 0)
{
uint8_t v___x_1085_; 
lean_inc(v___x_1083_);
v___x_1085_ = l_Lean_Syntax_matchesNull(v___x_1083_, v___x_1019_);
if (v___x_1085_ == 0)
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
lean_dec(v___x_1083_);
lean_dec(v_disch_1079_);
lean_dec(v_tk_1037_);
lean_dec(v_cfg_1020_);
lean_dec(v_x_1012_);
v___x_1086_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
lean_ctor_set(v___x_1087_, 1, v___y_1081_);
return v___x_1087_;
}
else
{
lean_object* v_only_x3f_1088_; lean_object* v___x_1089_; 
v_only_x3f_1088_ = l_Lean_Syntax_getArg(v___x_1083_, v___x_1036_);
lean_dec(v___x_1083_);
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v_only_x3f_1088_);
v___y_1059_ = v_disch_1079_;
v___y_1060_ = v___x_1082_;
v_only_x3f_1061_ = v___x_1089_;
v___y_1062_ = v___y_1080_;
v___y_1063_ = v___y_1081_;
goto v___jp_1058_;
}
}
else
{
lean_object* v___x_1090_; 
lean_dec(v___x_1083_);
v___x_1090_ = lean_box(0);
v___y_1059_ = v_disch_1079_;
v___y_1060_ = v___x_1082_;
v_only_x3f_1061_ = v___x_1090_;
v___y_1062_ = v___y_1080_;
v___y_1063_ = v___y_1081_;
goto v___jp_1058_;
}
}
}
v___jp_1021_:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1030_ = lean_box(0);
v___x_1031_ = l_Lean_Fmt_fmtSimpLike(v___y_1024_, v_cfg_1020_, v___y_1026_, v___y_1023_, v___y_1022_, v___y_1029_, v___y_1027_, v___x_1030_, v___y_1025_, v___y_1028_);
return v___x_1031_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArith___boxed(lean_object* v_x_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_Lean_Fmt_fmtSimpAllArith(v_x_1103_, v_a_1104_, v_a_1105_);
lean_dec_ref(v_a_1104_);
return v_res_1106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1(){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1113_ = l_Lean_Fmt_fmtAttribute;
v___x_1114_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllArith___closed__1));
v___x_1115_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___closed__1));
v___x_1116_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpAllArith___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1113_, v___x_1114_, v___x_1115_, v___x_1116_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___boxed(lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1();
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArithBang(lean_object* v_x_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_){
_start:
{
lean_object* v___x_1130_; uint8_t v___x_1131_; 
v___x_1130_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllArithBang___closed__1));
lean_inc(v_x_1127_);
v___x_1131_ = l_Lean_Syntax_isOfKind(v_x_1127_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
lean_dec(v_x_1127_);
v___x_1132_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
lean_ctor_set(v___x_1133_, 1, v_a_1129_);
return v___x_1133_;
}
else
{
lean_object* v___x_1134_; lean_object* v_cfg_1135_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1144_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1134_ = lean_unsigned_to_nat(1u);
v_cfg_1135_ = l_Lean_Syntax_getArg(v_x_1127_, v___x_1134_);
v___x_1147_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_1135_);
v___x_1148_ = l_Lean_Syntax_isOfKind(v_cfg_1135_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
lean_dec(v_cfg_1135_);
lean_dec(v_x_1127_);
v___x_1149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
lean_ctor_set(v___x_1150_, 1, v_a_1129_);
return v___x_1150_;
}
else
{
lean_object* v___x_1151_; lean_object* v_tk_1152_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v_lbTk_x3f_1156_; lean_object* v_args_x3f_1157_; lean_object* v_rbTk_x3f_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; lean_object* v___x_1172_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v_only_x3f_1176_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v_disch_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___x_1206_; uint8_t v___x_1207_; 
v___x_1151_ = lean_unsigned_to_nat(0u);
v_tk_1152_ = l_Lean_Syntax_getArg(v_x_1127_, v___x_1151_);
v___x_1172_ = lean_unsigned_to_nat(2u);
v___x_1206_ = l_Lean_Syntax_getArg(v_x_1127_, v___x_1172_);
v___x_1207_ = l_Lean_Syntax_isNone(v___x_1206_);
if (v___x_1207_ == 0)
{
uint8_t v___x_1208_; 
lean_inc(v___x_1206_);
v___x_1208_ = l_Lean_Syntax_matchesNull(v___x_1206_, v___x_1134_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_dec(v___x_1206_);
lean_dec(v_tk_1152_);
lean_dec(v_cfg_1135_);
lean_dec(v_x_1127_);
v___x_1209_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
lean_ctor_set(v___x_1210_, 1, v_a_1129_);
return v___x_1210_;
}
else
{
lean_object* v_disch_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v_disch_1211_ = l_Lean_Syntax_getArg(v___x_1206_, v___x_1151_);
lean_dec(v___x_1206_);
v___x_1212_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_1211_);
v___x_1213_ = l_Lean_Syntax_isOfKind(v_disch_1211_, v___x_1212_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_dec(v_disch_1211_);
lean_dec(v_tk_1152_);
lean_dec(v_cfg_1135_);
lean_dec(v_x_1127_);
v___x_1214_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v_a_1129_);
return v___x_1215_;
}
else
{
lean_object* v___x_1216_; 
v___x_1216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1216_, 0, v_disch_1211_);
v_disch_1194_ = v___x_1216_;
v___y_1195_ = v_a_1128_;
v___y_1196_ = v_a_1129_;
goto v___jp_1193_;
}
}
}
else
{
lean_object* v___x_1217_; 
lean_dec(v___x_1206_);
v___x_1217_ = lean_box(0);
v_disch_1194_ = v___x_1217_;
v___y_1195_ = v_a_1128_;
v___y_1196_ = v_a_1129_;
goto v___jp_1193_;
}
v___jp_1153_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1161_ = lean_mk_empty_array_with_capacity(v___x_1134_);
v___x_1162_ = lean_array_push(v___x_1161_, v_tk_1152_);
if (!lean_is_scalar(v_args_x3f_1157_))
{
lean_object* v_val_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
v_val_1164_ = lean_ctor_get(v_args_x3f_1157_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v_args_x3f_1157_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v_args_x3f_1157_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_val_1164_);
lean_dec(v_args_x3f_1157_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_val_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
v___y_1137_ = v_lbTk_x3f_1156_;
v___y_1138_ = v___y_1159_;
v___y_1139_ = v___y_1154_;
v___y_1140_ = v___y_1155_;
v___y_1141_ = v___y_1160_;
v___y_1142_ = v_rbTk_x3f_1158_;
v___y_1143_ = v___x_1162_;
v___y_1144_ = v___x_1169_;
goto v___jp_1136_;
}
}
}
else
{
lean_object* v___x_1163_; 
v___x_1163_ = lean_box(0);
v___y_1137_ = v_lbTk_x3f_1156_;
v___y_1138_ = v___y_1159_;
v___y_1139_ = v___y_1154_;
v___y_1140_ = v___y_1155_;
v___y_1141_ = v___y_1160_;
v___y_1142_ = v_rbTk_x3f_1158_;
v___y_1143_ = v___x_1162_;
v___y_1144_ = v___x_1163_;
goto v___jp_1136_;
}
}
v___jp_1173_:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; 
v___x_1179_ = lean_unsigned_to_nat(4u);
v___x_1180_ = l_Lean_Syntax_getArg(v_x_1127_, v___x_1179_);
lean_dec(v_x_1127_);
v___x_1181_ = l_Lean_Syntax_isNone(v___x_1180_);
if (v___x_1181_ == 0)
{
uint8_t v___x_1182_; 
lean_inc(v___x_1180_);
v___x_1182_ = l_Lean_Syntax_matchesNull(v___x_1180_, v___y_1174_);
if (v___x_1182_ == 0)
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
lean_dec(v___x_1180_);
lean_dec(v_only_x3f_1176_);
lean_dec(v___y_1175_);
lean_dec(v_tk_1152_);
lean_dec(v_cfg_1135_);
v___x_1183_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1183_);
lean_ctor_set(v___x_1184_, 1, v___y_1178_);
return v___x_1184_;
}
else
{
lean_object* v_lbTk_x3f_1185_; lean_object* v___x_1186_; lean_object* v_rbTk_x3f_1187_; lean_object* v_args_x3f_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v_lbTk_x3f_1185_ = l_Lean_Syntax_getArg(v___x_1180_, v___x_1151_);
v___x_1186_ = l_Lean_Syntax_getArg(v___x_1180_, v___x_1134_);
v_rbTk_x3f_1187_ = l_Lean_Syntax_getArg(v___x_1180_, v___x_1172_);
lean_dec(v___x_1180_);
v_args_x3f_1188_ = l_Lean_Syntax_getArgs(v___x_1186_);
lean_dec(v___x_1186_);
v___x_1189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1189_, 0, v_lbTk_x3f_1185_);
v___x_1190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1190_, 0, v_args_x3f_1188_);
v___x_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1191_, 0, v_rbTk_x3f_1187_);
v___y_1154_ = v___y_1175_;
v___y_1155_ = v_only_x3f_1176_;
v_lbTk_x3f_1156_ = v___x_1189_;
v_args_x3f_1157_ = v___x_1190_;
v_rbTk_x3f_1158_ = v___x_1191_;
v___y_1159_ = v___y_1177_;
v___y_1160_ = v___y_1178_;
goto v___jp_1153_;
}
}
else
{
lean_object* v___x_1192_; 
lean_dec(v___x_1180_);
v___x_1192_ = lean_box(0);
v___y_1154_ = v___y_1175_;
v___y_1155_ = v_only_x3f_1176_;
v_lbTk_x3f_1156_ = v___x_1192_;
v_args_x3f_1157_ = v___x_1192_;
v_rbTk_x3f_1158_ = v___x_1192_;
v___y_1159_ = v___y_1177_;
v___y_1160_ = v___y_1178_;
goto v___jp_1153_;
}
}
v___jp_1193_:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v___x_1197_ = lean_unsigned_to_nat(3u);
v___x_1198_ = l_Lean_Syntax_getArg(v_x_1127_, v___x_1197_);
v___x_1199_ = l_Lean_Syntax_isNone(v___x_1198_);
if (v___x_1199_ == 0)
{
uint8_t v___x_1200_; 
lean_inc(v___x_1198_);
v___x_1200_ = l_Lean_Syntax_matchesNull(v___x_1198_, v___x_1134_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
lean_dec(v___x_1198_);
lean_dec(v_disch_1194_);
lean_dec(v_tk_1152_);
lean_dec(v_cfg_1135_);
lean_dec(v_x_1127_);
v___x_1201_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v___y_1196_);
return v___x_1202_;
}
else
{
lean_object* v_only_x3f_1203_; lean_object* v___x_1204_; 
v_only_x3f_1203_ = l_Lean_Syntax_getArg(v___x_1198_, v___x_1151_);
lean_dec(v___x_1198_);
v___x_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1204_, 0, v_only_x3f_1203_);
v___y_1174_ = v___x_1197_;
v___y_1175_ = v_disch_1194_;
v_only_x3f_1176_ = v___x_1204_;
v___y_1177_ = v___y_1195_;
v___y_1178_ = v___y_1196_;
goto v___jp_1173_;
}
}
else
{
lean_object* v___x_1205_; 
lean_dec(v___x_1198_);
v___x_1205_ = lean_box(0);
v___y_1174_ = v___x_1197_;
v___y_1175_ = v_disch_1194_;
v_only_x3f_1176_ = v___x_1205_;
v___y_1177_ = v___y_1195_;
v___y_1178_ = v___y_1196_;
goto v___jp_1173_;
}
}
}
v___jp_1136_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = lean_box(0);
v___x_1146_ = l_Lean_Fmt_fmtSimpLike(v___y_1143_, v_cfg_1135_, v___y_1139_, v___y_1140_, v___y_1137_, v___y_1144_, v___y_1142_, v___x_1145_, v___y_1138_, v___y_1141_);
return v___x_1146_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpAllArithBang___boxed(lean_object* v_x_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l_Lean_Fmt_fmtSimpAllArithBang(v_x_1218_, v_a_1219_, v_a_1220_);
lean_dec_ref(v_a_1219_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1(){
_start:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1228_ = l_Lean_Fmt_fmtAttribute;
v___x_1229_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAllArithBang___closed__1));
v___x_1230_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___closed__1));
v___x_1231_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpAllArithBang___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1228_, v___x_1229_, v___x_1230_, v___x_1231_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___boxed(lean_object* v_a_1234_){
_start:
{
lean_object* v_res_1235_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1();
v_res_1235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1235_, 0, _res.v0);
}
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold(lean_object* v_x_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_){
_start:
{
lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1));
lean_inc(v_x_1242_);
v___x_1246_ = l_Lean_Syntax_isOfKind(v_x_1242_, v___x_1245_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_dec(v_x_1242_);
v___x_1247_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1247_);
lean_ctor_set(v___x_1248_, 1, v_a_1244_);
return v___x_1248_;
}
else
{
lean_object* v___x_1249_; lean_object* v_cfg_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1249_ = lean_unsigned_to_nat(1u);
v_cfg_1250_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1249_);
v___x_1251_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__5));
lean_inc(v_cfg_1250_);
v___x_1252_ = l_Lean_Syntax_isOfKind(v_cfg_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
lean_dec(v_cfg_1250_);
lean_dec(v_x_1242_);
v___x_1253_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1253_);
lean_ctor_set(v___x_1254_, 1, v_a_1244_);
return v___x_1254_;
}
else
{
lean_object* v___x_1255_; lean_object* v_tk_1256_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v_loc_x3f_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v_lbTk_x3f_1282_; lean_object* v_args_x3f_1283_; lean_object* v_rbTk_x3f_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___x_1300_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v_only_x3f_1304_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v_disch_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1255_ = lean_unsigned_to_nat(0u);
v_tk_1256_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1255_);
v___x_1300_ = lean_unsigned_to_nat(2u);
v___x_1334_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1300_);
v___x_1335_ = l_Lean_Syntax_isNone(v___x_1334_);
if (v___x_1335_ == 0)
{
uint8_t v___x_1336_; 
lean_inc(v___x_1334_);
v___x_1336_ = l_Lean_Syntax_matchesNull(v___x_1334_, v___x_1249_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_dec(v___x_1334_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
lean_dec(v_x_1242_);
v___x_1337_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
lean_ctor_set(v___x_1338_, 1, v_a_1244_);
return v___x_1338_;
}
else
{
lean_object* v_disch_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; 
v_disch_1339_ = l_Lean_Syntax_getArg(v___x_1334_, v___x_1255_);
lean_dec(v___x_1334_);
v___x_1340_ = ((lean_object*)(l_Lean_Fmt_fmtSimpAutoUnfold___closed__3));
lean_inc(v_disch_1339_);
v___x_1341_ = l_Lean_Syntax_isOfKind(v_disch_1339_, v___x_1340_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
lean_dec(v_disch_1339_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
lean_dec(v_x_1242_);
v___x_1342_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
lean_ctor_set(v___x_1343_, 1, v_a_1244_);
return v___x_1343_;
}
else
{
lean_object* v___x_1344_; 
v___x_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1344_, 0, v_disch_1339_);
v_disch_1322_ = v___x_1344_;
v___y_1323_ = v_a_1243_;
v___y_1324_ = v_a_1244_;
goto v___jp_1321_;
}
}
}
else
{
lean_object* v___x_1345_; 
lean_dec(v___x_1334_);
v___x_1345_ = lean_box(0);
v_disch_1322_ = v___x_1345_;
v___y_1323_ = v_a_1243_;
v___y_1324_ = v_a_1244_;
goto v___jp_1321_;
}
v___jp_1257_:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1266_ = lean_mk_empty_array_with_capacity(v___x_1249_);
v___x_1267_ = lean_array_push(v___x_1266_, v_tk_1256_);
if (!lean_is_scalar(v___y_1258_))
{
lean_object* v_val_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1278_; 
v_val_1270_ = lean_ctor_get(v___y_1258_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___y_1258_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1272_ = v___y_1258_;
v_isShared_1273_ = v_isSharedCheck_1278_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_val_1270_);
lean_dec(v___y_1258_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1278_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1275_; 
if (v_isShared_1273_ == 0)
{
v___x_1275_ = v___x_1272_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_val_1270_);
v___x_1275_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Lean_Fmt_fmtSimpLike(v___x_1267_, v_cfg_1250_, v___y_1260_, v___y_1261_, v___y_1259_, v___x_1275_, v___y_1262_, v_loc_x3f_1263_, v___y_1264_, v___y_1265_);
return v___x_1276_;
}
}
}
else
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1268_ = lean_box(0);
v___x_1269_ = l_Lean_Fmt_fmtSimpLike(v___x_1267_, v_cfg_1250_, v___y_1260_, v___y_1261_, v___y_1259_, v___x_1268_, v___y_1262_, v_loc_x3f_1263_, v___y_1264_, v___y_1265_);
return v___x_1269_;
}
}
v___jp_1279_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = lean_unsigned_to_nat(5u);
v___x_1288_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1287_);
lean_dec(v_x_1242_);
v___x_1289_ = l_Lean_Syntax_isNone(v___x_1288_);
if (v___x_1289_ == 0)
{
uint8_t v___x_1290_; 
lean_inc(v___x_1288_);
v___x_1290_ = l_Lean_Syntax_matchesNull(v___x_1288_, v___x_1249_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
lean_dec(v___x_1288_);
lean_dec(v_rbTk_x3f_1284_);
lean_dec(v_args_x3f_1283_);
lean_dec(v_lbTk_x3f_1282_);
lean_dec(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
v___x_1291_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
lean_ctor_set(v___x_1292_, 1, v___y_1286_);
return v___x_1292_;
}
else
{
lean_object* v_loc_x3f_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v_loc_x3f_1293_ = l_Lean_Syntax_getArg(v___x_1288_, v___x_1255_);
lean_dec(v___x_1288_);
v___x_1294_ = ((lean_object*)(l_Lean_Fmt_fmtErw___closed__9));
lean_inc(v_loc_x3f_1293_);
v___x_1295_ = l_Lean_Syntax_isOfKind(v_loc_x3f_1293_, v___x_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
lean_dec(v_loc_x3f_1293_);
lean_dec(v_rbTk_x3f_1284_);
lean_dec(v_args_x3f_1283_);
lean_dec(v_lbTk_x3f_1282_);
lean_dec(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
v___x_1296_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set(v___x_1297_, 1, v___y_1286_);
return v___x_1297_;
}
else
{
lean_object* v___x_1298_; 
v___x_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1298_, 0, v_loc_x3f_1293_);
v___y_1258_ = v_args_x3f_1283_;
v___y_1259_ = v_lbTk_x3f_1282_;
v___y_1260_ = v___y_1280_;
v___y_1261_ = v___y_1281_;
v___y_1262_ = v_rbTk_x3f_1284_;
v_loc_x3f_1263_ = v___x_1298_;
v___y_1264_ = v___y_1285_;
v___y_1265_ = v___y_1286_;
goto v___jp_1257_;
}
}
}
else
{
lean_object* v___x_1299_; 
lean_dec(v___x_1288_);
v___x_1299_ = lean_box(0);
v___y_1258_ = v_args_x3f_1283_;
v___y_1259_ = v_lbTk_x3f_1282_;
v___y_1260_ = v___y_1280_;
v___y_1261_ = v___y_1281_;
v___y_1262_ = v_rbTk_x3f_1284_;
v_loc_x3f_1263_ = v___x_1299_;
v___y_1264_ = v___y_1285_;
v___y_1265_ = v___y_1286_;
goto v___jp_1257_;
}
}
v___jp_1301_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; uint8_t v___x_1309_; 
v___x_1307_ = lean_unsigned_to_nat(4u);
v___x_1308_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1307_);
v___x_1309_ = l_Lean_Syntax_isNone(v___x_1308_);
if (v___x_1309_ == 0)
{
uint8_t v___x_1310_; 
lean_inc(v___x_1308_);
v___x_1310_ = l_Lean_Syntax_matchesNull(v___x_1308_, v___y_1302_);
if (v___x_1310_ == 0)
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
lean_dec(v___x_1308_);
lean_dec(v_only_x3f_1304_);
lean_dec(v___y_1303_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
lean_dec(v_x_1242_);
v___x_1311_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1311_);
lean_ctor_set(v___x_1312_, 1, v___y_1306_);
return v___x_1312_;
}
else
{
lean_object* v_lbTk_x3f_1313_; lean_object* v___x_1314_; lean_object* v_rbTk_x3f_1315_; lean_object* v_args_x3f_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_lbTk_x3f_1313_ = l_Lean_Syntax_getArg(v___x_1308_, v___x_1255_);
v___x_1314_ = l_Lean_Syntax_getArg(v___x_1308_, v___x_1249_);
v_rbTk_x3f_1315_ = l_Lean_Syntax_getArg(v___x_1308_, v___x_1300_);
lean_dec(v___x_1308_);
v_args_x3f_1316_ = l_Lean_Syntax_getArgs(v___x_1314_);
lean_dec(v___x_1314_);
v___x_1317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1317_, 0, v_lbTk_x3f_1313_);
v___x_1318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1318_, 0, v_args_x3f_1316_);
v___x_1319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1319_, 0, v_rbTk_x3f_1315_);
v___y_1280_ = v___y_1303_;
v___y_1281_ = v_only_x3f_1304_;
v_lbTk_x3f_1282_ = v___x_1317_;
v_args_x3f_1283_ = v___x_1318_;
v_rbTk_x3f_1284_ = v___x_1319_;
v___y_1285_ = v___y_1305_;
v___y_1286_ = v___y_1306_;
goto v___jp_1279_;
}
}
else
{
lean_object* v___x_1320_; 
lean_dec(v___x_1308_);
v___x_1320_ = lean_box(0);
v___y_1280_ = v___y_1303_;
v___y_1281_ = v_only_x3f_1304_;
v_lbTk_x3f_1282_ = v___x_1320_;
v_args_x3f_1283_ = v___x_1320_;
v_rbTk_x3f_1284_ = v___x_1320_;
v___y_1285_ = v___y_1305_;
v___y_1286_ = v___y_1306_;
goto v___jp_1279_;
}
}
v___jp_1321_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; 
v___x_1325_ = lean_unsigned_to_nat(3u);
v___x_1326_ = l_Lean_Syntax_getArg(v_x_1242_, v___x_1325_);
v___x_1327_ = l_Lean_Syntax_isNone(v___x_1326_);
if (v___x_1327_ == 0)
{
uint8_t v___x_1328_; 
lean_inc(v___x_1326_);
v___x_1328_ = l_Lean_Syntax_matchesNull(v___x_1326_, v___x_1249_);
if (v___x_1328_ == 0)
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
lean_dec(v___x_1326_);
lean_dec(v_disch_1322_);
lean_dec(v_tk_1256_);
lean_dec(v_cfg_1250_);
lean_dec(v_x_1242_);
v___x_1329_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
lean_ctor_set(v___x_1330_, 1, v___y_1324_);
return v___x_1330_;
}
else
{
lean_object* v_only_x3f_1331_; lean_object* v___x_1332_; 
v_only_x3f_1331_ = l_Lean_Syntax_getArg(v___x_1326_, v___x_1255_);
lean_dec(v___x_1326_);
v___x_1332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1332_, 0, v_only_x3f_1331_);
v___y_1302_ = v___x_1325_;
v___y_1303_ = v_disch_1322_;
v_only_x3f_1304_ = v___x_1332_;
v___y_1305_ = v___y_1323_;
v___y_1306_ = v___y_1324_;
goto v___jp_1301_;
}
}
else
{
lean_object* v___x_1333_; 
lean_dec(v___x_1326_);
v___x_1333_ = lean_box(0);
v___y_1302_ = v___x_1325_;
v___y_1303_ = v_disch_1322_;
v_only_x3f_1304_ = v___x_1333_;
v___y_1305_ = v___y_1323_;
v___y_1306_ = v___y_1324_;
goto v___jp_1301_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpAutoUnfold___boxed(lean_object* v_x_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_Fmt_fmtDSimpAutoUnfold(v_x_1346_, v_a_1347_, v_a_1348_);
lean_dec_ref(v_a_1347_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1(){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = l_Lean_Fmt_fmtAttribute;
v___x_1357_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpAutoUnfold___closed__1));
v___x_1358_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___closed__1));
v___x_1359_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimpAutoUnfold___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1356_, v___x_1357_, v___x_1358_, v___x_1359_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___boxed(lean_object* v_a_1362_){
_start:
{
lean_object* v_res_1363_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1();
v_res_1363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1363_, 0, _res.v0);
}
return v_res_1363_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Meta(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrec___regBuiltin_Lean_Fmt_fmtEvalPrec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtEvalPrio___regBuiltin_Lean_Fmt_fmtEvalPrio__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtErw___regBuiltin_Lean_Fmt_fmtErw__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllKind___regBuiltin_Lean_Fmt_fmtSimpAllKind__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDsimpKind___regBuiltin_Lean_Fmt_fmtDsimpKind__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDeclareSimpLikeTactic___regBuiltin_Lean_Fmt_fmtDeclareSimpLikeTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAutoUnfold__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArith___regBuiltin_Lean_Fmt_fmtSimpArith__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpArithBang___regBuiltin_Lean_Fmt_fmtSimpArithBang__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllAutoUnfold___regBuiltin_Lean_Fmt_fmtSimpAllAutoUnfold__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArith___regBuiltin_Lean_Fmt_fmtSimpAllArith__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtSimpAllArithBang___regBuiltin_Lean_Fmt_fmtSimpAllArithBang__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Meta_0__Lean_Fmt_fmtDSimpAutoUnfold___regBuiltin_Lean_Fmt_fmtDSimpAutoUnfold__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Meta(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Meta(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Meta(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Meta(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Meta(builtin);
}
#ifdef __cplusplus
}
#endif
