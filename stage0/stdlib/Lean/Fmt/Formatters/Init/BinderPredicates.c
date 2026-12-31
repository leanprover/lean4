// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.BinderPredicates
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Lean.Parser.Term meta import Init.BinderPredicates import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_quantifierFmtAttribute;
lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSatisfiesBinderPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "termSatisfies_binder_pred%__"};
static const lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__1_value),LEAN_SCALAR_PTR_LITERAL(35, 32, 166, 185, 227, 132, 228, 81)}};
static const lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtSatisfiesBinderPred"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(98, 143, 102, 93, 121, 201, 7, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredPrefix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredGt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "binderPred>_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredGt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredGt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredGt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredGt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredGt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredGt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 244, 246, 184, 111, 78, 213, 47)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredGt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredGt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtBinderPredGt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 144, 153, 21, 92, 35, 76, 118)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredGe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred≥_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredGe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredGe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredGe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredGe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredGe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredGe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 139, 67, 46, 49, 133, 157, 246)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredGe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredGe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtBinderPredGe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 71, 223, 175, 138, 73, 253, 99)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "binderPred<_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredLt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredLt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredLt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredLt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 122, 58, 108, 39, 32, 195, 29)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredLt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredLt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtBinderPredLt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 156, 219, 162, 22, 134, 123, 209)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred≤_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredLe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredLe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredLe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredLe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredLe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 254, 52, 209, 56, 53, 218, 188)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredLe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredLe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtBinderPredLe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 71, 25, 89, 70, 112, 11, 227)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredNe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred≠_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredNe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredNe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredNe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredNe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredNe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredNe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 40, 245, 52, 138, 78, 140, 19)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredNe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredNe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtBinderPredNe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 46, 73, 54, 128, 31, 253, 112)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredMem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred∈_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredMem___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredMem___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredMem___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredMem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredMem___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredMem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 164, 254, 63, 76, 57, 126, 92)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredMem___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredMem___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredMem(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredMem___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtBinderPredMem"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 121, 153, 51, 198, 88, 66, 174)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredNotMem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred∉_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredNotMem___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredNotMem___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredNotMem___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredNotMem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredNotMem___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredNotMem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 253, 164, 249, 200, 108, 121, 70)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredNotMem___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredNotMem___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNotMem(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNotMem___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtBinderPredNotMem"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 97, 48, 140, 108, 54, 225, 54)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredSubset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred⊆_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredSubset___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSubset___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSubset___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSubset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredSubset___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredSubset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 23, 43, 221, 193, 123, 248, 62)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredSubset___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSubset___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSubset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSubset___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtBinderPredSubset"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 158, 203, 155, 103, 212, 233, 6)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredSSubset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred⊂_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredSSubset___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSSubset___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSSubset___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSSubset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredSSubset___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredSSubset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 93, 221, 41, 188, 55, 153, 107)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredSSubset___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSSubset___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSubset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSubset___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtBinderPredSSubset"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 98, 99, 97, 24, 248, 205, 24)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredSuperset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred⊇_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredSuperset___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSuperset___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSuperset___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSuperset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredSuperset___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredSuperset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 205, 109, 198, 229, 195, 21, 21)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredSuperset___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSuperset___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSuperset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSuperset___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtBinderPredSuperset"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 102, 43, 21, 58, 218, 186, 79)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredSSuperset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "binderPred⊃_"};
static const lean_object* l_Lean_Fmt_fmtBinderPredSSuperset___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSSuperset___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSSuperset___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredSSuperset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredSSuperset___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderPredSSuperset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 228, 155, 154, 179, 5, 240, 181)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredSSuperset___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredSSuperset___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSuperset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSuperset___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtBinderPredSSuperset"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 120, 56, 173, 146, 34, 33, 150)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtForallBinderPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 9, .m_data = "term∀__,_"};
static const lean_object* l_Lean_Fmt_fmtForallBinderPred___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtForallBinderPred___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtForallBinderPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 16, 227, 203, 159, 8, 82, 19)}};
static const lean_object* l_Lean_Fmt_fmtForallBinderPred___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtForallBinderPred___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Fmt_fmtForallBinderPred___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtForallBinderPred___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtForallBinderPred___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__2_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_Lean_Fmt_fmtForallBinderPred___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtForallBinderPred___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtForallBinderPred(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtForallBinderPred"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 116, 237, 220, 149, 120, 239, 186)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExistsBinderPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 9, .m_data = "term∃__,_"};
static const lean_object* l_Lean_Fmt_fmtExistsBinderPred___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExistsBinderPred___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExistsBinderPred___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExistsBinderPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExistsBinderPred___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtExistsBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 165, 221, 98, 134, 231, 221, 237)}};
static const lean_object* l_Lean_Fmt_fmtExistsBinderPred___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExistsBinderPred___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExistsBinderPred(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtExistsBinderPred"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSatisfiesBinderPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 166, 229, 1, 87, 52, 147, 118)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred(lean_object* v_x_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_9_; uint8_t v___x_10_; 
v___x_9_ = ((lean_object*)(l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2));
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
lean_object* v___x_13_; lean_object* v_satisfiesBinderPredTk_14_; lean_object* v___x_15_; 
v___x_13_ = lean_unsigned_to_nat(0u);
v_satisfiesBinderPredTk_14_ = l_Lean_Syntax_getArg(v_x_6_, v___x_13_);
v___x_15_ = l_Lean_Fmt_fmt(v_satisfiesBinderPredTk_14_, v_a_7_, v_a_8_);
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v_a_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v_pred_21_; lean_object* v___x_22_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_16_);
v_a_17_ = lean_ctor_get(v___x_15_, 1);
lean_inc(v_a_17_);
lean_dec_ref_known(v___x_15_, 2);
v___x_18_ = lean_unsigned_to_nat(1u);
v___x_19_ = l_Lean_Syntax_getArg(v_x_6_, v___x_18_);
v___x_20_ = lean_unsigned_to_nat(2u);
v_pred_21_ = l_Lean_Syntax_getArg(v_x_6_, v___x_20_);
lean_dec(v_x_6_);
v___x_22_ = l_Lean_Fmt_fmtWithBinderPred(v___x_19_, v_pred_21_, v_a_7_, v_a_17_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v_a_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_37_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
v_a_24_ = lean_ctor_get(v___x_22_, 1);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_37_ == 0)
{
v___x_26_ = v___x_22_;
v_isShared_27_ = v_isSharedCheck_37_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_a_24_);
lean_inc(v_a_23_);
lean_dec(v___x_22_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_37_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; uint8_t v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_28_ = lean_mk_empty_array_with_capacity(v___x_20_);
v___x_29_ = lean_array_push(v___x_28_, v_a_16_);
v___x_30_ = lean_array_push(v___x_29_, v_a_23_);
v___x_31_ = 0;
v___x_32_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_32_, 0, v___x_10_);
lean_ctor_set_uint8(v___x_32_, 1, v___x_31_);
lean_ctor_set_uint8(v___x_32_, 2, v___x_31_);
lean_ctor_set_uint8(v___x_32_, 3, v___x_31_);
v___x_33_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_30_, v___x_32_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 0, v___x_33_);
v___x_35_ = v___x_26_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_36_, 1, v_a_24_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
else
{
lean_dec(v_a_16_);
return v___x_22_;
}
}
else
{
lean_dec(v_x_6_);
return v___x_15_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSatisfiesBinderPred___boxed(lean_object* v_x_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l_Lean_Fmt_fmtSatisfiesBinderPred(v_x_38_, v_a_39_, v_a_40_);
lean_dec_ref(v_a_39_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1(){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_49_ = l_Lean_Fmt_fmtAttribute;
v___x_50_ = ((lean_object*)(l_Lean_Fmt_fmtSatisfiesBinderPred___closed__2));
v___x_51_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___closed__2));
v___x_52_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSatisfiesBinderPred___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_49_, v___x_50_, v___x_51_, v___x_52_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___boxed(lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1();
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredPrefix(lean_object* v_opTk_57_, lean_object* v_rhs_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Fmt_fmt(v_opTk_57_, v_a_59_, v_a_60_);
if (lean_ptr_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v_a_63_; lean_object* v___x_64_; 
v_a_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_a_62_);
v_a_63_ = lean_ctor_get(v___x_61_, 1);
lean_inc(v_a_63_);
lean_dec_ref_known(v___x_61_, 2);
v___x_64_ = l_Lean_Fmt_fmt(v_rhs_58_, v_a_59_, v_a_63_);
if (lean_ptr_tag(v___x_64_) == 0)
{
lean_object* v_a_65_; lean_object* v_a_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_75_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
v_a_66_ = lean_ctor_get(v___x_64_, 1);
v_isSharedCheck_75_ = !lean_is_exclusive(v___x_64_);
if (v_isSharedCheck_75_ == 0)
{
v___x_68_ = v___x_64_;
v_isShared_69_ = v_isSharedCheck_75_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_a_66_);
lean_inc(v_a_65_);
lean_dec(v___x_64_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_75_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
uint8_t v___x_70_; lean_object* v___x_71_; lean_object* v___x_73_; 
v___x_70_ = 2;
v___x_71_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_62_, v_a_65_, v___x_70_);
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 0, v___x_71_);
v___x_73_ = v___x_68_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_71_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_a_66_);
v___x_73_ = v_reuseFailAlloc_74_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
return v___x_73_;
}
}
}
else
{
lean_dec(v_a_62_);
return v___x_64_;
}
}
else
{
lean_dec(v_rhs_58_);
return v___x_61_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredPrefix___boxed(lean_object* v_opTk_76_, lean_object* v_rhs_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_76_, v_rhs_77_, v_a_78_, v_a_79_);
lean_dec_ref(v_a_78_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGt(lean_object* v_x_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_88_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredGt___closed__1));
lean_inc(v_x_85_);
v___x_89_ = l_Lean_Syntax_isOfKind(v_x_85_, v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_dec(v_x_85_);
v___x_90_ = l_Lean_Fmt_Error_partialFormatter;
v___x_91_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v_a_87_);
return v___x_91_;
}
else
{
lean_object* v___x_92_; lean_object* v_opTk_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_92_ = lean_unsigned_to_nat(0u);
v_opTk_93_ = l_Lean_Syntax_getArg(v_x_85_, v___x_92_);
v___x_94_ = lean_unsigned_to_nat(1u);
v___x_95_ = l_Lean_Syntax_getArg(v_x_85_, v___x_94_);
lean_dec(v_x_85_);
v___x_96_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_93_, v___x_95_, v_a_86_, v_a_87_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGt___boxed(lean_object* v_x_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_Fmt_fmtBinderPredGt(v_x_97_, v_a_98_, v_a_99_);
lean_dec_ref(v_a_98_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1(){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_107_ = l_Lean_Fmt_fmtAttribute;
v___x_108_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredGt___closed__1));
v___x_109_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___closed__1));
v___x_110_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredGt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_107_, v___x_108_, v___x_109_, v___x_110_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___boxed(lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1();
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGe(lean_object* v_x_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_122_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredGe___closed__1));
lean_inc(v_x_119_);
v___x_123_ = l_Lean_Syntax_isOfKind(v_x_119_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec(v_x_119_);
v___x_124_ = l_Lean_Fmt_Error_partialFormatter;
v___x_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v_a_121_);
return v___x_125_;
}
else
{
lean_object* v___x_126_; lean_object* v_opTk_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_126_ = lean_unsigned_to_nat(0u);
v_opTk_127_ = l_Lean_Syntax_getArg(v_x_119_, v___x_126_);
v___x_128_ = lean_unsigned_to_nat(1u);
v___x_129_ = l_Lean_Syntax_getArg(v_x_119_, v___x_128_);
lean_dec(v_x_119_);
v___x_130_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_127_, v___x_129_, v_a_120_, v_a_121_);
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredGe___boxed(lean_object* v_x_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l_Lean_Fmt_fmtBinderPredGe(v_x_131_, v_a_132_, v_a_133_);
lean_dec_ref(v_a_132_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1(){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_141_ = l_Lean_Fmt_fmtAttribute;
v___x_142_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredGe___closed__1));
v___x_143_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___closed__1));
v___x_144_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredGe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_141_, v___x_142_, v___x_143_, v___x_144_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___boxed(lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1();
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLt(lean_object* v_x_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredLt___closed__1));
lean_inc(v_x_153_);
v___x_157_ = l_Lean_Syntax_isOfKind(v_x_153_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; 
lean_dec(v_x_153_);
v___x_158_ = l_Lean_Fmt_Error_partialFormatter;
v___x_159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
lean_ctor_set(v___x_159_, 1, v_a_155_);
return v___x_159_;
}
else
{
lean_object* v___x_160_; lean_object* v_opTk_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_160_ = lean_unsigned_to_nat(0u);
v_opTk_161_ = l_Lean_Syntax_getArg(v_x_153_, v___x_160_);
v___x_162_ = lean_unsigned_to_nat(1u);
v___x_163_ = l_Lean_Syntax_getArg(v_x_153_, v___x_162_);
lean_dec(v_x_153_);
v___x_164_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_161_, v___x_163_, v_a_154_, v_a_155_);
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLt___boxed(lean_object* v_x_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Fmt_fmtBinderPredLt(v_x_165_, v_a_166_, v_a_167_);
lean_dec_ref(v_a_166_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1(){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_175_ = l_Lean_Fmt_fmtAttribute;
v___x_176_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredLt___closed__1));
v___x_177_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___closed__1));
v___x_178_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredLt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_175_, v___x_176_, v___x_177_, v___x_178_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___boxed(lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1();
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLe(lean_object* v_x_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_190_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredLe___closed__1));
lean_inc(v_x_187_);
v___x_191_ = l_Lean_Syntax_isOfKind(v_x_187_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v_x_187_);
v___x_192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v_a_189_);
return v___x_193_;
}
else
{
lean_object* v___x_194_; lean_object* v_opTk_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_194_ = lean_unsigned_to_nat(0u);
v_opTk_195_ = l_Lean_Syntax_getArg(v_x_187_, v___x_194_);
v___x_196_ = lean_unsigned_to_nat(1u);
v___x_197_ = l_Lean_Syntax_getArg(v_x_187_, v___x_196_);
lean_dec(v_x_187_);
v___x_198_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_195_, v___x_197_, v_a_188_, v_a_189_);
return v___x_198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredLe___boxed(lean_object* v_x_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Fmt_fmtBinderPredLe(v_x_199_, v_a_200_, v_a_201_);
lean_dec_ref(v_a_200_);
return v_res_202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1(){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_209_ = l_Lean_Fmt_fmtAttribute;
v___x_210_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredLe___closed__1));
v___x_211_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___closed__1));
v___x_212_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredLe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_209_, v___x_210_, v___x_211_, v___x_212_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___boxed(lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1();
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNe(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredNe___closed__1));
lean_inc(v_x_221_);
v___x_225_ = l_Lean_Syntax_isOfKind(v_x_221_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec(v_x_221_);
v___x_226_ = l_Lean_Fmt_Error_partialFormatter;
v___x_227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v_a_223_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v_opTk_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v_opTk_229_ = l_Lean_Syntax_getArg(v_x_221_, v___x_228_);
v___x_230_ = lean_unsigned_to_nat(1u);
v___x_231_ = l_Lean_Syntax_getArg(v_x_221_, v___x_230_);
lean_dec(v_x_221_);
v___x_232_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_229_, v___x_231_, v_a_222_, v_a_223_);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNe___boxed(lean_object* v_x_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Lean_Fmt_fmtBinderPredNe(v_x_233_, v_a_234_, v_a_235_);
lean_dec_ref(v_a_234_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1(){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_243_ = l_Lean_Fmt_fmtAttribute;
v___x_244_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredNe___closed__1));
v___x_245_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___closed__1));
v___x_246_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredNe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_243_, v___x_244_, v___x_245_, v___x_246_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___boxed(lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1();
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredMem(lean_object* v_x_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredMem___closed__1));
lean_inc(v_x_255_);
v___x_259_ = l_Lean_Syntax_isOfKind(v_x_255_, v___x_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_261_; 
lean_dec(v_x_255_);
v___x_260_ = l_Lean_Fmt_Error_partialFormatter;
v___x_261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v_a_257_);
return v___x_261_;
}
else
{
lean_object* v___x_262_; lean_object* v_opTk_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v_opTk_263_ = l_Lean_Syntax_getArg(v_x_255_, v___x_262_);
v___x_264_ = lean_unsigned_to_nat(1u);
v___x_265_ = l_Lean_Syntax_getArg(v_x_255_, v___x_264_);
lean_dec(v_x_255_);
v___x_266_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_263_, v___x_265_, v_a_256_, v_a_257_);
return v___x_266_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredMem___boxed(lean_object* v_x_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_Fmt_fmtBinderPredMem(v_x_267_, v_a_268_, v_a_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1(){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_277_ = l_Lean_Fmt_fmtAttribute;
v___x_278_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredMem___closed__1));
v___x_279_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___closed__1));
v___x_280_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredMem___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_277_, v___x_278_, v___x_279_, v___x_280_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___boxed(lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1();
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNotMem(lean_object* v_x_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_292_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredNotMem___closed__1));
lean_inc(v_x_289_);
v___x_293_ = l_Lean_Syntax_isOfKind(v_x_289_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_dec(v_x_289_);
v___x_294_ = l_Lean_Fmt_Error_partialFormatter;
v___x_295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v_a_291_);
return v___x_295_;
}
else
{
lean_object* v___x_296_; lean_object* v_opTk_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_296_ = lean_unsigned_to_nat(0u);
v_opTk_297_ = l_Lean_Syntax_getArg(v_x_289_, v___x_296_);
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = l_Lean_Syntax_getArg(v_x_289_, v___x_298_);
lean_dec(v_x_289_);
v___x_300_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_297_, v___x_299_, v_a_290_, v_a_291_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredNotMem___boxed(lean_object* v_x_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l_Lean_Fmt_fmtBinderPredNotMem(v_x_301_, v_a_302_, v_a_303_);
lean_dec_ref(v_a_302_);
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1(){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_311_ = l_Lean_Fmt_fmtAttribute;
v___x_312_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredNotMem___closed__1));
v___x_313_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___closed__1));
v___x_314_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredNotMem___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_311_, v___x_312_, v___x_313_, v___x_314_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___boxed(lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1();
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSubset(lean_object* v_x_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSubset___closed__1));
lean_inc(v_x_323_);
v___x_327_ = l_Lean_Syntax_isOfKind(v_x_323_, v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_329_; 
lean_dec(v_x_323_);
v___x_328_ = l_Lean_Fmt_Error_partialFormatter;
v___x_329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v_a_325_);
return v___x_329_;
}
else
{
lean_object* v___x_330_; lean_object* v_opTk_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_330_ = lean_unsigned_to_nat(0u);
v_opTk_331_ = l_Lean_Syntax_getArg(v_x_323_, v___x_330_);
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = l_Lean_Syntax_getArg(v_x_323_, v___x_332_);
lean_dec(v_x_323_);
v___x_334_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_331_, v___x_333_, v_a_324_, v_a_325_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSubset___boxed(lean_object* v_x_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_Fmt_fmtBinderPredSubset(v_x_335_, v_a_336_, v_a_337_);
lean_dec_ref(v_a_336_);
return v_res_338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1(){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_345_ = l_Lean_Fmt_fmtAttribute;
v___x_346_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSubset___closed__1));
v___x_347_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___closed__1));
v___x_348_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredSubset___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_345_, v___x_346_, v___x_347_, v___x_348_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___boxed(lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1();
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSubset(lean_object* v_x_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_360_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSSubset___closed__1));
lean_inc(v_x_357_);
v___x_361_ = l_Lean_Syntax_isOfKind(v_x_357_, v___x_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; lean_object* v___x_363_; 
lean_dec(v_x_357_);
v___x_362_ = l_Lean_Fmt_Error_partialFormatter;
v___x_363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_362_);
lean_ctor_set(v___x_363_, 1, v_a_359_);
return v___x_363_;
}
else
{
lean_object* v___x_364_; lean_object* v_opTk_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_364_ = lean_unsigned_to_nat(0u);
v_opTk_365_ = l_Lean_Syntax_getArg(v_x_357_, v___x_364_);
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = l_Lean_Syntax_getArg(v_x_357_, v___x_366_);
lean_dec(v_x_357_);
v___x_368_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_365_, v___x_367_, v_a_358_, v_a_359_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSubset___boxed(lean_object* v_x_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Fmt_fmtBinderPredSSubset(v_x_369_, v_a_370_, v_a_371_);
lean_dec_ref(v_a_370_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1(){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_379_ = l_Lean_Fmt_fmtAttribute;
v___x_380_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSSubset___closed__1));
v___x_381_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___closed__1));
v___x_382_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredSSubset___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_379_, v___x_380_, v___x_381_, v___x_382_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___boxed(lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1();
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSuperset(lean_object* v_x_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSuperset___closed__1));
lean_inc(v_x_391_);
v___x_395_ = l_Lean_Syntax_isOfKind(v_x_391_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___x_397_; 
lean_dec(v_x_391_);
v___x_396_ = l_Lean_Fmt_Error_partialFormatter;
v___x_397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v_a_393_);
return v___x_397_;
}
else
{
lean_object* v___x_398_; lean_object* v_opTk_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_398_ = lean_unsigned_to_nat(0u);
v_opTk_399_ = l_Lean_Syntax_getArg(v_x_391_, v___x_398_);
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = l_Lean_Syntax_getArg(v_x_391_, v___x_400_);
lean_dec(v_x_391_);
v___x_402_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_399_, v___x_401_, v_a_392_, v_a_393_);
return v___x_402_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSuperset___boxed(lean_object* v_x_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_Fmt_fmtBinderPredSuperset(v_x_403_, v_a_404_, v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1(){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_413_ = l_Lean_Fmt_fmtAttribute;
v___x_414_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSuperset___closed__1));
v___x_415_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___closed__1));
v___x_416_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredSuperset___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_413_, v___x_414_, v___x_415_, v___x_416_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___boxed(lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1();
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSuperset(lean_object* v_x_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_428_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSSuperset___closed__1));
lean_inc(v_x_425_);
v___x_429_ = l_Lean_Syntax_isOfKind(v_x_425_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; 
lean_dec(v_x_425_);
v___x_430_ = l_Lean_Fmt_Error_partialFormatter;
v___x_431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
lean_ctor_set(v___x_431_, 1, v_a_427_);
return v___x_431_;
}
else
{
lean_object* v___x_432_; lean_object* v_opTk_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_432_ = lean_unsigned_to_nat(0u);
v_opTk_433_ = l_Lean_Syntax_getArg(v_x_425_, v___x_432_);
v___x_434_ = lean_unsigned_to_nat(1u);
v___x_435_ = l_Lean_Syntax_getArg(v_x_425_, v___x_434_);
lean_dec(v_x_425_);
v___x_436_ = l_Lean_Fmt_fmtBinderPredPrefix(v_opTk_433_, v___x_435_, v_a_426_, v_a_427_);
return v___x_436_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredSSuperset___boxed(lean_object* v_x_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l_Lean_Fmt_fmtBinderPredSSuperset(v_x_437_, v_a_438_, v_a_439_);
lean_dec_ref(v_a_438_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1(){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_447_ = l_Lean_Fmt_fmtAttribute;
v___x_448_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredSSuperset___closed__1));
v___x_449_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___closed__1));
v___x_450_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredSSuperset___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_447_, v___x_448_, v___x_449_, v___x_450_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___boxed(lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1();
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtForallBinderPred(lean_object* v_x_463_){
_start:
{
lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_464_ = ((lean_object*)(l_Lean_Fmt_fmtForallBinderPred___closed__1));
lean_inc(v_x_463_);
v___x_465_ = l_Lean_Syntax_isOfKind(v_x_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; 
lean_dec(v_x_463_);
v___x_466_ = lean_box(0);
return v___x_466_;
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_467_ = lean_unsigned_to_nat(1u);
v___x_468_ = l_Lean_Syntax_getArg(v_x_463_, v___x_467_);
v___x_469_ = ((lean_object*)(l_Lean_Fmt_fmtForallBinderPred___closed__3));
lean_inc(v___x_468_);
v___x_470_ = l_Lean_Syntax_isOfKind(v___x_468_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; 
lean_dec(v___x_468_);
lean_dec(v_x_463_);
v___x_471_ = lean_box(0);
return v___x_471_;
}
else
{
lean_object* v___x_472_; lean_object* v_forallTk_473_; lean_object* v___x_474_; lean_object* v_pred_475_; lean_object* v___x_476_; lean_object* v_commaTk_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_472_ = lean_unsigned_to_nat(0u);
v_forallTk_473_ = l_Lean_Syntax_getArg(v_x_463_, v___x_472_);
v___x_474_ = lean_unsigned_to_nat(2u);
v_pred_475_ = l_Lean_Syntax_getArg(v_x_463_, v___x_474_);
v___x_476_ = lean_unsigned_to_nat(3u);
v_commaTk_477_ = l_Lean_Syntax_getArg(v_x_463_, v___x_476_);
v___x_478_ = lean_unsigned_to_nat(4u);
v___x_479_ = l_Lean_Syntax_getArg(v_x_463_, v___x_478_);
lean_dec(v_x_463_);
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_468_);
lean_ctor_set(v___x_480_, 1, v_pred_475_);
v___x_481_ = lean_box(0);
v___x_482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_482_, 0, v_forallTk_473_);
lean_ctor_set(v___x_482_, 1, v___x_480_);
lean_ctor_set(v___x_482_, 2, v___x_481_);
lean_ctor_set(v___x_482_, 3, v___x_481_);
lean_ctor_set(v___x_482_, 4, v_commaTk_477_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v___x_479_);
v___x_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
return v___x_484_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1(){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_491_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_492_ = ((lean_object*)(l_Lean_Fmt_fmtForallBinderPred___closed__1));
v___x_493_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___closed__1));
v___x_494_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtForallBinderPred), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_491_, v___x_492_, v___x_493_, v___x_494_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___boxed(lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1();
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExistsBinderPred(lean_object* v_x_503_){
_start:
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = ((lean_object*)(l_Lean_Fmt_fmtExistsBinderPred___closed__1));
lean_inc(v_x_503_);
v___x_505_ = l_Lean_Syntax_isOfKind(v_x_503_, v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
lean_dec(v_x_503_);
v___x_506_ = lean_box(0);
return v___x_506_;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = l_Lean_Syntax_getArg(v_x_503_, v___x_507_);
v___x_509_ = ((lean_object*)(l_Lean_Fmt_fmtForallBinderPred___closed__3));
lean_inc(v___x_508_);
v___x_510_ = l_Lean_Syntax_isOfKind(v___x_508_, v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; 
lean_dec(v___x_508_);
lean_dec(v_x_503_);
v___x_511_ = lean_box(0);
return v___x_511_;
}
else
{
lean_object* v___x_512_; lean_object* v_existsTk_513_; lean_object* v___x_514_; lean_object* v_pred_515_; lean_object* v___x_516_; lean_object* v_commaTk_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_512_ = lean_unsigned_to_nat(0u);
v_existsTk_513_ = l_Lean_Syntax_getArg(v_x_503_, v___x_512_);
v___x_514_ = lean_unsigned_to_nat(2u);
v_pred_515_ = l_Lean_Syntax_getArg(v_x_503_, v___x_514_);
v___x_516_ = lean_unsigned_to_nat(3u);
v_commaTk_517_ = l_Lean_Syntax_getArg(v_x_503_, v___x_516_);
v___x_518_ = lean_unsigned_to_nat(4u);
v___x_519_ = l_Lean_Syntax_getArg(v_x_503_, v___x_518_);
lean_dec(v_x_503_);
v___x_520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_508_);
lean_ctor_set(v___x_520_, 1, v_pred_515_);
v___x_521_ = lean_box(0);
v___x_522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_522_, 0, v_existsTk_513_);
lean_ctor_set(v___x_522_, 1, v___x_520_);
lean_ctor_set(v___x_522_, 2, v___x_521_);
lean_ctor_set(v___x_522_, 3, v___x_521_);
lean_ctor_set(v___x_522_, 4, v_commaTk_517_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v___x_519_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
return v___x_524_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1(){
_start:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_531_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_532_ = ((lean_object*)(l_Lean_Fmt_fmtExistsBinderPred___closed__1));
v___x_533_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___closed__1));
v___x_534_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExistsBinderPred), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_531_, v___x_532_, v___x_533_, v___x_534_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___boxed(lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1();
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
return v_res_538_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_BinderPredicates(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtSatisfiesBinderPred___regBuiltin_Lean_Fmt_fmtSatisfiesBinderPred__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGt___regBuiltin_Lean_Fmt_fmtBinderPredGt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredGe___regBuiltin_Lean_Fmt_fmtBinderPredGe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLt___regBuiltin_Lean_Fmt_fmtBinderPredLt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredLe___regBuiltin_Lean_Fmt_fmtBinderPredLe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNe___regBuiltin_Lean_Fmt_fmtBinderPredNe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredMem___regBuiltin_Lean_Fmt_fmtBinderPredMem__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredNotMem___regBuiltin_Lean_Fmt_fmtBinderPredNotMem__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSubset___regBuiltin_Lean_Fmt_fmtBinderPredSubset__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSubset___regBuiltin_Lean_Fmt_fmtBinderPredSSubset__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSuperset__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtBinderPredSSuperset___regBuiltin_Lean_Fmt_fmtBinderPredSSuperset__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtForallBinderPred___regBuiltin_Lean_Fmt_fmtForallBinderPred__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_BinderPredicates_0__Lean_Fmt_fmtExistsBinderPred___regBuiltin_Lean_Fmt_fmtExistsBinderPred__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_BinderPredicates(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_BinderPredicates(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_BinderPredicates(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_BinderPredicates(builtin);
}
#ifdef __cplusplus
}
#endif
