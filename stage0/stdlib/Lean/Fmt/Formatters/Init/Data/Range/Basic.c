// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Data.Range.Basic
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Data.Range.Basic import Init.Data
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Legacy"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Range"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term[:_]"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 172, 96, 137, 71, 84, 13, 161)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value),LEAN_SCALAR_PTR_LITERAL(122, 161, 58, 164, 116, 78, 126, 170)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 247, 114, 105, 22, 2, 212, 24)}};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtLegacyRangeUpperBound"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(165, 247, 0, 64, 7, 86, 163, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeBounds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term[_:_]"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeBounds___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 172, 96, 137, 71, 84, 13, 161)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value),LEAN_SCALAR_PTR_LITERAL(122, 161, 58, 164, 116, 78, 126, 170)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 227, 143, 95, 3, 88, 200, 110)}};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeBounds___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeBounds___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBounds(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBounds___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtLegacyRangeBounds"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 206, 95, 129, 20, 77, 48, 38)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term[:_:_]"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 172, 96, 137, 71, 84, 13, 161)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value),LEAN_SCALAR_PTR_LITERAL(122, 161, 58, 164, 116, 78, 126, 170)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 39, 16, 99, 27, 138, 138, 190)}};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "fmtLegacyRangeUpperBoundWithStep"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 179, 79, 243, 130, 203, 191, 121)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term[_:_:_]"};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 172, 96, 137, 71, 84, 13, 161)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__2_value),LEAN_SCALAR_PTR_LITERAL(122, 161, 58, 164, 116, 78, 126, 170)}};
static const lean_ctor_object l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 172, 42, 253, 230, 203, 52, 54)}};
static const lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "fmtLegacyRangeBoundsWithStep"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 137, 57, 135, 140, 14, 231, 227)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4));
lean_inc(v_x_10_);
v___x_14_ = l_Lean_Syntax_isOfKind(v_x_10_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; 
lean_dec(v_x_10_);
v___x_15_ = l_Lean_Fmt_Error_partialFormatter;
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v_a_12_);
return v___x_16_;
}
else
{
lean_object* v___x_17_; lean_object* v_lbTk_18_; lean_object* v___x_19_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v_lbTk_18_ = l_Lean_Syntax_getArg(v_x_10_, v___x_17_);
v___x_19_ = l_Lean_Fmt_fmt(v_lbTk_18_, v_a_11_, v_a_12_);
if (lean_ptr_tag(v___x_19_) == 0)
{
lean_object* v_a_20_; lean_object* v_a_21_; lean_object* v___x_22_; lean_object* v_colonTk_23_; lean_object* v___x_24_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_a_20_);
v_a_21_ = lean_ctor_get(v___x_19_, 1);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_19_, 2);
v___x_22_ = lean_unsigned_to_nat(1u);
v_colonTk_23_ = l_Lean_Syntax_getArg(v_x_10_, v___x_22_);
v___x_24_ = l_Lean_Fmt_fmt(v_colonTk_23_, v_a_11_, v_a_21_);
if (lean_ptr_tag(v___x_24_) == 0)
{
lean_object* v_a_25_; lean_object* v_a_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v_a_25_ = lean_ctor_get(v___x_24_, 0);
lean_inc(v_a_25_);
v_a_26_ = lean_ctor_get(v___x_24_, 1);
lean_inc(v_a_26_);
lean_dec_ref_known(v___x_24_, 2);
v___x_27_ = lean_unsigned_to_nat(2u);
v___x_28_ = l_Lean_Syntax_getArg(v_x_10_, v___x_27_);
v___x_29_ = l_Lean_Fmt_fmt(v___x_28_, v_a_11_, v_a_26_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; lean_object* v_a_31_; lean_object* v___x_32_; lean_object* v_rbTk_33_; lean_object* v___x_34_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_a_30_);
v_a_31_ = lean_ctor_get(v___x_29_, 1);
lean_inc(v_a_31_);
lean_dec_ref_known(v___x_29_, 2);
v___x_32_ = lean_unsigned_to_nat(3u);
v_rbTk_33_ = l_Lean_Syntax_getArg(v_x_10_, v___x_32_);
lean_dec(v_x_10_);
v___x_34_ = l_Lean_Fmt_fmt(v_rbTk_33_, v_a_11_, v_a_31_);
if (lean_ptr_tag(v___x_34_) == 0)
{
lean_object* v_a_35_; lean_object* v_a_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_50_; 
v_a_35_ = lean_ctor_get(v___x_34_, 0);
v_a_36_ = lean_ctor_get(v___x_34_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v___x_34_);
if (v_isSharedCheck_50_ == 0)
{
v___x_38_ = v___x_34_;
v_isShared_39_ = v_isSharedCheck_50_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_a_36_);
lean_inc(v_a_35_);
lean_dec(v___x_34_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_50_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_40_ = lean_mk_empty_array_with_capacity(v___x_27_);
v___x_41_ = lean_array_push(v___x_40_, v_a_25_);
v___x_42_ = lean_array_push(v___x_41_, v_a_30_);
v___x_43_ = l_Lean_Fmt_Layouts_atomic(v___x_42_);
lean_dec_ref(v___x_42_);
v___x_44_ = 0;
v___x_45_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_45_, 0, v___x_44_);
lean_ctor_set_uint8(v___x_45_, 1, v___x_14_);
v___x_46_ = l_Lean_Fmt_Layouts_bracketed(v_a_20_, v___x_43_, v_a_35_, v___x_45_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v___x_46_);
v___x_48_ = v___x_38_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v___x_46_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v_a_36_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
else
{
lean_dec(v_a_30_);
lean_dec(v_a_25_);
lean_dec(v_a_20_);
return v___x_34_;
}
}
else
{
lean_dec(v_a_25_);
lean_dec(v_a_20_);
lean_dec(v_x_10_);
return v___x_29_;
}
}
else
{
lean_dec(v_a_20_);
lean_dec(v_x_10_);
return v___x_24_;
}
}
else
{
lean_dec(v_x_10_);
return v___x_19_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBound___boxed(lean_object* v_x_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_Fmt_fmtLegacyRangeUpperBound(v_x_51_, v_a_52_, v_a_53_);
lean_dec_ref(v_a_52_);
return v_res_54_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1(){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_63_ = l_Lean_Fmt_fmtAttribute;
v___x_64_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeUpperBound___closed__4));
v___x_65_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___closed__3));
v___x_66_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLegacyRangeUpperBound___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_63_, v___x_64_, v___x_65_, v___x_66_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___boxed(lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1();
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBounds(lean_object* v_x_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeBounds___closed__1));
lean_inc(v_x_77_);
v___x_81_ = l_Lean_Syntax_isOfKind(v_x_77_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec(v_x_77_);
v___x_82_ = l_Lean_Fmt_Error_partialFormatter;
v___x_83_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
lean_ctor_set(v___x_83_, 1, v_a_79_);
return v___x_83_;
}
else
{
lean_object* v___x_84_; lean_object* v_lbTk_85_; lean_object* v___x_86_; 
v___x_84_ = lean_unsigned_to_nat(0u);
v_lbTk_85_ = l_Lean_Syntax_getArg(v_x_77_, v___x_84_);
v___x_86_ = l_Lean_Fmt_fmt(v_lbTk_85_, v_a_78_, v_a_79_);
if (lean_ptr_tag(v___x_86_) == 0)
{
lean_object* v_a_87_; lean_object* v_a_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v_a_87_ = lean_ctor_get(v___x_86_, 0);
lean_inc(v_a_87_);
v_a_88_ = lean_ctor_get(v___x_86_, 1);
lean_inc(v_a_88_);
lean_dec_ref_known(v___x_86_, 2);
v___x_89_ = lean_unsigned_to_nat(1u);
v___x_90_ = l_Lean_Syntax_getArg(v_x_77_, v___x_89_);
v___x_91_ = l_Lean_Fmt_fmt(v___x_90_, v_a_78_, v_a_88_);
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v_a_93_; lean_object* v___x_94_; lean_object* v_colonTk_95_; lean_object* v___x_96_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc(v_a_92_);
v_a_93_ = lean_ctor_get(v___x_91_, 1);
lean_inc(v_a_93_);
lean_dec_ref_known(v___x_91_, 2);
v___x_94_ = lean_unsigned_to_nat(2u);
v_colonTk_95_ = l_Lean_Syntax_getArg(v_x_77_, v___x_94_);
v___x_96_ = l_Lean_Fmt_fmt(v_colonTk_95_, v_a_78_, v_a_93_);
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v_a_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_a_97_);
v_a_98_ = lean_ctor_get(v___x_96_, 1);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_96_, 2);
v___x_99_ = lean_unsigned_to_nat(3u);
v___x_100_ = l_Lean_Syntax_getArg(v_x_77_, v___x_99_);
v___x_101_ = l_Lean_Fmt_fmt(v___x_100_, v_a_78_, v_a_98_);
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v_a_103_; lean_object* v___x_104_; lean_object* v_rbTk_105_; lean_object* v___x_106_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_a_102_);
v_a_103_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_a_103_);
lean_dec_ref_known(v___x_101_, 2);
v___x_104_ = lean_unsigned_to_nat(4u);
v_rbTk_105_ = l_Lean_Syntax_getArg(v_x_77_, v___x_104_);
lean_dec(v_x_77_);
v___x_106_ = l_Lean_Fmt_fmt(v_rbTk_105_, v_a_78_, v_a_103_);
if (lean_ptr_tag(v___x_106_) == 0)
{
lean_object* v_a_107_; lean_object* v_a_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_124_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
v_a_108_ = lean_ctor_get(v___x_106_, 1);
v_isSharedCheck_124_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_124_ == 0)
{
v___x_110_ = v___x_106_;
v_isShared_111_ = v_isSharedCheck_124_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_a_108_);
lean_inc(v_a_107_);
lean_dec(v___x_106_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_124_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_122_; 
v___x_112_ = lean_mk_empty_array_with_capacity(v___x_99_);
v___x_113_ = lean_array_push(v___x_112_, v_a_92_);
v___x_114_ = lean_array_push(v___x_113_, v_a_97_);
v___x_115_ = lean_array_push(v___x_114_, v_a_102_);
v___x_116_ = 0;
v___x_117_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_117_, 0, v___x_81_);
lean_ctor_set_uint8(v___x_117_, 1, v___x_116_);
lean_ctor_set_uint8(v___x_117_, 2, v___x_116_);
lean_ctor_set_uint8(v___x_117_, 3, v___x_116_);
lean_ctor_set_uint8(v___x_117_, 4, v___x_116_);
v___x_118_ = l_Lean_Fmt_Layouts_infixOperator(v___x_115_, v___x_117_);
lean_dec_ref_known(v___x_117_, 0);
v___x_119_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_119_, 0, v___x_116_);
lean_ctor_set_uint8(v___x_119_, 1, v___x_81_);
v___x_120_ = l_Lean_Fmt_Layouts_bracketed(v_a_87_, v___x_118_, v_a_107_, v___x_119_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 0, v___x_120_);
v___x_122_ = v___x_110_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_a_108_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
else
{
lean_dec(v_a_102_);
lean_dec(v_a_97_);
lean_dec(v_a_92_);
lean_dec(v_a_87_);
return v___x_106_;
}
}
else
{
lean_dec(v_a_97_);
lean_dec(v_a_92_);
lean_dec(v_a_87_);
lean_dec(v_x_77_);
return v___x_101_;
}
}
else
{
lean_dec(v_a_92_);
lean_dec(v_a_87_);
lean_dec(v_x_77_);
return v___x_96_;
}
}
else
{
lean_dec(v_a_87_);
lean_dec(v_x_77_);
return v___x_91_;
}
}
else
{
lean_dec(v_x_77_);
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBounds___boxed(lean_object* v_x_125_, lean_object* v_a_126_, lean_object* v_a_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_Fmt_fmtLegacyRangeBounds(v_x_125_, v_a_126_, v_a_127_);
lean_dec_ref(v_a_126_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1(){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_135_ = l_Lean_Fmt_fmtAttribute;
v___x_136_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeBounds___closed__1));
v___x_137_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___closed__1));
v___x_138_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLegacyRangeBounds___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_135_, v___x_136_, v___x_137_, v___x_138_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___boxed(lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1();
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep(lean_object* v_x_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1));
lean_inc(v_x_149_);
v___x_153_ = l_Lean_Syntax_isOfKind(v_x_149_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; 
lean_dec(v_x_149_);
v___x_154_ = l_Lean_Fmt_Error_partialFormatter;
v___x_155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v_a_151_);
return v___x_155_;
}
else
{
lean_object* v___x_156_; lean_object* v_lbTk_157_; lean_object* v___x_158_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v_lbTk_157_ = l_Lean_Syntax_getArg(v_x_149_, v___x_156_);
v___x_158_ = l_Lean_Fmt_fmt(v_lbTk_157_, v_a_150_, v_a_151_);
if (lean_ptr_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v_a_160_; lean_object* v___x_161_; lean_object* v_lowerColonTk_162_; lean_object* v___x_163_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_a_159_);
v_a_160_ = lean_ctor_get(v___x_158_, 1);
lean_inc(v_a_160_);
lean_dec_ref_known(v___x_158_, 2);
v___x_161_ = lean_unsigned_to_nat(1u);
v_lowerColonTk_162_ = l_Lean_Syntax_getArg(v_x_149_, v___x_161_);
v___x_163_ = l_Lean_Fmt_fmt(v_lowerColonTk_162_, v_a_150_, v_a_160_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v_a_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_a_164_);
v_a_165_ = lean_ctor_get(v___x_163_, 1);
lean_inc(v_a_165_);
lean_dec_ref_known(v___x_163_, 2);
v___x_166_ = lean_unsigned_to_nat(2u);
v___x_167_ = l_Lean_Syntax_getArg(v_x_149_, v___x_166_);
v___x_168_ = l_Lean_Fmt_fmt(v___x_167_, v_a_150_, v_a_165_);
if (lean_ptr_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; lean_object* v_a_170_; lean_object* v___x_171_; lean_object* v_upperColonTk_172_; lean_object* v___x_173_; 
v_a_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_169_);
v_a_170_ = lean_ctor_get(v___x_168_, 1);
lean_inc(v_a_170_);
lean_dec_ref_known(v___x_168_, 2);
v___x_171_ = lean_unsigned_to_nat(3u);
v_upperColonTk_172_ = l_Lean_Syntax_getArg(v_x_149_, v___x_171_);
v___x_173_ = l_Lean_Fmt_fmt(v_upperColonTk_172_, v_a_150_, v_a_170_);
if (lean_ptr_tag(v___x_173_) == 0)
{
lean_object* v_a_174_; lean_object* v_a_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_174_);
v_a_175_ = lean_ctor_get(v___x_173_, 1);
lean_inc(v_a_175_);
lean_dec_ref_known(v___x_173_, 2);
v___x_176_ = lean_unsigned_to_nat(4u);
v___x_177_ = l_Lean_Syntax_getArg(v_x_149_, v___x_176_);
v___x_178_ = l_Lean_Fmt_fmt(v___x_177_, v_a_150_, v_a_175_);
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; lean_object* v_a_180_; lean_object* v___x_181_; lean_object* v_rbTk_182_; lean_object* v___x_183_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
v_a_180_ = lean_ctor_get(v___x_178_, 1);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_178_, 2);
v___x_181_ = lean_unsigned_to_nat(5u);
v_rbTk_182_ = l_Lean_Syntax_getArg(v_x_149_, v___x_181_);
lean_dec(v_x_149_);
v___x_183_ = l_Lean_Fmt_fmt(v_rbTk_182_, v_a_150_, v_a_180_);
if (lean_ptr_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_205_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
v_a_185_ = lean_ctor_get(v___x_183_, 1);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_183_);
if (v_isSharedCheck_205_ == 0)
{
v___x_187_ = v___x_183_;
v_isShared_188_ = v_isSharedCheck_205_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_inc(v_a_184_);
lean_dec(v___x_183_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_205_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_189_ = lean_mk_empty_array_with_capacity(v___x_171_);
v___x_190_ = lean_array_push(v___x_189_, v_a_169_);
v___x_191_ = lean_array_push(v___x_190_, v_a_174_);
v___x_192_ = lean_array_push(v___x_191_, v_a_179_);
v___x_193_ = 0;
v___x_194_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_194_, 0, v___x_153_);
lean_ctor_set_uint8(v___x_194_, 1, v___x_193_);
lean_ctor_set_uint8(v___x_194_, 2, v___x_193_);
lean_ctor_set_uint8(v___x_194_, 3, v___x_193_);
lean_ctor_set_uint8(v___x_194_, 4, v___x_193_);
v___x_195_ = l_Lean_Fmt_Layouts_infixOperator(v___x_192_, v___x_194_);
lean_dec_ref_known(v___x_194_, 0);
v___x_196_ = lean_mk_empty_array_with_capacity(v___x_166_);
v___x_197_ = lean_array_push(v___x_196_, v_a_164_);
v___x_198_ = lean_array_push(v___x_197_, v___x_195_);
v___x_199_ = l_Lean_Fmt_Layouts_atomic(v___x_198_);
lean_dec_ref(v___x_198_);
v___x_200_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_200_, 0, v___x_193_);
lean_ctor_set_uint8(v___x_200_, 1, v___x_153_);
v___x_201_ = l_Lean_Fmt_Layouts_bracketed(v_a_159_, v___x_199_, v_a_184_, v___x_200_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 0, v___x_201_);
v___x_203_ = v___x_187_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_a_185_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
else
{
lean_dec(v_a_179_);
lean_dec(v_a_174_);
lean_dec(v_a_169_);
lean_dec(v_a_164_);
lean_dec(v_a_159_);
return v___x_183_;
}
}
else
{
lean_dec(v_a_174_);
lean_dec(v_a_169_);
lean_dec(v_a_164_);
lean_dec(v_a_159_);
lean_dec(v_x_149_);
return v___x_178_;
}
}
else
{
lean_dec(v_a_169_);
lean_dec(v_a_164_);
lean_dec(v_a_159_);
lean_dec(v_x_149_);
return v___x_173_;
}
}
else
{
lean_dec(v_a_164_);
lean_dec(v_a_159_);
lean_dec(v_x_149_);
return v___x_168_;
}
}
else
{
lean_dec(v_a_159_);
lean_dec(v_x_149_);
return v___x_163_;
}
}
else
{
lean_dec(v_x_149_);
return v___x_158_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___boxed(lean_object* v_x_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep(v_x_206_, v_a_207_, v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1(){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_216_ = l_Lean_Fmt_fmtAttribute;
v___x_217_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___closed__1));
v___x_218_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___closed__1));
v___x_219_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_216_, v___x_217_, v___x_218_, v___x_219_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___boxed(lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1();
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep(lean_object* v_x_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_233_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1));
lean_inc(v_x_230_);
v___x_234_ = l_Lean_Syntax_isOfKind(v_x_230_, v___x_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_236_; 
lean_dec(v_x_230_);
v___x_235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_ctor_set(v___x_236_, 1, v_a_232_);
return v___x_236_;
}
else
{
lean_object* v___x_237_; lean_object* v_lbTk_238_; lean_object* v___x_239_; 
v___x_237_ = lean_unsigned_to_nat(0u);
v_lbTk_238_ = l_Lean_Syntax_getArg(v_x_230_, v___x_237_);
v___x_239_ = l_Lean_Fmt_fmt(v_lbTk_238_, v_a_231_, v_a_232_);
if (lean_ptr_tag(v___x_239_) == 0)
{
lean_object* v_a_240_; lean_object* v_a_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v_a_240_ = lean_ctor_get(v___x_239_, 0);
lean_inc(v_a_240_);
v_a_241_ = lean_ctor_get(v___x_239_, 1);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_239_, 2);
v___x_242_ = lean_unsigned_to_nat(1u);
v___x_243_ = l_Lean_Syntax_getArg(v_x_230_, v___x_242_);
v___x_244_ = l_Lean_Fmt_fmt(v___x_243_, v_a_231_, v_a_241_);
if (lean_ptr_tag(v___x_244_) == 0)
{
lean_object* v_a_245_; lean_object* v_a_246_; lean_object* v___x_247_; lean_object* v_lowerColonTk_248_; lean_object* v___x_249_; 
v_a_245_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_a_245_);
v_a_246_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_a_246_);
lean_dec_ref_known(v___x_244_, 2);
v___x_247_ = lean_unsigned_to_nat(2u);
v_lowerColonTk_248_ = l_Lean_Syntax_getArg(v_x_230_, v___x_247_);
v___x_249_ = l_Lean_Fmt_fmt(v_lowerColonTk_248_, v_a_231_, v_a_246_);
if (lean_ptr_tag(v___x_249_) == 0)
{
lean_object* v_a_250_; lean_object* v_a_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v_a_250_ = lean_ctor_get(v___x_249_, 0);
lean_inc(v_a_250_);
v_a_251_ = lean_ctor_get(v___x_249_, 1);
lean_inc(v_a_251_);
lean_dec_ref_known(v___x_249_, 2);
v___x_252_ = lean_unsigned_to_nat(3u);
v___x_253_ = l_Lean_Syntax_getArg(v_x_230_, v___x_252_);
v___x_254_ = l_Lean_Fmt_fmt(v___x_253_, v_a_231_, v_a_251_);
if (lean_ptr_tag(v___x_254_) == 0)
{
lean_object* v_a_255_; lean_object* v_a_256_; lean_object* v___x_257_; lean_object* v_upperColonTk_258_; lean_object* v___x_259_; 
v_a_255_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_a_255_);
v_a_256_ = lean_ctor_get(v___x_254_, 1);
lean_inc(v_a_256_);
lean_dec_ref_known(v___x_254_, 2);
v___x_257_ = lean_unsigned_to_nat(4u);
v_upperColonTk_258_ = l_Lean_Syntax_getArg(v_x_230_, v___x_257_);
v___x_259_ = l_Lean_Fmt_fmt(v_upperColonTk_258_, v_a_231_, v_a_256_);
if (lean_ptr_tag(v___x_259_) == 0)
{
lean_object* v_a_260_; lean_object* v_a_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v_a_260_ = lean_ctor_get(v___x_259_, 0);
lean_inc(v_a_260_);
v_a_261_ = lean_ctor_get(v___x_259_, 1);
lean_inc(v_a_261_);
lean_dec_ref_known(v___x_259_, 2);
v___x_262_ = lean_unsigned_to_nat(5u);
v___x_263_ = l_Lean_Syntax_getArg(v_x_230_, v___x_262_);
v___x_264_ = l_Lean_Fmt_fmt(v___x_263_, v_a_231_, v_a_261_);
if (lean_ptr_tag(v___x_264_) == 0)
{
lean_object* v_a_265_; lean_object* v_a_266_; lean_object* v___x_267_; lean_object* v_rbTk_268_; lean_object* v___x_269_; 
v_a_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_a_265_);
v_a_266_ = lean_ctor_get(v___x_264_, 1);
lean_inc(v_a_266_);
lean_dec_ref_known(v___x_264_, 2);
v___x_267_ = lean_unsigned_to_nat(6u);
v_rbTk_268_ = l_Lean_Syntax_getArg(v_x_230_, v___x_267_);
lean_dec(v_x_230_);
v___x_269_ = l_Lean_Fmt_fmt(v_rbTk_268_, v_a_231_, v_a_266_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_a_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_289_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
v_a_271_ = lean_ctor_get(v___x_269_, 1);
v_isSharedCheck_289_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_289_ == 0)
{
v___x_273_ = v___x_269_;
v_isShared_274_ = v_isSharedCheck_289_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_a_271_);
lean_inc(v_a_270_);
lean_dec(v___x_269_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_289_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_275_ = lean_mk_empty_array_with_capacity(v___x_262_);
v___x_276_ = lean_array_push(v___x_275_, v_a_245_);
v___x_277_ = lean_array_push(v___x_276_, v_a_250_);
v___x_278_ = lean_array_push(v___x_277_, v_a_255_);
v___x_279_ = lean_array_push(v___x_278_, v_a_260_);
v___x_280_ = lean_array_push(v___x_279_, v_a_265_);
v___x_281_ = 0;
v___x_282_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_282_, 0, v___x_234_);
lean_ctor_set_uint8(v___x_282_, 1, v___x_281_);
lean_ctor_set_uint8(v___x_282_, 2, v___x_281_);
lean_ctor_set_uint8(v___x_282_, 3, v___x_281_);
lean_ctor_set_uint8(v___x_282_, 4, v___x_281_);
v___x_283_ = l_Lean_Fmt_Layouts_infixOperator(v___x_280_, v___x_282_);
lean_dec_ref_known(v___x_282_, 0);
v___x_284_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_284_, 0, v___x_281_);
lean_ctor_set_uint8(v___x_284_, 1, v___x_234_);
v___x_285_ = l_Lean_Fmt_Layouts_bracketed(v_a_240_, v___x_283_, v_a_270_, v___x_284_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_285_);
v___x_287_ = v___x_273_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_a_271_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
else
{
lean_dec(v_a_265_);
lean_dec(v_a_260_);
lean_dec(v_a_255_);
lean_dec(v_a_250_);
lean_dec(v_a_245_);
lean_dec(v_a_240_);
return v___x_269_;
}
}
else
{
lean_dec(v_a_260_);
lean_dec(v_a_255_);
lean_dec(v_a_250_);
lean_dec(v_a_245_);
lean_dec(v_a_240_);
lean_dec(v_x_230_);
return v___x_264_;
}
}
else
{
lean_dec(v_a_255_);
lean_dec(v_a_250_);
lean_dec(v_a_245_);
lean_dec(v_a_240_);
lean_dec(v_x_230_);
return v___x_259_;
}
}
else
{
lean_dec(v_a_250_);
lean_dec(v_a_245_);
lean_dec(v_a_240_);
lean_dec(v_x_230_);
return v___x_254_;
}
}
else
{
lean_dec(v_a_245_);
lean_dec(v_a_240_);
lean_dec(v_x_230_);
return v___x_249_;
}
}
else
{
lean_dec(v_a_240_);
lean_dec(v_x_230_);
return v___x_244_;
}
}
else
{
lean_dec(v_x_230_);
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___boxed(lean_object* v_x_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_Fmt_fmtLegacyRangeBoundsWithStep(v_x_290_, v_a_291_, v_a_292_);
lean_dec_ref(v_a_291_);
return v_res_293_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1(){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_300_ = l_Lean_Fmt_fmtAttribute;
v___x_301_ = ((lean_object*)(l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___closed__1));
v___x_302_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___closed__1));
v___x_303_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLegacyRangeBoundsWithStep___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_300_, v___x_301_, v___x_302_, v___x_303_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___boxed(lean_object* v_a_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1();
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
return v_res_307_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBound___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBound__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBounds___regBuiltin_Lean_Fmt_fmtLegacyRangeBounds__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeUpperBoundWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeUpperBoundWithStep__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Basic_0__Lean_Fmt_fmtLegacyRangeBoundsWithStep___regBuiltin_Lean_Fmt_fmtLegacyRangeBoundsWithStep__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Range_Basic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Basic(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Data_Range_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
