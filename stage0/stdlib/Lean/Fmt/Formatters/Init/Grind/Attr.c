// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Grind.Attr
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Grind.Attr import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grindEq"};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__3_value),LEAN_SCALAR_PTR_LITERAL(179, 34, 219, 24, 240, 38, 65, 204)}};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtGrindEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindGen"};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEq___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__5_value),LEAN_SCALAR_PTR_LITERAL(186, 203, 120, 147, 97, 215, 208, 134)}};
static const lean_object* l_Lean_Fmt_fmtGrindEq___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtGrindEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 219, 190, 138, 103, 112, 129, 219)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindEqRhs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindEqRhs"};
static const lean_object* l_Lean_Fmt_fmtGrindEqRhs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqRhs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 187, 148, 221, 105, 213, 199, 68)}};
static const lean_object* l_Lean_Fmt_fmtGrindEqRhs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindEqRhs___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqRhs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqRhs___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindEqRhs"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 99, 58, 77, 226, 6, 186, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindEqBoth___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grindEqBoth"};
static const lean_object* l_Lean_Fmt_fmtGrindEqBoth___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindEqBoth___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 230, 133, 190, 186, 228, 109, 128)}};
static const lean_object* l_Lean_Fmt_fmtGrindEqBoth___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindEqBoth___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBoth(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBoth___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindEqBoth"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 95, 207, 141, 207, 206, 71, 253)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBwd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBwd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindEqBwd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 57, 23, 180, 238, 116, 90, 53)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindEqBwd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(76, 153, 147, 64, 118, 21, 111, 178)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBwd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBwd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindBwd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(114, 163, 57, 243, 160, 41, 114, 23)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindBwd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(158, 97, 141, 164, 21, 215, 165, 146)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDef(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDef___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindDef"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(66, 218, 12, 28, 39, 29, 4, 77)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindDef"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 223, 17, 125, 19, 201, 188, 86)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindCasesEager___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "grindCasesEager"};
static const lean_object* l_Lean_Fmt_fmtGrindCasesEager___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesEager___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 210, 92, 40, 190, 183, 142, 70)}};
static const lean_object* l_Lean_Fmt_fmtGrindCasesEager___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindCasesEager___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesEager(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesEager___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGrindCasesEager"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 26, 108, 250, 80, 179, 178, 234)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindHomFallback___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "grindHomFallback"};
static const lean_object* l_Lean_Fmt_fmtGrindHomFallback___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHomFallback___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 210, 151, 50, 71, 98, 251, 189)}};
static const lean_object* l_Lean_Fmt_fmtGrindHomFallback___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindHomFallback___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHomFallback(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHomFallback___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindHomFallback"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 116, 230, 236, 72, 35, 83, 214)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNorm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNorm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindNorm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 126, 146, 239, 104, 253, 29, 148)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindNorm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 71, 28, 207, 124, 208, 142, 200)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSym___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSym"};
static const lean_object* l_Lean_Fmt_fmtGrindSym___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSym___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 204, 11, 169, 55, 109, 254, 23)}};
static const lean_object* l_Lean_Fmt_fmtGrindSym___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSym___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSym(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSym___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindSym"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 26, 108, 158, 149, 229, 54, 180)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindMod"};
static const lean_object* l_Lean_Fmt_fmtGrindMod___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 252, 83, 80, 136, 168, 19, 119)}};
static const lean_object* l_Lean_Fmt_fmtGrindMod___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindMod___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMod___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindMod"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 183, 4, 118, 9, 79, 173, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Fmt_fmtGrindAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 96, 164, 147, 27, 132, 207, 84)}};
static const lean_object* l_Lean_Fmt_fmtGrindAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 235, 170, 230, 44, 177, 26, 214)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBangAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "grind!"};
static const lean_object* l_Lean_Fmt_fmtGrindBangAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 252, 17, 243, 124, 48, 8, 212)}};
static const lean_object* l_Lean_Fmt_fmtGrindBangAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBangAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindBangAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 174, 100, 223, 255, 30, 160, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindQuestionAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "grind\?"};
static const lean_object* l_Lean_Fmt_fmtGrindQuestionAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 162, 0, 226, 225, 245, 191, 202)}};
static const lean_object* l_Lean_Fmt_fmtGrindQuestionAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindQuestionAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindQuestionAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindQuestionAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGrindQuestionAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 127, 157, 65, 45, 153, 78, 140)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grind!\?"};
static const lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(159, 47, 189, 75, 111, 35, 109, 167)}};
static const lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtGrindBangQuestionAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 62, 17, 234, 146, 13, 191, 154)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLiaAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Fmt_fmtLiaAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 175, 201, 41, 164, 106, 123, 86)}};
static const lean_object* l_Lean_Fmt_fmtLiaAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLiaAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtLiaAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(233, 97, 86, 193, 149, 169, 17, 242)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLiaBangAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lia!"};
static const lean_object* l_Lean_Fmt_fmtLiaBangAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 230, 55, 89, 228, 207, 40, 70)}};
static const lean_object* l_Lean_Fmt_fmtLiaBangAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLiaBangAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtLiaBangAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 185, 90, 178, 37, 57, 94, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLiaQuestionAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lia\?"};
static const lean_object* l_Lean_Fmt_fmtLiaQuestionAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 19, 233, 46, 81, 4, 131, 84)}};
static const lean_object* l_Lean_Fmt_fmtLiaQuestionAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLiaQuestionAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaQuestionAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaQuestionAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtLiaQuestionAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 147, 25, 107, 2, 185, 87, 206)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lia!\?"};
static const lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 225, 122, 223, 138, 249, 208, 101)}};
static const lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtLiaBangQuestionAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 204, 204, 133, 95, 206, 192, 118)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEq(lean_object* v_x_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v___y_20_; lean_object* v___y_21_; lean_object* v___y_22_; lean_object* v___y_23_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_36_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEq___closed__4));
lean_inc(v_x_16_);
v___x_37_ = l_Lean_Syntax_isOfKind(v_x_16_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_x_16_);
v___x_38_ = l_Lean_Fmt_Error_partialFormatter;
v___x_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v_a_18_);
return v___x_39_;
}
else
{
lean_object* v___x_40_; lean_object* v_eqTk_41_; lean_object* v_gen_x3f_43_; lean_object* v___y_44_; lean_object* v___y_45_; lean_object* v___x_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v___x_40_ = lean_unsigned_to_nat(0u);
v_eqTk_41_ = l_Lean_Syntax_getArg(v_x_16_, v___x_40_);
v___x_60_ = lean_unsigned_to_nat(1u);
v___x_61_ = l_Lean_Syntax_getArg(v_x_16_, v___x_60_);
lean_dec(v_x_16_);
v___x_62_ = l_Lean_Syntax_isNone(v___x_61_);
if (v___x_62_ == 0)
{
uint8_t v___x_63_; 
lean_inc(v___x_61_);
v___x_63_ = l_Lean_Syntax_matchesNull(v___x_61_, v___x_60_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; 
lean_dec(v___x_61_);
lean_dec(v_eqTk_41_);
v___x_64_ = l_Lean_Fmt_Error_partialFormatter;
v___x_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v_a_18_);
return v___x_65_;
}
else
{
lean_object* v_gen_x3f_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v_gen_x3f_66_ = l_Lean_Syntax_getArg(v___x_61_, v___x_40_);
lean_dec(v___x_61_);
v___x_67_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEq___closed__6));
lean_inc(v_gen_x3f_66_);
v___x_68_ = l_Lean_Syntax_isOfKind(v_gen_x3f_66_, v___x_67_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; 
lean_dec(v_gen_x3f_66_);
lean_dec(v_eqTk_41_);
v___x_69_ = l_Lean_Fmt_Error_partialFormatter;
v___x_70_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
lean_ctor_set(v___x_70_, 1, v_a_18_);
return v___x_70_;
}
else
{
lean_object* v___x_71_; 
v___x_71_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_71_, 0, v_gen_x3f_66_);
v_gen_x3f_43_ = v___x_71_;
v___y_44_ = v_a_17_;
v___y_45_ = v_a_18_;
goto v___jp_42_;
}
}
}
else
{
lean_object* v___x_72_; 
lean_dec(v___x_61_);
v___x_72_ = lean_box(0);
v_gen_x3f_43_ = v___x_72_;
v___y_44_ = v_a_17_;
v___y_45_ = v_a_18_;
goto v___jp_42_;
}
v___jp_42_:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_Fmt_fmt(v_eqTk_41_, v___y_44_, v___y_45_);
if (lean_ptr_tag(v___x_46_) == 0)
{
if (!lean_is_scalar(v_gen_x3f_43_))
{
lean_object* v_a_50_; lean_object* v_a_51_; lean_object* v_val_52_; lean_object* v___x_54_; uint8_t v_isShared_55_; uint8_t v_isSharedCheck_59_; 
v_a_50_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_50_);
v_a_51_ = lean_ctor_get(v___x_46_, 1);
lean_inc(v_a_51_);
lean_dec_ref_known(v___x_46_, 2);
v_val_52_ = lean_ctor_get(v_gen_x3f_43_, 0);
v_isSharedCheck_59_ = !lean_is_exclusive(v_gen_x3f_43_);
if (v_isSharedCheck_59_ == 0)
{
v___x_54_ = v_gen_x3f_43_;
v_isShared_55_ = v_isSharedCheck_59_;
goto v_resetjp_53_;
}
else
{
lean_inc(v_val_52_);
lean_dec(v_gen_x3f_43_);
v___x_54_ = lean_box(0);
v_isShared_55_ = v_isSharedCheck_59_;
goto v_resetjp_53_;
}
v_resetjp_53_:
{
lean_object* v___x_57_; 
if (v_isShared_55_ == 0)
{
v___x_57_ = v___x_54_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v_val_52_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
v___y_20_ = v___y_44_;
v___y_21_ = v_a_50_;
v___y_22_ = v_a_51_;
v___y_23_ = v___x_57_;
goto v___jp_19_;
}
}
}
else
{
lean_object* v_a_47_; lean_object* v_a_48_; lean_object* v___x_49_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_47_);
v_a_48_ = lean_ctor_get(v___x_46_, 1);
lean_inc(v_a_48_);
lean_dec_ref_known(v___x_46_, 2);
v___x_49_ = lean_box(0);
v___y_20_ = v___y_44_;
v___y_21_ = v_a_47_;
v___y_22_ = v_a_48_;
v___y_23_ = v___x_49_;
goto v___jp_19_;
}
}
else
{
lean_dec(v_gen_x3f_43_);
return v___x_46_;
}
}
}
v___jp_19_:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_Fmt_fmt_x3f(v___y_23_, v___y_20_, v___y_22_);
if (lean_ptr_tag(v___x_24_) == 0)
{
lean_object* v_a_25_; lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_35_; 
v_a_25_ = lean_ctor_get(v___x_24_, 0);
v_a_26_ = lean_ctor_get(v___x_24_, 1);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_24_);
if (v_isSharedCheck_35_ == 0)
{
v___x_28_ = v___x_24_;
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_inc(v_a_25_);
lean_dec(v___x_24_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_33_; 
v___x_30_ = 2;
v___x_31_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_21_, v_a_25_, v___x_30_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 0, v___x_31_);
v___x_33_ = v___x_28_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v___x_31_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v_a_26_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
}
else
{
lean_dec_ref(v___y_21_);
return v___x_24_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEq___boxed(lean_object* v_x_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_Fmt_fmtGrindEq(v_x_73_, v_a_74_, v_a_75_);
lean_dec_ref(v_a_74_);
return v_res_76_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1(){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_84_ = l_Lean_Fmt_fmtAttribute;
v___x_85_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEq___closed__4));
v___x_86_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___closed__2));
v___x_87_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindEq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_84_, v___x_85_, v___x_86_, v___x_87_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___boxed(lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1();
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqRhs(lean_object* v_x_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v___y_102_; lean_object* v___y_103_; lean_object* v___y_104_; lean_object* v___y_105_; lean_object* v___y_106_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEqRhs___closed__1));
lean_inc(v_x_98_);
v___x_125_ = l_Lean_Syntax_isOfKind(v_x_98_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v_x_98_);
v___x_126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_100_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; lean_object* v_eqTk_129_; lean_object* v___x_130_; lean_object* v_underTk_131_; lean_object* v_gen_x3f_133_; lean_object* v___y_134_; lean_object* v___y_135_; lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v_eqTk_129_ = l_Lean_Syntax_getArg(v_x_98_, v___x_128_);
v___x_130_ = lean_unsigned_to_nat(1u);
v_underTk_131_ = l_Lean_Syntax_getArg(v_x_98_, v___x_130_);
v___x_153_ = lean_unsigned_to_nat(2u);
v___x_154_ = l_Lean_Syntax_getArg(v_x_98_, v___x_153_);
lean_dec(v_x_98_);
v___x_155_ = l_Lean_Syntax_isNone(v___x_154_);
if (v___x_155_ == 0)
{
uint8_t v___x_156_; 
lean_inc(v___x_154_);
v___x_156_ = l_Lean_Syntax_matchesNull(v___x_154_, v___x_130_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; lean_object* v___x_158_; 
lean_dec(v___x_154_);
lean_dec(v_underTk_131_);
lean_dec(v_eqTk_129_);
v___x_157_ = l_Lean_Fmt_Error_partialFormatter;
v___x_158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_a_100_);
return v___x_158_;
}
else
{
lean_object* v_gen_x3f_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_gen_x3f_159_ = l_Lean_Syntax_getArg(v___x_154_, v___x_128_);
lean_dec(v___x_154_);
v___x_160_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEq___closed__6));
lean_inc(v_gen_x3f_159_);
v___x_161_ = l_Lean_Syntax_isOfKind(v_gen_x3f_159_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v_gen_x3f_159_);
lean_dec(v_underTk_131_);
lean_dec(v_eqTk_129_);
v___x_162_ = l_Lean_Fmt_Error_partialFormatter;
v___x_163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
lean_ctor_set(v___x_163_, 1, v_a_100_);
return v___x_163_;
}
else
{
lean_object* v___x_164_; 
v___x_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_164_, 0, v_gen_x3f_159_);
v_gen_x3f_133_ = v___x_164_;
v___y_134_ = v_a_99_;
v___y_135_ = v_a_100_;
goto v___jp_132_;
}
}
}
else
{
lean_object* v___x_165_; 
lean_dec(v___x_154_);
v___x_165_ = lean_box(0);
v_gen_x3f_133_ = v___x_165_;
v___y_134_ = v_a_99_;
v___y_135_ = v_a_100_;
goto v___jp_132_;
}
v___jp_132_:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Fmt_fmt(v_eqTk_129_, v___y_134_, v___y_135_);
if (lean_ptr_tag(v___x_136_) == 0)
{
lean_object* v_a_137_; lean_object* v_a_138_; lean_object* v___x_139_; 
v_a_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc(v_a_137_);
v_a_138_ = lean_ctor_get(v___x_136_, 1);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_136_, 2);
v___x_139_ = l_Lean_Fmt_fmt(v_underTk_131_, v___y_134_, v_a_138_);
if (lean_ptr_tag(v___x_139_) == 0)
{
if (!lean_is_scalar(v_gen_x3f_133_))
{
lean_object* v_a_143_; lean_object* v_a_144_; lean_object* v_val_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_152_; 
v_a_143_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_143_);
v_a_144_ = lean_ctor_get(v___x_139_, 1);
lean_inc(v_a_144_);
lean_dec_ref_known(v___x_139_, 2);
v_val_145_ = lean_ctor_get(v_gen_x3f_133_, 0);
v_isSharedCheck_152_ = !lean_is_exclusive(v_gen_x3f_133_);
if (v_isSharedCheck_152_ == 0)
{
v___x_147_ = v_gen_x3f_133_;
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_val_145_);
lean_dec(v_gen_x3f_133_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_val_145_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
v___y_102_ = v_a_137_;
v___y_103_ = v___y_134_;
v___y_104_ = v_a_143_;
v___y_105_ = v_a_144_;
v___y_106_ = v___x_150_;
goto v___jp_101_;
}
}
}
else
{
lean_object* v_a_140_; lean_object* v_a_141_; lean_object* v___x_142_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_140_);
v_a_141_ = lean_ctor_get(v___x_139_, 1);
lean_inc(v_a_141_);
lean_dec_ref_known(v___x_139_, 2);
v___x_142_ = lean_box(0);
v___y_102_ = v_a_137_;
v___y_103_ = v___y_134_;
v___y_104_ = v_a_140_;
v___y_105_ = v_a_141_;
v___y_106_ = v___x_142_;
goto v___jp_101_;
}
}
else
{
lean_dec(v_a_137_);
lean_dec(v_gen_x3f_133_);
return v___x_139_;
}
}
else
{
lean_dec(v_gen_x3f_133_);
lean_dec(v_underTk_131_);
return v___x_136_;
}
}
}
v___jp_101_:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_Fmt_fmt_x3f(v___y_106_, v___y_103_, v___y_105_);
if (lean_ptr_tag(v___x_107_) == 0)
{
lean_object* v_a_108_; lean_object* v_a_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_123_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
v_a_109_ = lean_ctor_get(v___x_107_, 1);
v_isSharedCheck_123_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_123_ == 0)
{
v___x_111_ = v___x_107_;
v_isShared_112_ = v_isSharedCheck_123_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_a_109_);
lean_inc(v_a_108_);
lean_dec(v___x_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_123_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_113_ = lean_unsigned_to_nat(2u);
v___x_114_ = lean_mk_empty_array_with_capacity(v___x_113_);
v___x_115_ = lean_array_push(v___x_114_, v___y_102_);
v___x_116_ = lean_array_push(v___x_115_, v___y_104_);
v___x_117_ = l_Lean_Fmt_Layouts_atomic(v___x_116_);
lean_dec_ref(v___x_116_);
v___x_118_ = 2;
v___x_119_ = l_Lean_Fmt_Layouts_prefixOperator(v___x_117_, v_a_108_, v___x_118_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_119_);
v___x_121_ = v___x_111_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_a_109_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
else
{
lean_dec_ref(v___y_104_);
lean_dec_ref(v___y_102_);
return v___x_107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqRhs___boxed(lean_object* v_x_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_Fmt_fmtGrindEqRhs(v_x_166_, v_a_167_, v_a_168_);
lean_dec_ref(v_a_167_);
return v_res_169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1(){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_176_ = l_Lean_Fmt_fmtAttribute;
v___x_177_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEqRhs___closed__1));
v___x_178_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___closed__1));
v___x_179_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindEqRhs___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_176_, v___x_177_, v___x_178_, v___x_179_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___boxed(lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1();
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBoth(lean_object* v_x_190_, lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_218_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEqBoth___closed__1));
lean_inc(v_x_190_);
v___x_219_ = l_Lean_Syntax_isOfKind(v_x_190_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; 
lean_dec(v_x_190_);
v___x_220_ = l_Lean_Fmt_Error_partialFormatter;
v___x_221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v_a_192_);
return v___x_221_;
}
else
{
lean_object* v___x_222_; lean_object* v_u1_223_; lean_object* v___x_224_; lean_object* v_eqTk_225_; lean_object* v___x_226_; lean_object* v_u2_227_; lean_object* v_gen_x3f_229_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_222_ = lean_unsigned_to_nat(0u);
v_u1_223_ = l_Lean_Syntax_getArg(v_x_190_, v___x_222_);
v___x_224_ = lean_unsigned_to_nat(1u);
v_eqTk_225_ = l_Lean_Syntax_getArg(v_x_190_, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(2u);
v_u2_227_ = l_Lean_Syntax_getArg(v_x_190_, v___x_226_);
v___x_252_ = lean_unsigned_to_nat(3u);
v___x_253_ = l_Lean_Syntax_getArg(v_x_190_, v___x_252_);
lean_dec(v_x_190_);
v___x_254_ = l_Lean_Syntax_isNone(v___x_253_);
if (v___x_254_ == 0)
{
uint8_t v___x_255_; 
lean_inc(v___x_253_);
v___x_255_ = l_Lean_Syntax_matchesNull(v___x_253_, v___x_224_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; 
lean_dec(v___x_253_);
lean_dec(v_u2_227_);
lean_dec(v_eqTk_225_);
lean_dec(v_u1_223_);
v___x_256_ = l_Lean_Fmt_Error_partialFormatter;
v___x_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_a_192_);
return v___x_257_;
}
else
{
lean_object* v_gen_x3f_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_gen_x3f_258_ = l_Lean_Syntax_getArg(v___x_253_, v___x_222_);
lean_dec(v___x_253_);
v___x_259_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEq___closed__6));
lean_inc(v_gen_x3f_258_);
v___x_260_ = l_Lean_Syntax_isOfKind(v_gen_x3f_258_, v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v_gen_x3f_258_);
lean_dec(v_u2_227_);
lean_dec(v_eqTk_225_);
lean_dec(v_u1_223_);
v___x_261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v_a_192_);
return v___x_262_;
}
else
{
lean_object* v___x_263_; 
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v_gen_x3f_258_);
v_gen_x3f_229_ = v___x_263_;
v___y_230_ = v_a_191_;
v___y_231_ = v_a_192_;
goto v___jp_228_;
}
}
}
else
{
lean_object* v___x_264_; 
lean_dec(v___x_253_);
v___x_264_ = lean_box(0);
v_gen_x3f_229_ = v___x_264_;
v___y_230_ = v_a_191_;
v___y_231_ = v_a_192_;
goto v___jp_228_;
}
v___jp_228_:
{
lean_object* v___x_232_; 
v___x_232_ = l_Lean_Fmt_fmt(v_u1_223_, v___y_230_, v___y_231_);
if (lean_ptr_tag(v___x_232_) == 0)
{
lean_object* v_a_233_; lean_object* v_a_234_; lean_object* v___x_235_; 
v_a_233_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_233_);
v_a_234_ = lean_ctor_get(v___x_232_, 1);
lean_inc(v_a_234_);
lean_dec_ref_known(v___x_232_, 2);
v___x_235_ = l_Lean_Fmt_fmt(v_eqTk_225_, v___y_230_, v_a_234_);
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v_a_237_; lean_object* v___x_238_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_a_236_);
v_a_237_ = lean_ctor_get(v___x_235_, 1);
lean_inc(v_a_237_);
lean_dec_ref_known(v___x_235_, 2);
v___x_238_ = l_Lean_Fmt_fmt(v_u2_227_, v___y_230_, v_a_237_);
if (lean_ptr_tag(v___x_238_) == 0)
{
if (!lean_is_scalar(v_gen_x3f_229_))
{
lean_object* v_a_242_; lean_object* v_a_243_; lean_object* v_val_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_251_; 
v_a_242_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_242_);
v_a_243_ = lean_ctor_get(v___x_238_, 1);
lean_inc(v_a_243_);
lean_dec_ref_known(v___x_238_, 2);
v_val_244_ = lean_ctor_get(v_gen_x3f_229_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v_gen_x3f_229_);
if (v_isSharedCheck_251_ == 0)
{
v___x_246_ = v_gen_x3f_229_;
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_val_244_);
lean_dec(v_gen_x3f_229_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_val_244_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
v___y_194_ = v_a_236_;
v___y_195_ = v_a_243_;
v___y_196_ = v_a_233_;
v___y_197_ = v_a_242_;
v___y_198_ = v___y_230_;
v___y_199_ = v___x_249_;
goto v___jp_193_;
}
}
}
else
{
lean_object* v_a_239_; lean_object* v_a_240_; lean_object* v___x_241_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_239_);
v_a_240_ = lean_ctor_get(v___x_238_, 1);
lean_inc(v_a_240_);
lean_dec_ref_known(v___x_238_, 2);
v___x_241_ = lean_box(0);
v___y_194_ = v_a_236_;
v___y_195_ = v_a_240_;
v___y_196_ = v_a_233_;
v___y_197_ = v_a_239_;
v___y_198_ = v___y_230_;
v___y_199_ = v___x_241_;
goto v___jp_193_;
}
}
else
{
lean_dec(v_a_236_);
lean_dec(v_a_233_);
lean_dec(v_gen_x3f_229_);
return v___x_238_;
}
}
else
{
lean_dec(v_a_233_);
lean_dec(v_gen_x3f_229_);
lean_dec(v_u2_227_);
return v___x_235_;
}
}
else
{
lean_dec(v_gen_x3f_229_);
lean_dec(v_u2_227_);
lean_dec(v_eqTk_225_);
return v___x_232_;
}
}
}
v___jp_193_:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_Fmt_fmt_x3f(v___y_199_, v___y_198_, v___y_195_);
if (lean_ptr_tag(v___x_200_) == 0)
{
lean_object* v_a_201_; lean_object* v_a_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_217_; 
v_a_201_ = lean_ctor_get(v___x_200_, 0);
v_a_202_ = lean_ctor_get(v___x_200_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_217_ == 0)
{
v___x_204_ = v___x_200_;
v_isShared_205_ = v_isSharedCheck_217_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_a_202_);
lean_inc(v_a_201_);
lean_dec(v___x_200_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_217_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_206_ = lean_unsigned_to_nat(3u);
v___x_207_ = lean_mk_empty_array_with_capacity(v___x_206_);
v___x_208_ = lean_array_push(v___x_207_, v___y_196_);
v___x_209_ = lean_array_push(v___x_208_, v___y_194_);
v___x_210_ = lean_array_push(v___x_209_, v___y_197_);
v___x_211_ = l_Lean_Fmt_Layouts_atomic(v___x_210_);
lean_dec_ref(v___x_210_);
v___x_212_ = 2;
v___x_213_ = l_Lean_Fmt_Layouts_prefixOperator(v___x_211_, v_a_201_, v___x_212_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 0, v___x_213_);
v___x_215_ = v___x_204_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_a_202_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
else
{
lean_dec_ref(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_194_);
return v___x_200_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBoth___boxed(lean_object* v_x_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Lean_Fmt_fmtGrindEqBoth(v_x_265_, v_a_266_, v_a_267_);
lean_dec_ref(v_a_266_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1(){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_275_ = l_Lean_Fmt_fmtAttribute;
v___x_276_ = ((lean_object*)(l_Lean_Fmt_fmtGrindEqBoth___closed__1));
v___x_277_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___closed__1));
v___x_278_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindEqBoth___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_275_, v___x_276_, v___x_277_, v___x_278_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___boxed(lean_object* v_a_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1();
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBwd(lean_object* v_stx_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_283_, v___x_286_, v_a_285_);
if (lean_ptr_tag(v___x_287_) == 0)
{
lean_object* v_a_288_; lean_object* v_a_289_; lean_object* v___x_290_; 
v_a_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_a_288_);
v_a_289_ = lean_ctor_get(v___x_287_, 1);
lean_inc(v_a_289_);
lean_dec_ref_known(v___x_287_, 2);
v___x_290_ = l_Lean_Fmt_getStxArg_x21___redArg(v_a_288_, v___x_286_, v_a_289_);
lean_dec(v_a_288_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v___x_293_; 
v_a_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v___x_290_, 1);
lean_inc(v_a_292_);
lean_dec_ref_known(v___x_290_, 2);
v___x_293_ = l_Lean_Fmt_getStxArg_x21___redArg(v_a_291_, v___x_286_, v_a_292_);
if (lean_ptr_tag(v___x_293_) == 0)
{
lean_object* v_a_294_; lean_object* v_a_295_; lean_object* v___x_296_; 
v_a_294_ = lean_ctor_get(v___x_293_, 0);
lean_inc(v_a_294_);
v_a_295_ = lean_ctor_get(v___x_293_, 1);
lean_inc(v_a_295_);
lean_dec_ref_known(v___x_293_, 2);
v___x_296_ = l_Lean_Fmt_fmt(v_a_294_, v_a_284_, v_a_295_);
if (lean_ptr_tag(v___x_296_) == 0)
{
lean_object* v_a_297_; lean_object* v_a_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v_a_297_ = lean_ctor_get(v___x_296_, 0);
lean_inc(v_a_297_);
v_a_298_ = lean_ctor_get(v___x_296_, 1);
lean_inc(v_a_298_);
lean_dec_ref_known(v___x_296_, 2);
v___x_299_ = lean_unsigned_to_nat(1u);
v___x_300_ = l_Lean_Fmt_getStxArg_x21___redArg(v_a_291_, v___x_299_, v_a_298_);
lean_dec(v_a_291_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_object* v_a_301_; lean_object* v_a_302_; lean_object* v___x_303_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_a_301_);
v_a_302_ = lean_ctor_get(v___x_300_, 1);
lean_inc(v_a_302_);
lean_dec_ref_known(v___x_300_, 2);
v___x_303_ = l_Lean_Fmt_fmt(v_a_301_, v_a_284_, v_a_302_);
if (lean_ptr_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; lean_object* v_a_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_317_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
v_a_305_ = lean_ctor_get(v___x_303_, 1);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_317_ == 0)
{
v___x_307_ = v___x_303_;
v_isShared_308_ = v_isSharedCheck_317_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_a_305_);
lean_inc(v_a_304_);
lean_dec(v___x_303_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_317_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_309_ = lean_unsigned_to_nat(2u);
v___x_310_ = lean_mk_empty_array_with_capacity(v___x_309_);
v___x_311_ = lean_array_push(v___x_310_, v_a_297_);
v___x_312_ = lean_array_push(v___x_311_, v_a_304_);
v___x_313_ = l_Lean_Fmt_Layouts_atomic(v___x_312_);
lean_dec_ref(v___x_312_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 0, v___x_313_);
v___x_315_ = v___x_307_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_a_305_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
}
else
{
lean_dec(v_a_297_);
return v___x_303_;
}
}
else
{
lean_object* v_a_318_; lean_object* v_a_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_326_; 
lean_dec(v_a_297_);
v_a_318_ = lean_ctor_get(v___x_300_, 0);
v_a_319_ = lean_ctor_get(v___x_300_, 1);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_326_ == 0)
{
v___x_321_ = v___x_300_;
v_isShared_322_ = v_isSharedCheck_326_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_a_319_);
lean_inc(v_a_318_);
lean_dec(v___x_300_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_326_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_324_; 
if (v_isShared_322_ == 0)
{
v___x_324_ = v___x_321_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_a_318_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_a_319_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
}
}
else
{
lean_dec(v_a_291_);
return v___x_296_;
}
}
else
{
lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_335_; 
lean_dec(v_a_291_);
v_a_327_ = lean_ctor_get(v___x_293_, 0);
v_a_328_ = lean_ctor_get(v___x_293_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_293_);
if (v_isSharedCheck_335_ == 0)
{
v___x_330_ = v___x_293_;
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_a_328_);
lean_inc(v_a_327_);
lean_dec(v___x_293_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_a_327_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_a_328_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
}
else
{
lean_object* v_a_336_; lean_object* v_a_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_344_; 
v_a_336_ = lean_ctor_get(v___x_290_, 0);
v_a_337_ = lean_ctor_get(v___x_290_, 1);
v_isSharedCheck_344_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_344_ == 0)
{
v___x_339_ = v___x_290_;
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_a_337_);
lean_inc(v_a_336_);
lean_dec(v___x_290_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_342_; 
if (v_isShared_340_ == 0)
{
v___x_342_ = v___x_339_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_a_336_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_a_337_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
}
else
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
v_a_345_ = lean_ctor_get(v___x_287_, 0);
v_a_346_ = lean_ctor_get(v___x_287_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_287_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_287_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_inc(v_a_345_);
lean_dec(v___x_287_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_345_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqBwd___boxed(lean_object* v_stx_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Fmt_fmtGrindEqBwd(v_stx_354_, v_a_355_, v_a_356_);
lean_dec_ref(v_a_355_);
lean_dec(v_stx_354_);
return v_res_357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1(){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_370_ = l_Lean_Fmt_fmtAttribute;
v___x_371_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__1));
v___x_372_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___closed__3));
v___x_373_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindEqBwd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_370_, v___x_371_, v___x_372_, v___x_373_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___boxed(lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1();
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBwd(lean_object* v_stx_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = lean_unsigned_to_nat(0u);
v___x_382_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_378_, v___x_381_, v_a_380_);
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_object* v_a_383_; lean_object* v_a_384_; lean_object* v___x_385_; 
v_a_383_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_a_383_);
v_a_384_ = lean_ctor_get(v___x_382_, 1);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_382_, 2);
v___x_385_ = l_Lean_Fmt_fmtAtomic(v_a_383_, v_a_379_, v_a_384_);
if (lean_ptr_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v_a_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
lean_inc(v_a_386_);
v_a_387_ = lean_ctor_get(v___x_385_, 1);
lean_inc(v_a_387_);
lean_dec_ref_known(v___x_385_, 2);
v___x_388_ = lean_unsigned_to_nat(1u);
v___x_389_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_378_, v___x_388_, v_a_387_);
if (lean_ptr_tag(v___x_389_) == 0)
{
lean_object* v_a_390_; lean_object* v_a_391_; lean_object* v___y_393_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v_a_390_ = lean_ctor_get(v___x_389_, 0);
lean_inc(v_a_390_);
v_a_391_ = lean_ctor_get(v___x_389_, 1);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_389_, 2);
v___x_406_ = l_Lean_Syntax_getArgs(v_a_390_);
lean_dec(v_a_390_);
v___x_407_ = lean_array_get_size(v___x_406_);
v___x_408_ = lean_nat_dec_lt(v___x_381_, v___x_407_);
if (v___x_408_ == 0)
{
lean_object* v___x_409_; 
lean_dec_ref(v___x_406_);
v___x_409_ = lean_box(0);
v___y_393_ = v___x_409_;
goto v___jp_392_;
}
else
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = lean_array_fget(v___x_406_, v___x_381_);
lean_dec_ref(v___x_406_);
v___x_411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
v___y_393_ = v___x_411_;
goto v___jp_392_;
}
v___jp_392_:
{
lean_object* v___x_394_; 
v___x_394_ = l_Lean_Fmt_fmt_x3f(v___y_393_, v_a_379_, v_a_391_);
if (lean_ptr_tag(v___x_394_) == 0)
{
lean_object* v_a_395_; lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_405_; 
v_a_395_ = lean_ctor_get(v___x_394_, 0);
v_a_396_ = lean_ctor_get(v___x_394_, 1);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_405_ == 0)
{
v___x_398_ = v___x_394_;
v_isShared_399_ = v_isSharedCheck_405_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_inc(v_a_395_);
lean_dec(v___x_394_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_405_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_400_ = 2;
v___x_401_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_386_, v_a_395_, v___x_400_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_401_);
v___x_403_ = v___x_398_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_a_396_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
else
{
lean_dec(v_a_386_);
return v___x_394_;
}
}
}
else
{
lean_object* v_a_412_; lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
lean_dec(v_a_386_);
v_a_412_ = lean_ctor_get(v___x_389_, 0);
v_a_413_ = lean_ctor_get(v___x_389_, 1);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_389_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_389_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_inc(v_a_412_);
lean_dec(v___x_389_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_a_412_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_a_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
else
{
return v___x_385_;
}
}
else
{
lean_object* v_a_421_; lean_object* v_a_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_429_; 
v_a_421_ = lean_ctor_get(v___x_382_, 0);
v_a_422_ = lean_ctor_get(v___x_382_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_429_ == 0)
{
v___x_424_ = v___x_382_;
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_a_422_);
lean_inc(v_a_421_);
lean_dec(v___x_382_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_427_; 
if (v_isShared_425_ == 0)
{
v___x_427_ = v___x_424_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v_a_421_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_a_422_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBwd___boxed(lean_object* v_stx_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Lean_Fmt_fmtGrindBwd(v_stx_430_, v_a_431_, v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_stx_430_);
return v_res_433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1(){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_446_ = l_Lean_Fmt_fmtAttribute;
v___x_447_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__1));
v___x_448_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___closed__3));
v___x_449_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBwd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_446_, v___x_447_, v___x_448_, v___x_449_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___boxed(lean_object* v_a_452_){
_start:
{
lean_object* v_res_453_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1();
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDef(lean_object* v_stx_454_, lean_object* v_a_455_, lean_object* v_a_456_){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_454_, v___x_457_, v_a_456_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v_a_459_; lean_object* v_a_460_; lean_object* v___x_461_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_459_);
v_a_460_ = lean_ctor_get(v___x_458_, 1);
lean_inc(v_a_460_);
lean_dec_ref_known(v___x_458_, 2);
v___x_461_ = l_Lean_Fmt_fmtAtomic(v_a_459_, v_a_455_, v_a_460_);
if (lean_ptr_tag(v___x_461_) == 0)
{
lean_object* v_a_462_; lean_object* v_a_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v_a_462_ = lean_ctor_get(v___x_461_, 0);
lean_inc(v_a_462_);
v_a_463_ = lean_ctor_get(v___x_461_, 1);
lean_inc(v_a_463_);
lean_dec_ref_known(v___x_461_, 2);
v___x_464_ = lean_unsigned_to_nat(1u);
v___x_465_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_454_, v___x_464_, v_a_463_);
if (lean_ptr_tag(v___x_465_) == 0)
{
lean_object* v_a_466_; lean_object* v_a_467_; lean_object* v___y_469_; lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v_a_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_a_466_);
v_a_467_ = lean_ctor_get(v___x_465_, 1);
lean_inc(v_a_467_);
lean_dec_ref_known(v___x_465_, 2);
v___x_482_ = l_Lean_Syntax_getArgs(v_a_466_);
lean_dec(v_a_466_);
v___x_483_ = lean_array_get_size(v___x_482_);
v___x_484_ = lean_nat_dec_lt(v___x_457_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; 
lean_dec_ref(v___x_482_);
v___x_485_ = lean_box(0);
v___y_469_ = v___x_485_;
goto v___jp_468_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_array_fget(v___x_482_, v___x_457_);
lean_dec_ref(v___x_482_);
v___x_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
v___y_469_ = v___x_487_;
goto v___jp_468_;
}
v___jp_468_:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_Fmt_fmt_x3f(v___y_469_, v_a_455_, v_a_467_);
if (lean_ptr_tag(v___x_470_) == 0)
{
lean_object* v_a_471_; lean_object* v_a_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_481_; 
v_a_471_ = lean_ctor_get(v___x_470_, 0);
v_a_472_ = lean_ctor_get(v___x_470_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_470_);
if (v_isSharedCheck_481_ == 0)
{
v___x_474_ = v___x_470_;
v_isShared_475_ = v_isSharedCheck_481_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_a_472_);
lean_inc(v_a_471_);
lean_dec(v___x_470_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_481_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
uint8_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_479_; 
v___x_476_ = 2;
v___x_477_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_462_, v_a_471_, v___x_476_);
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 0, v___x_477_);
v___x_479_ = v___x_474_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_a_472_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
else
{
lean_dec(v_a_462_);
return v___x_470_;
}
}
}
else
{
lean_object* v_a_488_; lean_object* v_a_489_; lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_496_; 
lean_dec(v_a_462_);
v_a_488_ = lean_ctor_get(v___x_465_, 0);
v_a_489_ = lean_ctor_get(v___x_465_, 1);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_496_ == 0)
{
v___x_491_ = v___x_465_;
v_isShared_492_ = v_isSharedCheck_496_;
goto v_resetjp_490_;
}
else
{
lean_inc(v_a_489_);
lean_inc(v_a_488_);
lean_dec(v___x_465_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_496_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v___x_494_; 
if (v_isShared_492_ == 0)
{
v___x_494_ = v___x_491_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v_a_488_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_a_489_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
return v___x_494_;
}
}
}
}
else
{
return v___x_461_;
}
}
else
{
lean_object* v_a_497_; lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
v_a_497_ = lean_ctor_get(v___x_458_, 0);
v_a_498_ = lean_ctor_get(v___x_458_, 1);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_458_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_inc(v_a_497_);
lean_dec(v___x_458_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_497_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDef___boxed(lean_object* v_stx_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_Fmt_fmtGrindDef(v_stx_506_, v_a_507_, v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_stx_506_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1(){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_522_ = l_Lean_Fmt_fmtAttribute;
v___x_523_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__1));
v___x_524_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___closed__3));
v___x_525_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindDef___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_522_, v___x_523_, v___x_524_, v___x_525_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___boxed(lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1();
v_res_529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_529_, 0, _res.v0);
}
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesEager(lean_object* v_x_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCasesEager___closed__1));
lean_inc(v_x_536_);
v___x_540_ = l_Lean_Syntax_isOfKind(v_x_536_, v___x_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; lean_object* v___x_542_; 
lean_dec(v_x_536_);
v___x_541_ = l_Lean_Fmt_Error_partialFormatter;
v___x_542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_542_, 0, v___x_541_);
lean_ctor_set(v___x_542_, 1, v_a_538_);
return v___x_542_;
}
else
{
lean_object* v___x_543_; lean_object* v_casesTk_544_; lean_object* v___x_545_; 
v___x_543_ = lean_unsigned_to_nat(0u);
v_casesTk_544_ = l_Lean_Syntax_getArg(v_x_536_, v___x_543_);
v___x_545_ = l_Lean_Fmt_fmt(v_casesTk_544_, v_a_537_, v_a_538_);
if (lean_ptr_tag(v___x_545_) == 0)
{
lean_object* v_a_546_; lean_object* v_a_547_; lean_object* v___x_548_; lean_object* v_eagerTk_549_; lean_object* v___x_550_; 
v_a_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_546_);
v_a_547_ = lean_ctor_get(v___x_545_, 1);
lean_inc(v_a_547_);
lean_dec_ref_known(v___x_545_, 2);
v___x_548_ = lean_unsigned_to_nat(1u);
v_eagerTk_549_ = l_Lean_Syntax_getArg(v_x_536_, v___x_548_);
lean_dec(v_x_536_);
v___x_550_ = l_Lean_Fmt_fmt(v_eagerTk_549_, v_a_537_, v_a_547_);
if (lean_ptr_tag(v___x_550_) == 0)
{
lean_object* v_a_551_; lean_object* v_a_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_564_; 
v_a_551_ = lean_ctor_get(v___x_550_, 0);
v_a_552_ = lean_ctor_get(v___x_550_, 1);
v_isSharedCheck_564_ = !lean_is_exclusive(v___x_550_);
if (v_isSharedCheck_564_ == 0)
{
v___x_554_ = v___x_550_;
v_isShared_555_ = v_isSharedCheck_564_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_a_552_);
lean_inc(v_a_551_);
lean_dec(v___x_550_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_564_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_556_ = lean_unsigned_to_nat(2u);
v___x_557_ = lean_mk_empty_array_with_capacity(v___x_556_);
v___x_558_ = lean_array_push(v___x_557_, v_a_546_);
v___x_559_ = lean_array_push(v___x_558_, v_a_551_);
v___x_560_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_559_);
lean_dec_ref(v___x_559_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___x_560_);
v___x_562_ = v___x_554_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_a_552_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
else
{
lean_dec(v_a_546_);
return v___x_550_;
}
}
else
{
lean_dec(v_x_536_);
return v___x_545_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesEager___boxed(lean_object* v_x_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_Fmt_fmtGrindCasesEager(v_x_565_, v_a_566_, v_a_567_);
lean_dec_ref(v_a_566_);
return v_res_568_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1(){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_575_ = l_Lean_Fmt_fmtAttribute;
v___x_576_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCasesEager___closed__1));
v___x_577_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___closed__1));
v___x_578_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindCasesEager___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_575_, v___x_576_, v___x_577_, v___x_578_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___boxed(lean_object* v_a_581_){
_start:
{
lean_object* v_res_582_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1();
v_res_582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_582_, 0, _res.v0);
}
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHomFallback(lean_object* v_x_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHomFallback___closed__1));
lean_inc(v_x_589_);
v___x_593_ = l_Lean_Syntax_isOfKind(v_x_589_, v___x_592_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; 
lean_dec(v_x_589_);
v___x_594_ = l_Lean_Fmt_Error_partialFormatter;
v___x_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
lean_ctor_set(v___x_595_, 1, v_a_591_);
return v___x_595_;
}
else
{
lean_object* v___x_596_; lean_object* v_homTk_597_; lean_object* v___x_598_; 
v___x_596_ = lean_unsigned_to_nat(0u);
v_homTk_597_ = l_Lean_Syntax_getArg(v_x_589_, v___x_596_);
v___x_598_ = l_Lean_Fmt_fmt(v_homTk_597_, v_a_590_, v_a_591_);
if (lean_ptr_tag(v___x_598_) == 0)
{
lean_object* v_a_599_; lean_object* v_a_600_; lean_object* v___x_601_; lean_object* v_fallbackTk_602_; lean_object* v___x_603_; 
v_a_599_ = lean_ctor_get(v___x_598_, 0);
lean_inc(v_a_599_);
v_a_600_ = lean_ctor_get(v___x_598_, 1);
lean_inc(v_a_600_);
lean_dec_ref_known(v___x_598_, 2);
v___x_601_ = lean_unsigned_to_nat(1u);
v_fallbackTk_602_ = l_Lean_Syntax_getArg(v_x_589_, v___x_601_);
lean_dec(v_x_589_);
v___x_603_ = l_Lean_Fmt_fmt(v_fallbackTk_602_, v_a_590_, v_a_600_);
if (lean_ptr_tag(v___x_603_) == 0)
{
lean_object* v_a_604_; lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_617_; 
v_a_604_ = lean_ctor_get(v___x_603_, 0);
v_a_605_ = lean_ctor_get(v___x_603_, 1);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_617_ == 0)
{
v___x_607_ = v___x_603_;
v_isShared_608_ = v_isSharedCheck_617_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_inc(v_a_604_);
lean_dec(v___x_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_617_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_615_; 
v___x_609_ = lean_unsigned_to_nat(2u);
v___x_610_ = lean_mk_empty_array_with_capacity(v___x_609_);
v___x_611_ = lean_array_push(v___x_610_, v_a_599_);
v___x_612_ = lean_array_push(v___x_611_, v_a_604_);
v___x_613_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_612_);
lean_dec_ref(v___x_612_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_613_);
v___x_615_ = v___x_607_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_a_605_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
return v___x_615_;
}
}
}
else
{
lean_dec(v_a_599_);
return v___x_603_;
}
}
else
{
lean_dec(v_x_589_);
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHomFallback___boxed(lean_object* v_x_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Lean_Fmt_fmtGrindHomFallback(v_x_618_, v_a_619_, v_a_620_);
lean_dec_ref(v_a_619_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1(){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_628_ = l_Lean_Fmt_fmtAttribute;
v___x_629_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHomFallback___closed__1));
v___x_630_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___closed__1));
v___x_631_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindHomFallback___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_628_, v___x_629_, v___x_630_, v___x_631_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___boxed(lean_object* v_a_634_){
_start:
{
lean_object* v_res_635_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1();
v_res_635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_635_, 0, _res.v0);
}
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNorm(lean_object* v_stx_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_636_, v___x_639_, v_a_638_);
if (lean_ptr_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v_a_642_; lean_object* v___x_643_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_a_641_);
v_a_642_ = lean_ctor_get(v___x_640_, 1);
lean_inc(v_a_642_);
lean_dec_ref_known(v___x_640_, 2);
v___x_643_ = l_Lean_Fmt_fmt(v_a_641_, v_a_637_, v_a_642_);
if (lean_ptr_tag(v___x_643_) == 0)
{
lean_object* v_a_644_; lean_object* v_a_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_707_; 
v_a_644_ = lean_ctor_get(v___x_643_, 0);
v_a_645_ = lean_ctor_get(v___x_643_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_707_ == 0)
{
v___x_647_ = v___x_643_;
v_isShared_648_ = v_isSharedCheck_707_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_a_645_);
lean_inc(v_a_644_);
lean_dec(v___x_643_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_707_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___y_650_; lean_object* v_arrow_x3f_651_; lean_object* v___y_652_; lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = lean_unsigned_to_nat(1u);
v___x_663_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_636_, v___x_662_, v_a_645_);
if (lean_ptr_tag(v___x_663_) == 0)
{
lean_object* v_a_664_; lean_object* v_a_665_; lean_object* v___y_667_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_a_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_a_664_);
v_a_665_ = lean_ctor_get(v___x_663_, 1);
lean_inc(v_a_665_);
lean_dec_ref_known(v___x_663_, 2);
v___x_692_ = l_Lean_Syntax_getArgs(v_a_664_);
lean_dec(v_a_664_);
v___x_693_ = lean_array_get_size(v___x_692_);
v___x_694_ = lean_nat_dec_lt(v___x_639_, v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; 
lean_dec_ref(v___x_692_);
v___x_695_ = lean_box(0);
v___y_667_ = v___x_695_;
goto v___jp_666_;
}
else
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = lean_array_fget(v___x_692_, v___x_639_);
lean_dec_ref(v___x_692_);
v___x_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
v___y_667_ = v___x_697_;
goto v___jp_666_;
}
v___jp_666_:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_Fmt_fmt_x3f(v___y_667_, v_a_637_, v_a_665_);
if (lean_ptr_tag(v___x_668_) == 0)
{
lean_object* v_a_669_; lean_object* v_a_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v_a_669_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_a_669_);
v_a_670_ = lean_ctor_get(v___x_668_, 1);
lean_inc(v_a_670_);
lean_dec_ref_known(v___x_668_, 2);
v___x_671_ = lean_unsigned_to_nat(2u);
v___x_672_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_636_, v___x_671_, v_a_670_);
if (lean_ptr_tag(v___x_672_) == 0)
{
lean_object* v_a_673_; lean_object* v_a_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_a_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_a_673_);
v_a_674_ = lean_ctor_get(v___x_672_, 1);
lean_inc(v_a_674_);
lean_dec_ref_known(v___x_672_, 2);
v___x_675_ = l_Lean_Syntax_getArgs(v_a_673_);
lean_dec(v_a_673_);
v___x_676_ = lean_array_get_size(v___x_675_);
v___x_677_ = lean_nat_dec_lt(v___x_639_, v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; 
lean_dec_ref(v___x_675_);
v___x_678_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_650_ = v_a_669_;
v_arrow_x3f_651_ = v___x_678_;
v___y_652_ = v_a_674_;
goto v___jp_649_;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = lean_array_fget(v___x_675_, v___x_639_);
lean_dec_ref(v___x_675_);
v___x_680_ = l_Lean_Fmt_fmtAtomic(v___x_679_, v_a_637_, v_a_674_);
if (lean_ptr_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; lean_object* v_a_682_; 
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
v_a_682_ = lean_ctor_get(v___x_680_, 1);
lean_inc(v_a_682_);
lean_dec_ref_known(v___x_680_, 2);
v___y_650_ = v_a_669_;
v_arrow_x3f_651_ = v_a_681_;
v___y_652_ = v_a_682_;
goto v___jp_649_;
}
else
{
lean_dec(v_a_669_);
lean_del_object(v___x_647_);
lean_dec(v_a_644_);
return v___x_680_;
}
}
}
else
{
lean_object* v_a_683_; lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_691_; 
lean_dec(v_a_669_);
lean_del_object(v___x_647_);
lean_dec(v_a_644_);
v_a_683_ = lean_ctor_get(v___x_672_, 0);
v_a_684_ = lean_ctor_get(v___x_672_, 1);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_691_ == 0)
{
v___x_686_ = v___x_672_;
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_inc(v_a_683_);
lean_dec(v___x_672_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_689_; 
if (v_isShared_687_ == 0)
{
v___x_689_ = v___x_686_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_683_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_a_684_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
else
{
lean_del_object(v___x_647_);
lean_dec(v_a_644_);
return v___x_668_;
}
}
}
else
{
lean_object* v_a_698_; lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
lean_del_object(v___x_647_);
lean_dec(v_a_644_);
v_a_698_ = lean_ctor_get(v___x_663_, 0);
v_a_699_ = lean_ctor_get(v___x_663_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_663_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v___x_663_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_inc(v_a_698_);
lean_dec(v___x_663_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_698_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_a_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
v___jp_649_:
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_653_ = lean_unsigned_to_nat(3u);
v___x_654_ = lean_mk_empty_array_with_capacity(v___x_653_);
v___x_655_ = lean_array_push(v___x_654_, v_a_644_);
v___x_656_ = lean_array_push(v___x_655_, v___y_650_);
v___x_657_ = lean_array_push(v___x_656_, v_arrow_x3f_651_);
v___x_658_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_657_);
lean_dec_ref(v___x_657_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 1, v___y_652_);
lean_ctor_set(v___x_647_, 0, v___x_658_);
v___x_660_ = v___x_647_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v___y_652_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
else
{
return v___x_643_;
}
}
else
{
lean_object* v_a_708_; lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_716_; 
v_a_708_ = lean_ctor_get(v___x_640_, 0);
v_a_709_ = lean_ctor_get(v___x_640_, 1);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_716_ == 0)
{
v___x_711_ = v___x_640_;
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_inc(v_a_708_);
lean_dec(v___x_640_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_714_; 
if (v_isShared_712_ == 0)
{
v___x_714_ = v___x_711_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_a_708_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_a_709_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNorm___boxed(lean_object* v_stx_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Lean_Fmt_fmtGrindNorm(v_stx_717_, v_a_718_, v_a_719_);
lean_dec_ref(v_a_718_);
lean_dec(v_stx_717_);
return v_res_720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1(){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_733_ = l_Lean_Fmt_fmtAttribute;
v___x_734_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__1));
v___x_735_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___closed__3));
v___x_736_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNorm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_733_, v___x_734_, v___x_735_, v___x_736_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___boxed(lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1();
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSym(lean_object* v_x_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSym___closed__1));
lean_inc(v_x_747_);
v___x_751_ = l_Lean_Syntax_isOfKind(v_x_747_, v___x_750_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; lean_object* v___x_753_; 
lean_dec(v_x_747_);
v___x_752_ = l_Lean_Fmt_Error_partialFormatter;
v___x_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
lean_ctor_set(v___x_753_, 1, v_a_749_);
return v___x_753_;
}
else
{
lean_object* v___x_754_; lean_object* v_symbolTk_755_; lean_object* v___x_756_; 
v___x_754_ = lean_unsigned_to_nat(0u);
v_symbolTk_755_ = l_Lean_Syntax_getArg(v_x_747_, v___x_754_);
v___x_756_ = l_Lean_Fmt_fmt(v_symbolTk_755_, v_a_748_, v_a_749_);
if (lean_ptr_tag(v___x_756_) == 0)
{
lean_object* v_a_757_; lean_object* v_a_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_a_757_ = lean_ctor_get(v___x_756_, 0);
lean_inc(v_a_757_);
v_a_758_ = lean_ctor_get(v___x_756_, 1);
lean_inc(v_a_758_);
lean_dec_ref_known(v___x_756_, 2);
v___x_759_ = lean_unsigned_to_nat(1u);
v___x_760_ = l_Lean_Syntax_getArg(v_x_747_, v___x_759_);
lean_dec(v_x_747_);
v___x_761_ = l_Lean_Fmt_fmt(v___x_760_, v_a_748_, v_a_758_);
if (lean_ptr_tag(v___x_761_) == 0)
{
lean_object* v_a_762_; lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_777_; 
v_a_762_ = lean_ctor_get(v___x_761_, 0);
v_a_763_ = lean_ctor_get(v___x_761_, 1);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_761_);
if (v_isSharedCheck_777_ == 0)
{
v___x_765_ = v___x_761_;
v_isShared_766_ = v_isSharedCheck_777_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_inc(v_a_762_);
lean_dec(v___x_761_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_777_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; uint8_t v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_775_; 
v___x_767_ = lean_unsigned_to_nat(2u);
v___x_768_ = lean_mk_empty_array_with_capacity(v___x_767_);
v___x_769_ = lean_array_push(v___x_768_, v_a_757_);
v___x_770_ = lean_array_push(v___x_769_, v_a_762_);
v___x_771_ = 0;
v___x_772_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_772_, 0, v___x_751_);
lean_ctor_set_uint8(v___x_772_, 1, v___x_771_);
lean_ctor_set_uint8(v___x_772_, 2, v___x_771_);
lean_ctor_set_uint8(v___x_772_, 3, v___x_771_);
v___x_773_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_770_, v___x_772_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v___x_773_);
v___x_775_ = v___x_765_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_a_763_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
else
{
lean_dec(v_a_757_);
return v___x_761_;
}
}
else
{
lean_dec(v_x_747_);
return v___x_756_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSym___boxed(lean_object* v_x_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_Fmt_fmtGrindSym(v_x_778_, v_a_779_, v_a_780_);
lean_dec_ref(v_a_779_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1(){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_788_ = l_Lean_Fmt_fmtAttribute;
v___x_789_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSym___closed__1));
v___x_790_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___closed__1));
v___x_791_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSym___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_788_, v___x_789_, v___x_790_, v___x_791_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___boxed(lean_object* v_a_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1();
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMod(lean_object* v_x_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_805_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_x_802_);
v___x_806_ = l_Lean_Syntax_isOfKind(v_x_802_, v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_x_802_);
v___x_807_ = l_Lean_Fmt_Error_partialFormatter;
v___x_808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
lean_ctor_set(v___x_808_, 1, v_a_804_);
return v___x_808_;
}
else
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_809_ = lean_unsigned_to_nat(0u);
v___x_810_ = l_Lean_Syntax_getArg(v_x_802_, v___x_809_);
lean_dec(v_x_802_);
v___x_811_ = l_Lean_Fmt_fmt(v___x_810_, v_a_803_, v_a_804_);
return v___x_811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMod___boxed(lean_object* v_x_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l_Lean_Fmt_fmtGrindMod(v_x_812_, v_a_813_, v_a_814_);
lean_dec_ref(v_a_813_);
return v_res_815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1(){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_822_ = l_Lean_Fmt_fmtAttribute;
v___x_823_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
v___x_824_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___closed__1));
v___x_825_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindMod___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_822_, v___x_823_, v___x_824_, v___x_825_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___boxed(lean_object* v_a_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1();
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAttr(lean_object* v_x_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_839_; uint8_t v___x_840_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; 
v___x_839_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAttr___closed__1));
lean_inc(v_x_836_);
v___x_840_ = l_Lean_Syntax_isOfKind(v_x_836_, v___x_839_);
if (v___x_840_ == 0)
{
lean_object* v___x_863_; lean_object* v___x_864_; 
lean_dec(v_x_836_);
v___x_863_ = l_Lean_Fmt_Error_partialFormatter;
v___x_864_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v_a_838_);
return v___x_864_;
}
else
{
lean_object* v___x_865_; lean_object* v_grindTk_866_; lean_object* v_mod_x3f_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_865_ = lean_unsigned_to_nat(0u);
v_grindTk_866_ = l_Lean_Syntax_getArg(v_x_836_, v___x_865_);
v___x_885_ = lean_unsigned_to_nat(1u);
v___x_886_ = l_Lean_Syntax_getArg(v_x_836_, v___x_885_);
lean_dec(v_x_836_);
v___x_887_ = l_Lean_Syntax_isNone(v___x_886_);
if (v___x_887_ == 0)
{
uint8_t v___x_888_; 
lean_inc(v___x_886_);
v___x_888_ = l_Lean_Syntax_matchesNull(v___x_886_, v___x_885_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; lean_object* v___x_890_; 
lean_dec(v___x_886_);
lean_dec(v_grindTk_866_);
v___x_889_ = l_Lean_Fmt_Error_partialFormatter;
v___x_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
lean_ctor_set(v___x_890_, 1, v_a_838_);
return v___x_890_;
}
else
{
lean_object* v_mod_x3f_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v_mod_x3f_891_ = l_Lean_Syntax_getArg(v___x_886_, v___x_865_);
lean_dec(v___x_886_);
v___x_892_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_891_);
v___x_893_ = l_Lean_Syntax_isOfKind(v_mod_x3f_891_, v___x_892_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; lean_object* v___x_895_; 
lean_dec(v_mod_x3f_891_);
lean_dec(v_grindTk_866_);
v___x_894_ = l_Lean_Fmt_Error_partialFormatter;
v___x_895_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
lean_ctor_set(v___x_895_, 1, v_a_838_);
return v___x_895_;
}
else
{
lean_object* v___x_896_; 
v___x_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_896_, 0, v_mod_x3f_891_);
v_mod_x3f_868_ = v___x_896_;
v___y_869_ = v_a_837_;
v___y_870_ = v_a_838_;
goto v___jp_867_;
}
}
}
else
{
lean_object* v___x_897_; 
lean_dec(v___x_886_);
v___x_897_ = lean_box(0);
v_mod_x3f_868_ = v___x_897_;
v___y_869_ = v_a_837_;
v___y_870_ = v_a_838_;
goto v___jp_867_;
}
v___jp_867_:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_Fmt_fmt(v_grindTk_866_, v___y_869_, v___y_870_);
if (lean_ptr_tag(v___x_871_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_868_))
{
lean_object* v_a_875_; lean_object* v_a_876_; lean_object* v_val_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_884_; 
v_a_875_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_875_);
v_a_876_ = lean_ctor_get(v___x_871_, 1);
lean_inc(v_a_876_);
lean_dec_ref_known(v___x_871_, 2);
v_val_877_ = lean_ctor_get(v_mod_x3f_868_, 0);
v_isSharedCheck_884_ = !lean_is_exclusive(v_mod_x3f_868_);
if (v_isSharedCheck_884_ == 0)
{
v___x_879_ = v_mod_x3f_868_;
v_isShared_880_ = v_isSharedCheck_884_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_val_877_);
lean_dec(v_mod_x3f_868_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_884_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_882_; 
if (v_isShared_880_ == 0)
{
v___x_882_ = v___x_879_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_val_877_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
v___y_842_ = v_a_876_;
v___y_843_ = v___y_869_;
v___y_844_ = v_a_875_;
v___y_845_ = v___x_882_;
goto v___jp_841_;
}
}
}
else
{
lean_object* v_a_872_; lean_object* v_a_873_; lean_object* v___x_874_; 
v_a_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_872_);
v_a_873_ = lean_ctor_get(v___x_871_, 1);
lean_inc(v_a_873_);
lean_dec_ref_known(v___x_871_, 2);
v___x_874_ = lean_box(0);
v___y_842_ = v_a_873_;
v___y_843_ = v___y_869_;
v___y_844_ = v_a_872_;
v___y_845_ = v___x_874_;
goto v___jp_841_;
}
}
else
{
lean_dec(v_mod_x3f_868_);
return v___x_871_;
}
}
}
v___jp_841_:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_Fmt_fmt_x3f(v___y_845_, v___y_843_, v___y_842_);
if (lean_ptr_tag(v___x_846_) == 0)
{
lean_object* v_a_847_; lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_862_; 
v_a_847_ = lean_ctor_get(v___x_846_, 0);
v_a_848_ = lean_ctor_get(v___x_846_, 1);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_846_);
if (v_isSharedCheck_862_ == 0)
{
v___x_850_ = v___x_846_;
v_isShared_851_ = v_isSharedCheck_862_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_inc(v_a_847_);
lean_dec(v___x_846_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_862_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; uint8_t v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_860_; 
v___x_852_ = lean_unsigned_to_nat(2u);
v___x_853_ = lean_mk_empty_array_with_capacity(v___x_852_);
v___x_854_ = lean_array_push(v___x_853_, v___y_844_);
v___x_855_ = lean_array_push(v___x_854_, v_a_847_);
v___x_856_ = 0;
v___x_857_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_857_, 0, v___x_840_);
lean_ctor_set_uint8(v___x_857_, 1, v___x_856_);
lean_ctor_set_uint8(v___x_857_, 2, v___x_856_);
lean_ctor_set_uint8(v___x_857_, 3, v___x_856_);
v___x_858_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_855_, v___x_857_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_858_);
v___x_860_ = v___x_850_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v___x_858_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v_a_848_);
v___x_860_ = v_reuseFailAlloc_861_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
return v___x_860_;
}
}
}
else
{
lean_dec_ref(v___y_844_);
return v___x_846_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAttr___boxed(lean_object* v_x_898_, lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_Lean_Fmt_fmtGrindAttr(v_x_898_, v_a_899_, v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1(){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_908_ = l_Lean_Fmt_fmtAttribute;
v___x_909_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAttr___closed__1));
v___x_910_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___closed__1));
v___x_911_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_908_, v___x_909_, v___x_910_, v___x_911_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___boxed(lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1();
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangAttr(lean_object* v_x_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v___x_925_; uint8_t v___x_926_; lean_object* v___y_928_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_931_; 
v___x_925_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBangAttr___closed__1));
lean_inc(v_x_922_);
v___x_926_ = l_Lean_Syntax_isOfKind(v_x_922_, v___x_925_);
if (v___x_926_ == 0)
{
lean_object* v___x_949_; lean_object* v___x_950_; 
lean_dec(v_x_922_);
v___x_949_ = l_Lean_Fmt_Error_partialFormatter;
v___x_950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
lean_ctor_set(v___x_950_, 1, v_a_924_);
return v___x_950_;
}
else
{
lean_object* v___x_951_; lean_object* v_grindTk_952_; lean_object* v_mod_x3f_954_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___x_971_; lean_object* v___x_972_; uint8_t v___x_973_; 
v___x_951_ = lean_unsigned_to_nat(0u);
v_grindTk_952_ = l_Lean_Syntax_getArg(v_x_922_, v___x_951_);
v___x_971_ = lean_unsigned_to_nat(1u);
v___x_972_ = l_Lean_Syntax_getArg(v_x_922_, v___x_971_);
lean_dec(v_x_922_);
v___x_973_ = l_Lean_Syntax_isNone(v___x_972_);
if (v___x_973_ == 0)
{
uint8_t v___x_974_; 
lean_inc(v___x_972_);
v___x_974_ = l_Lean_Syntax_matchesNull(v___x_972_, v___x_971_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec(v___x_972_);
lean_dec(v_grindTk_952_);
v___x_975_ = l_Lean_Fmt_Error_partialFormatter;
v___x_976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v_a_924_);
return v___x_976_;
}
else
{
lean_object* v_mod_x3f_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v_mod_x3f_977_ = l_Lean_Syntax_getArg(v___x_972_, v___x_951_);
lean_dec(v___x_972_);
v___x_978_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_977_);
v___x_979_ = l_Lean_Syntax_isOfKind(v_mod_x3f_977_, v___x_978_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec(v_mod_x3f_977_);
lean_dec(v_grindTk_952_);
v___x_980_ = l_Lean_Fmt_Error_partialFormatter;
v___x_981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v_a_924_);
return v___x_981_;
}
else
{
lean_object* v___x_982_; 
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v_mod_x3f_977_);
v_mod_x3f_954_ = v___x_982_;
v___y_955_ = v_a_923_;
v___y_956_ = v_a_924_;
goto v___jp_953_;
}
}
}
else
{
lean_object* v___x_983_; 
lean_dec(v___x_972_);
v___x_983_ = lean_box(0);
v_mod_x3f_954_ = v___x_983_;
v___y_955_ = v_a_923_;
v___y_956_ = v_a_924_;
goto v___jp_953_;
}
v___jp_953_:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_Fmt_fmt(v_grindTk_952_, v___y_955_, v___y_956_);
if (lean_ptr_tag(v___x_957_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_954_))
{
lean_object* v_a_961_; lean_object* v_a_962_; lean_object* v_val_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
v_a_961_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_a_961_);
v_a_962_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_a_962_);
lean_dec_ref_known(v___x_957_, 2);
v_val_963_ = lean_ctor_get(v_mod_x3f_954_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v_mod_x3f_954_);
if (v_isSharedCheck_970_ == 0)
{
v___x_965_ = v_mod_x3f_954_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_val_963_);
lean_dec(v_mod_x3f_954_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_val_963_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
v___y_928_ = v___y_955_;
v___y_929_ = v_a_961_;
v___y_930_ = v_a_962_;
v___y_931_ = v___x_968_;
goto v___jp_927_;
}
}
}
else
{
lean_object* v_a_958_; lean_object* v_a_959_; lean_object* v___x_960_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_a_958_);
v_a_959_ = lean_ctor_get(v___x_957_, 1);
lean_inc(v_a_959_);
lean_dec_ref_known(v___x_957_, 2);
v___x_960_ = lean_box(0);
v___y_928_ = v___y_955_;
v___y_929_ = v_a_958_;
v___y_930_ = v_a_959_;
v___y_931_ = v___x_960_;
goto v___jp_927_;
}
}
else
{
lean_dec(v_mod_x3f_954_);
return v___x_957_;
}
}
}
v___jp_927_:
{
lean_object* v___x_932_; 
v___x_932_ = l_Lean_Fmt_fmt_x3f(v___y_931_, v___y_928_, v___y_930_);
if (lean_ptr_tag(v___x_932_) == 0)
{
lean_object* v_a_933_; lean_object* v_a_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_948_; 
v_a_933_ = lean_ctor_get(v___x_932_, 0);
v_a_934_ = lean_ctor_get(v___x_932_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_932_);
if (v_isSharedCheck_948_ == 0)
{
v___x_936_ = v___x_932_;
v_isShared_937_ = v_isSharedCheck_948_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_a_934_);
lean_inc(v_a_933_);
lean_dec(v___x_932_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_948_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; uint8_t v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v___x_938_ = lean_unsigned_to_nat(2u);
v___x_939_ = lean_mk_empty_array_with_capacity(v___x_938_);
v___x_940_ = lean_array_push(v___x_939_, v___y_929_);
v___x_941_ = lean_array_push(v___x_940_, v_a_933_);
v___x_942_ = 0;
v___x_943_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_943_, 0, v___x_926_);
lean_ctor_set_uint8(v___x_943_, 1, v___x_942_);
lean_ctor_set_uint8(v___x_943_, 2, v___x_942_);
lean_ctor_set_uint8(v___x_943_, 3, v___x_942_);
v___x_944_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_941_, v___x_943_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 0, v___x_944_);
v___x_946_ = v___x_936_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_a_934_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
else
{
lean_dec_ref(v___y_929_);
return v___x_932_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangAttr___boxed(lean_object* v_x_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l_Lean_Fmt_fmtGrindBangAttr(v_x_984_, v_a_985_, v_a_986_);
lean_dec_ref(v_a_985_);
return v_res_987_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1(){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_994_ = l_Lean_Fmt_fmtAttribute;
v___x_995_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBangAttr___closed__1));
v___x_996_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___closed__1));
v___x_997_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBangAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_994_, v___x_995_, v___x_996_, v___x_997_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___boxed(lean_object* v_a_1000_){
_start:
{
lean_object* v_res_1001_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1();
v_res_1001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1001_, 0, _res.v0);
}
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindQuestionAttr(lean_object* v_x_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_){
_start:
{
lean_object* v___x_1011_; uint8_t v___x_1012_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; 
v___x_1011_ = ((lean_object*)(l_Lean_Fmt_fmtGrindQuestionAttr___closed__1));
lean_inc(v_x_1008_);
v___x_1012_ = l_Lean_Syntax_isOfKind(v_x_1008_, v___x_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1035_; lean_object* v___x_1036_; 
lean_dec(v_x_1008_);
v___x_1035_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set(v___x_1036_, 1, v_a_1010_);
return v___x_1036_;
}
else
{
lean_object* v___x_1037_; lean_object* v_grindTk_1038_; lean_object* v_mod_x3f_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___x_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v___x_1037_ = lean_unsigned_to_nat(0u);
v_grindTk_1038_ = l_Lean_Syntax_getArg(v_x_1008_, v___x_1037_);
v___x_1057_ = lean_unsigned_to_nat(1u);
v___x_1058_ = l_Lean_Syntax_getArg(v_x_1008_, v___x_1057_);
lean_dec(v_x_1008_);
v___x_1059_ = l_Lean_Syntax_isNone(v___x_1058_);
if (v___x_1059_ == 0)
{
uint8_t v___x_1060_; 
lean_inc(v___x_1058_);
v___x_1060_ = l_Lean_Syntax_matchesNull(v___x_1058_, v___x_1057_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
lean_dec(v___x_1058_);
lean_dec(v_grindTk_1038_);
v___x_1061_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1062_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
lean_ctor_set(v___x_1062_, 1, v_a_1010_);
return v___x_1062_;
}
else
{
lean_object* v_mod_x3f_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v_mod_x3f_1063_ = l_Lean_Syntax_getArg(v___x_1058_, v___x_1037_);
lean_dec(v___x_1058_);
v___x_1064_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1063_);
v___x_1065_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
lean_dec(v_mod_x3f_1063_);
lean_dec(v_grindTk_1038_);
v___x_1066_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1066_);
lean_ctor_set(v___x_1067_, 1, v_a_1010_);
return v___x_1067_;
}
else
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1068_, 0, v_mod_x3f_1063_);
v_mod_x3f_1040_ = v___x_1068_;
v___y_1041_ = v_a_1009_;
v___y_1042_ = v_a_1010_;
goto v___jp_1039_;
}
}
}
else
{
lean_object* v___x_1069_; 
lean_dec(v___x_1058_);
v___x_1069_ = lean_box(0);
v_mod_x3f_1040_ = v___x_1069_;
v___y_1041_ = v_a_1009_;
v___y_1042_ = v_a_1010_;
goto v___jp_1039_;
}
v___jp_1039_:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_Fmt_fmt(v_grindTk_1038_, v___y_1041_, v___y_1042_);
if (lean_ptr_tag(v___x_1043_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1040_))
{
lean_object* v_a_1047_; lean_object* v_a_1048_; lean_object* v_val_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1056_; 
v_a_1047_ = lean_ctor_get(v___x_1043_, 0);
lean_inc(v_a_1047_);
v_a_1048_ = lean_ctor_get(v___x_1043_, 1);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___x_1043_, 2);
v_val_1049_ = lean_ctor_get(v_mod_x3f_1040_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_mod_x3f_1040_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1051_ = v_mod_x3f_1040_;
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_val_1049_);
lean_dec(v_mod_x3f_1040_);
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
v___y_1014_ = v_a_1048_;
v___y_1015_ = v_a_1047_;
v___y_1016_ = v___y_1041_;
v___y_1017_ = v___x_1054_;
goto v___jp_1013_;
}
}
}
else
{
lean_object* v_a_1044_; lean_object* v_a_1045_; lean_object* v___x_1046_; 
v_a_1044_ = lean_ctor_get(v___x_1043_, 0);
lean_inc(v_a_1044_);
v_a_1045_ = lean_ctor_get(v___x_1043_, 1);
lean_inc(v_a_1045_);
lean_dec_ref_known(v___x_1043_, 2);
v___x_1046_ = lean_box(0);
v___y_1014_ = v_a_1045_;
v___y_1015_ = v_a_1044_;
v___y_1016_ = v___y_1041_;
v___y_1017_ = v___x_1046_;
goto v___jp_1013_;
}
}
else
{
lean_dec(v_mod_x3f_1040_);
return v___x_1043_;
}
}
}
v___jp_1013_:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Lean_Fmt_fmt_x3f(v___y_1017_, v___y_1016_, v___y_1014_);
if (lean_ptr_tag(v___x_1018_) == 0)
{
lean_object* v_a_1019_; lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1034_; 
v_a_1019_ = lean_ctor_get(v___x_1018_, 0);
v_a_1020_ = lean_ctor_get(v___x_1018_, 1);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1018_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1022_ = v___x_1018_;
v_isShared_1023_ = v_isSharedCheck_1034_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_inc(v_a_1019_);
lean_dec(v___x_1018_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1034_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1032_; 
v___x_1024_ = lean_unsigned_to_nat(2u);
v___x_1025_ = lean_mk_empty_array_with_capacity(v___x_1024_);
v___x_1026_ = lean_array_push(v___x_1025_, v___y_1015_);
v___x_1027_ = lean_array_push(v___x_1026_, v_a_1019_);
v___x_1028_ = 0;
v___x_1029_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1029_, 0, v___x_1012_);
lean_ctor_set_uint8(v___x_1029_, 1, v___x_1028_);
lean_ctor_set_uint8(v___x_1029_, 2, v___x_1028_);
lean_ctor_set_uint8(v___x_1029_, 3, v___x_1028_);
v___x_1030_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1027_, v___x_1029_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 0, v___x_1030_);
v___x_1032_ = v___x_1022_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v___x_1030_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_a_1020_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
else
{
lean_dec_ref(v___y_1015_);
return v___x_1018_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindQuestionAttr___boxed(lean_object* v_x_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l_Lean_Fmt_fmtGrindQuestionAttr(v_x_1070_, v_a_1071_, v_a_1072_);
lean_dec_ref(v_a_1071_);
return v_res_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1(){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1080_ = l_Lean_Fmt_fmtAttribute;
v___x_1081_ = ((lean_object*)(l_Lean_Fmt_fmtGrindQuestionAttr___closed__1));
v___x_1082_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___closed__1));
v___x_1083_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindQuestionAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1080_, v___x_1081_, v___x_1082_, v___x_1083_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___boxed(lean_object* v_a_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1();
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr(lean_object* v_x_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v___x_1097_; uint8_t v___x_1098_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; 
v___x_1097_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1));
lean_inc(v_x_1094_);
v___x_1098_ = l_Lean_Syntax_isOfKind(v_x_1094_, v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
lean_dec(v_x_1094_);
v___x_1121_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
lean_ctor_set(v___x_1122_, 1, v_a_1096_);
return v___x_1122_;
}
else
{
lean_object* v___x_1123_; lean_object* v_grindTk_1124_; lean_object* v_mod_x3f_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1123_ = lean_unsigned_to_nat(0u);
v_grindTk_1124_ = l_Lean_Syntax_getArg(v_x_1094_, v___x_1123_);
v___x_1143_ = lean_unsigned_to_nat(1u);
v___x_1144_ = l_Lean_Syntax_getArg(v_x_1094_, v___x_1143_);
lean_dec(v_x_1094_);
v___x_1145_ = l_Lean_Syntax_isNone(v___x_1144_);
if (v___x_1145_ == 0)
{
uint8_t v___x_1146_; 
lean_inc(v___x_1144_);
v___x_1146_ = l_Lean_Syntax_matchesNull(v___x_1144_, v___x_1143_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
lean_dec(v___x_1144_);
lean_dec(v_grindTk_1124_);
v___x_1147_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set(v___x_1148_, 1, v_a_1096_);
return v___x_1148_;
}
else
{
lean_object* v_mod_x3f_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v_mod_x3f_1149_ = l_Lean_Syntax_getArg(v___x_1144_, v___x_1123_);
lean_dec(v___x_1144_);
v___x_1150_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1149_);
v___x_1151_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v_mod_x3f_1149_);
lean_dec(v_grindTk_1124_);
v___x_1152_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
lean_ctor_set(v___x_1153_, 1, v_a_1096_);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_mod_x3f_1149_);
v_mod_x3f_1126_ = v___x_1154_;
v___y_1127_ = v_a_1095_;
v___y_1128_ = v_a_1096_;
goto v___jp_1125_;
}
}
}
else
{
lean_object* v___x_1155_; 
lean_dec(v___x_1144_);
v___x_1155_ = lean_box(0);
v_mod_x3f_1126_ = v___x_1155_;
v___y_1127_ = v_a_1095_;
v___y_1128_ = v_a_1096_;
goto v___jp_1125_;
}
v___jp_1125_:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_Fmt_fmt(v_grindTk_1124_, v___y_1127_, v___y_1128_);
if (lean_ptr_tag(v___x_1129_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1126_))
{
lean_object* v_a_1133_; lean_object* v_a_1134_; lean_object* v_val_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1142_; 
v_a_1133_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1133_);
v_a_1134_ = lean_ctor_get(v___x_1129_, 1);
lean_inc(v_a_1134_);
lean_dec_ref_known(v___x_1129_, 2);
v_val_1135_ = lean_ctor_get(v_mod_x3f_1126_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_mod_x3f_1126_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1137_ = v_mod_x3f_1126_;
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_val_1135_);
lean_dec(v_mod_x3f_1126_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1140_; 
if (v_isShared_1138_ == 0)
{
v___x_1140_ = v___x_1137_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_val_1135_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
v___y_1100_ = v_a_1133_;
v___y_1101_ = v_a_1134_;
v___y_1102_ = v___y_1127_;
v___y_1103_ = v___x_1140_;
goto v___jp_1099_;
}
}
}
else
{
lean_object* v_a_1130_; lean_object* v_a_1131_; lean_object* v___x_1132_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
v_a_1131_ = lean_ctor_get(v___x_1129_, 1);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_1129_, 2);
v___x_1132_ = lean_box(0);
v___y_1100_ = v_a_1130_;
v___y_1101_ = v_a_1131_;
v___y_1102_ = v___y_1127_;
v___y_1103_ = v___x_1132_;
goto v___jp_1099_;
}
}
else
{
lean_dec(v_mod_x3f_1126_);
return v___x_1129_;
}
}
}
v___jp_1099_:
{
lean_object* v___x_1104_; 
v___x_1104_ = l_Lean_Fmt_fmt_x3f(v___y_1103_, v___y_1102_, v___y_1101_);
if (lean_ptr_tag(v___x_1104_) == 0)
{
lean_object* v_a_1105_; lean_object* v_a_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1120_; 
v_a_1105_ = lean_ctor_get(v___x_1104_, 0);
v_a_1106_ = lean_ctor_get(v___x_1104_, 1);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1108_ = v___x_1104_;
v_isShared_1109_ = v_isSharedCheck_1120_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_a_1106_);
lean_inc(v_a_1105_);
lean_dec(v___x_1104_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1120_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v___x_1110_ = lean_unsigned_to_nat(2u);
v___x_1111_ = lean_mk_empty_array_with_capacity(v___x_1110_);
v___x_1112_ = lean_array_push(v___x_1111_, v___y_1100_);
v___x_1113_ = lean_array_push(v___x_1112_, v_a_1105_);
v___x_1114_ = 0;
v___x_1115_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1115_, 0, v___x_1098_);
lean_ctor_set_uint8(v___x_1115_, 1, v___x_1114_);
lean_ctor_set_uint8(v___x_1115_, 2, v___x_1114_);
lean_ctor_set_uint8(v___x_1115_, 3, v___x_1114_);
v___x_1116_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1113_, v___x_1115_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 0, v___x_1116_);
v___x_1118_ = v___x_1108_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_a_1106_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
else
{
lean_dec_ref(v___y_1100_);
return v___x_1104_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBangQuestionAttr___boxed(lean_object* v_x_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_Fmt_fmtGrindBangQuestionAttr(v_x_1156_, v_a_1157_, v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1(){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1166_ = l_Lean_Fmt_fmtAttribute;
v___x_1167_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBangQuestionAttr___closed__1));
v___x_1168_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___closed__1));
v___x_1169_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBangQuestionAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1166_, v___x_1167_, v___x_1168_, v___x_1169_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___boxed(lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1();
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaAttr(lean_object* v_x_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; 
v___x_1183_ = ((lean_object*)(l_Lean_Fmt_fmtLiaAttr___closed__1));
lean_inc(v_x_1180_);
v___x_1184_ = l_Lean_Syntax_isOfKind(v_x_1180_, v___x_1183_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1207_; lean_object* v___x_1208_; 
lean_dec(v_x_1180_);
v___x_1207_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
lean_ctor_set(v___x_1208_, 1, v_a_1182_);
return v___x_1208_;
}
else
{
lean_object* v___x_1209_; lean_object* v_liaTk_1210_; lean_object* v_mod_x3f_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v___x_1209_ = lean_unsigned_to_nat(0u);
v_liaTk_1210_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1209_);
v___x_1229_ = lean_unsigned_to_nat(1u);
v___x_1230_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1229_);
lean_dec(v_x_1180_);
v___x_1231_ = l_Lean_Syntax_isNone(v___x_1230_);
if (v___x_1231_ == 0)
{
uint8_t v___x_1232_; 
lean_inc(v___x_1230_);
v___x_1232_ = l_Lean_Syntax_matchesNull(v___x_1230_, v___x_1229_);
if (v___x_1232_ == 0)
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
lean_dec(v___x_1230_);
lean_dec(v_liaTk_1210_);
v___x_1233_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v_a_1182_);
return v___x_1234_;
}
else
{
lean_object* v_mod_x3f_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; 
v_mod_x3f_1235_ = l_Lean_Syntax_getArg(v___x_1230_, v___x_1209_);
lean_dec(v___x_1230_);
v___x_1236_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1235_);
v___x_1237_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1235_, v___x_1236_);
if (v___x_1237_ == 0)
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
lean_dec(v_mod_x3f_1235_);
lean_dec(v_liaTk_1210_);
v___x_1238_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
lean_ctor_set(v___x_1239_, 1, v_a_1182_);
return v___x_1239_;
}
else
{
lean_object* v___x_1240_; 
v___x_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1240_, 0, v_mod_x3f_1235_);
v_mod_x3f_1212_ = v___x_1240_;
v___y_1213_ = v_a_1181_;
v___y_1214_ = v_a_1182_;
goto v___jp_1211_;
}
}
}
else
{
lean_object* v___x_1241_; 
lean_dec(v___x_1230_);
v___x_1241_ = lean_box(0);
v_mod_x3f_1212_ = v___x_1241_;
v___y_1213_ = v_a_1181_;
v___y_1214_ = v_a_1182_;
goto v___jp_1211_;
}
v___jp_1211_:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_Fmt_fmt(v_liaTk_1210_, v___y_1213_, v___y_1214_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1212_))
{
lean_object* v_a_1219_; lean_object* v_a_1220_; lean_object* v_val_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
v_a_1219_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1219_);
v_a_1220_ = lean_ctor_get(v___x_1215_, 1);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1215_, 2);
v_val_1221_ = lean_ctor_get(v_mod_x3f_1212_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v_mod_x3f_1212_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1223_ = v_mod_x3f_1212_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_val_1221_);
lean_dec(v_mod_x3f_1212_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_val_1221_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
v___y_1186_ = v_a_1220_;
v___y_1187_ = v___y_1213_;
v___y_1188_ = v_a_1219_;
v___y_1189_ = v___x_1226_;
goto v___jp_1185_;
}
}
}
else
{
lean_object* v_a_1216_; lean_object* v_a_1217_; lean_object* v___x_1218_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
v_a_1217_ = lean_ctor_get(v___x_1215_, 1);
lean_inc(v_a_1217_);
lean_dec_ref_known(v___x_1215_, 2);
v___x_1218_ = lean_box(0);
v___y_1186_ = v_a_1217_;
v___y_1187_ = v___y_1213_;
v___y_1188_ = v_a_1216_;
v___y_1189_ = v___x_1218_;
goto v___jp_1185_;
}
}
else
{
lean_dec(v_mod_x3f_1212_);
return v___x_1215_;
}
}
}
v___jp_1185_:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lean_Fmt_fmt_x3f(v___y_1189_, v___y_1187_, v___y_1186_);
if (lean_ptr_tag(v___x_1190_) == 0)
{
lean_object* v_a_1191_; lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1206_; 
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
v_a_1192_ = lean_ctor_get(v___x_1190_, 1);
v_isSharedCheck_1206_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1194_ = v___x_1190_;
v_isShared_1195_ = v_isSharedCheck_1206_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_inc(v_a_1191_);
lean_dec(v___x_1190_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1206_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1204_; 
v___x_1196_ = lean_unsigned_to_nat(2u);
v___x_1197_ = lean_mk_empty_array_with_capacity(v___x_1196_);
v___x_1198_ = lean_array_push(v___x_1197_, v___y_1188_);
v___x_1199_ = lean_array_push(v___x_1198_, v_a_1191_);
v___x_1200_ = 0;
v___x_1201_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1201_, 0, v___x_1184_);
lean_ctor_set_uint8(v___x_1201_, 1, v___x_1200_);
lean_ctor_set_uint8(v___x_1201_, 2, v___x_1200_);
lean_ctor_set_uint8(v___x_1201_, 3, v___x_1200_);
v___x_1202_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1199_, v___x_1201_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 0, v___x_1202_);
v___x_1204_ = v___x_1194_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_a_1192_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
else
{
lean_dec_ref(v___y_1188_);
return v___x_1190_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaAttr___boxed(lean_object* v_x_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Lean_Fmt_fmtLiaAttr(v_x_1242_, v_a_1243_, v_a_1244_);
lean_dec_ref(v_a_1243_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1(){
_start:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1252_ = l_Lean_Fmt_fmtAttribute;
v___x_1253_ = ((lean_object*)(l_Lean_Fmt_fmtLiaAttr___closed__1));
v___x_1254_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___closed__1));
v___x_1255_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLiaAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1252_, v___x_1253_, v___x_1254_, v___x_1255_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___boxed(lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1();
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangAttr(lean_object* v_x_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v___x_1269_; uint8_t v___x_1270_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; 
v___x_1269_ = ((lean_object*)(l_Lean_Fmt_fmtLiaBangAttr___closed__1));
lean_inc(v_x_1266_);
v___x_1270_ = l_Lean_Syntax_isOfKind(v_x_1266_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
lean_dec(v_x_1266_);
v___x_1293_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v_a_1268_);
return v___x_1294_;
}
else
{
lean_object* v___x_1295_; lean_object* v_liaTk_1296_; lean_object* v_mod_x3f_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___x_1315_; lean_object* v___x_1316_; uint8_t v___x_1317_; 
v___x_1295_ = lean_unsigned_to_nat(0u);
v_liaTk_1296_ = l_Lean_Syntax_getArg(v_x_1266_, v___x_1295_);
v___x_1315_ = lean_unsigned_to_nat(1u);
v___x_1316_ = l_Lean_Syntax_getArg(v_x_1266_, v___x_1315_);
lean_dec(v_x_1266_);
v___x_1317_ = l_Lean_Syntax_isNone(v___x_1316_);
if (v___x_1317_ == 0)
{
uint8_t v___x_1318_; 
lean_inc(v___x_1316_);
v___x_1318_ = l_Lean_Syntax_matchesNull(v___x_1316_, v___x_1315_);
if (v___x_1318_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
lean_dec(v___x_1316_);
lean_dec(v_liaTk_1296_);
v___x_1319_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
lean_ctor_set(v___x_1320_, 1, v_a_1268_);
return v___x_1320_;
}
else
{
lean_object* v_mod_x3f_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v_mod_x3f_1321_ = l_Lean_Syntax_getArg(v___x_1316_, v___x_1295_);
lean_dec(v___x_1316_);
v___x_1322_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1321_);
v___x_1323_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1321_, v___x_1322_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
lean_dec(v_mod_x3f_1321_);
lean_dec(v_liaTk_1296_);
v___x_1324_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v_a_1268_);
return v___x_1325_;
}
else
{
lean_object* v___x_1326_; 
v___x_1326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1326_, 0, v_mod_x3f_1321_);
v_mod_x3f_1298_ = v___x_1326_;
v___y_1299_ = v_a_1267_;
v___y_1300_ = v_a_1268_;
goto v___jp_1297_;
}
}
}
else
{
lean_object* v___x_1327_; 
lean_dec(v___x_1316_);
v___x_1327_ = lean_box(0);
v_mod_x3f_1298_ = v___x_1327_;
v___y_1299_ = v_a_1267_;
v___y_1300_ = v_a_1268_;
goto v___jp_1297_;
}
v___jp_1297_:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_Fmt_fmt(v_liaTk_1296_, v___y_1299_, v___y_1300_);
if (lean_ptr_tag(v___x_1301_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1298_))
{
lean_object* v_a_1305_; lean_object* v_a_1306_; lean_object* v_val_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1314_; 
v_a_1305_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1305_);
v_a_1306_ = lean_ctor_get(v___x_1301_, 1);
lean_inc(v_a_1306_);
lean_dec_ref_known(v___x_1301_, 2);
v_val_1307_ = lean_ctor_get(v_mod_x3f_1298_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_mod_x3f_1298_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1309_ = v_mod_x3f_1298_;
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_val_1307_);
lean_dec(v_mod_x3f_1298_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1312_; 
if (v_isShared_1310_ == 0)
{
v___x_1312_ = v___x_1309_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_val_1307_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
v___y_1272_ = v_a_1306_;
v___y_1273_ = v___y_1299_;
v___y_1274_ = v_a_1305_;
v___y_1275_ = v___x_1312_;
goto v___jp_1271_;
}
}
}
else
{
lean_object* v_a_1302_; lean_object* v_a_1303_; lean_object* v___x_1304_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
v_a_1303_ = lean_ctor_get(v___x_1301_, 1);
lean_inc(v_a_1303_);
lean_dec_ref_known(v___x_1301_, 2);
v___x_1304_ = lean_box(0);
v___y_1272_ = v_a_1303_;
v___y_1273_ = v___y_1299_;
v___y_1274_ = v_a_1302_;
v___y_1275_ = v___x_1304_;
goto v___jp_1271_;
}
}
else
{
lean_dec(v_mod_x3f_1298_);
return v___x_1301_;
}
}
}
v___jp_1271_:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Lean_Fmt_fmt_x3f(v___y_1275_, v___y_1273_, v___y_1272_);
if (lean_ptr_tag(v___x_1276_) == 0)
{
lean_object* v_a_1277_; lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1292_; 
v_a_1277_ = lean_ctor_get(v___x_1276_, 0);
v_a_1278_ = lean_ctor_get(v___x_1276_, 1);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1276_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1280_ = v___x_1276_;
v_isShared_1281_ = v_isSharedCheck_1292_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_inc(v_a_1277_);
lean_dec(v___x_1276_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1292_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1290_; 
v___x_1282_ = lean_unsigned_to_nat(2u);
v___x_1283_ = lean_mk_empty_array_with_capacity(v___x_1282_);
v___x_1284_ = lean_array_push(v___x_1283_, v___y_1274_);
v___x_1285_ = lean_array_push(v___x_1284_, v_a_1277_);
v___x_1286_ = 0;
v___x_1287_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1287_, 0, v___x_1270_);
lean_ctor_set_uint8(v___x_1287_, 1, v___x_1286_);
lean_ctor_set_uint8(v___x_1287_, 2, v___x_1286_);
lean_ctor_set_uint8(v___x_1287_, 3, v___x_1286_);
v___x_1288_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1285_, v___x_1287_);
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 0, v___x_1288_);
v___x_1290_ = v___x_1280_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1288_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_a_1278_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
}
else
{
lean_dec_ref(v___y_1274_);
return v___x_1276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangAttr___boxed(lean_object* v_x_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_){
_start:
{
lean_object* v_res_1331_; 
v_res_1331_ = l_Lean_Fmt_fmtLiaBangAttr(v_x_1328_, v_a_1329_, v_a_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1(){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1338_ = l_Lean_Fmt_fmtAttribute;
v___x_1339_ = ((lean_object*)(l_Lean_Fmt_fmtLiaBangAttr___closed__1));
v___x_1340_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___closed__1));
v___x_1341_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLiaBangAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1338_, v___x_1339_, v___x_1340_, v___x_1341_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___boxed(lean_object* v_a_1344_){
_start:
{
lean_object* v_res_1345_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1();
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaQuestionAttr(lean_object* v_x_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_){
_start:
{
lean_object* v___x_1355_; uint8_t v___x_1356_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; 
v___x_1355_ = ((lean_object*)(l_Lean_Fmt_fmtLiaQuestionAttr___closed__1));
lean_inc(v_x_1352_);
v___x_1356_ = l_Lean_Syntax_isOfKind(v_x_1352_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
lean_dec(v_x_1352_);
v___x_1379_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
lean_ctor_set(v___x_1380_, 1, v_a_1354_);
return v___x_1380_;
}
else
{
lean_object* v___x_1381_; lean_object* v_liaTk_1382_; lean_object* v_mod_x3f_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1381_ = lean_unsigned_to_nat(0u);
v_liaTk_1382_ = l_Lean_Syntax_getArg(v_x_1352_, v___x_1381_);
v___x_1401_ = lean_unsigned_to_nat(1u);
v___x_1402_ = l_Lean_Syntax_getArg(v_x_1352_, v___x_1401_);
lean_dec(v_x_1352_);
v___x_1403_ = l_Lean_Syntax_isNone(v___x_1402_);
if (v___x_1403_ == 0)
{
uint8_t v___x_1404_; 
lean_inc(v___x_1402_);
v___x_1404_ = l_Lean_Syntax_matchesNull(v___x_1402_, v___x_1401_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
lean_dec(v___x_1402_);
lean_dec(v_liaTk_1382_);
v___x_1405_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
lean_ctor_set(v___x_1406_, 1, v_a_1354_);
return v___x_1406_;
}
else
{
lean_object* v_mod_x3f_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_mod_x3f_1407_ = l_Lean_Syntax_getArg(v___x_1402_, v___x_1381_);
lean_dec(v___x_1402_);
v___x_1408_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1407_);
v___x_1409_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1407_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
lean_dec(v_mod_x3f_1407_);
lean_dec(v_liaTk_1382_);
v___x_1410_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1410_);
lean_ctor_set(v___x_1411_, 1, v_a_1354_);
return v___x_1411_;
}
else
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1412_, 0, v_mod_x3f_1407_);
v_mod_x3f_1384_ = v___x_1412_;
v___y_1385_ = v_a_1353_;
v___y_1386_ = v_a_1354_;
goto v___jp_1383_;
}
}
}
else
{
lean_object* v___x_1413_; 
lean_dec(v___x_1402_);
v___x_1413_ = lean_box(0);
v_mod_x3f_1384_ = v___x_1413_;
v___y_1385_ = v_a_1353_;
v___y_1386_ = v_a_1354_;
goto v___jp_1383_;
}
v___jp_1383_:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_Lean_Fmt_fmt(v_liaTk_1382_, v___y_1385_, v___y_1386_);
if (lean_ptr_tag(v___x_1387_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1384_))
{
lean_object* v_a_1391_; lean_object* v_a_1392_; lean_object* v_val_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
v_a_1391_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_a_1391_);
v_a_1392_ = lean_ctor_get(v___x_1387_, 1);
lean_inc(v_a_1392_);
lean_dec_ref_known(v___x_1387_, 2);
v_val_1393_ = lean_ctor_get(v_mod_x3f_1384_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_mod_x3f_1384_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1395_ = v_mod_x3f_1384_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_val_1393_);
lean_dec(v_mod_x3f_1384_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_val_1393_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
v___y_1358_ = v___y_1385_;
v___y_1359_ = v_a_1392_;
v___y_1360_ = v_a_1391_;
v___y_1361_ = v___x_1398_;
goto v___jp_1357_;
}
}
}
else
{
lean_object* v_a_1388_; lean_object* v_a_1389_; lean_object* v___x_1390_; 
v_a_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_a_1388_);
v_a_1389_ = lean_ctor_get(v___x_1387_, 1);
lean_inc(v_a_1389_);
lean_dec_ref_known(v___x_1387_, 2);
v___x_1390_ = lean_box(0);
v___y_1358_ = v___y_1385_;
v___y_1359_ = v_a_1389_;
v___y_1360_ = v_a_1388_;
v___y_1361_ = v___x_1390_;
goto v___jp_1357_;
}
}
else
{
lean_dec(v_mod_x3f_1384_);
return v___x_1387_;
}
}
}
v___jp_1357_:
{
lean_object* v___x_1362_; 
v___x_1362_ = l_Lean_Fmt_fmt_x3f(v___y_1361_, v___y_1358_, v___y_1359_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v_a_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1378_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
v_a_1364_ = lean_ctor_get(v___x_1362_, 1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1366_ = v___x_1362_;
v_isShared_1367_ = v_isSharedCheck_1378_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_a_1364_);
lean_inc(v_a_1363_);
lean_dec(v___x_1362_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1378_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1368_ = lean_unsigned_to_nat(2u);
v___x_1369_ = lean_mk_empty_array_with_capacity(v___x_1368_);
v___x_1370_ = lean_array_push(v___x_1369_, v___y_1360_);
v___x_1371_ = lean_array_push(v___x_1370_, v_a_1363_);
v___x_1372_ = 0;
v___x_1373_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1373_, 0, v___x_1356_);
lean_ctor_set_uint8(v___x_1373_, 1, v___x_1372_);
lean_ctor_set_uint8(v___x_1373_, 2, v___x_1372_);
lean_ctor_set_uint8(v___x_1373_, 3, v___x_1372_);
v___x_1374_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1371_, v___x_1373_);
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 0, v___x_1374_);
v___x_1376_ = v___x_1366_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v_a_1364_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
else
{
lean_dec_ref(v___y_1360_);
return v___x_1362_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaQuestionAttr___boxed(lean_object* v_x_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Lean_Fmt_fmtLiaQuestionAttr(v_x_1414_, v_a_1415_, v_a_1416_);
lean_dec_ref(v_a_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1(){
_start:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1424_ = l_Lean_Fmt_fmtAttribute;
v___x_1425_ = ((lean_object*)(l_Lean_Fmt_fmtLiaQuestionAttr___closed__1));
v___x_1426_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___closed__1));
v___x_1427_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLiaQuestionAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1424_, v___x_1425_, v___x_1426_, v___x_1427_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___boxed(lean_object* v_a_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1();
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr(lean_object* v_x_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___x_1441_; uint8_t v___x_1442_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1447_; 
v___x_1441_ = ((lean_object*)(l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1));
lean_inc(v_x_1438_);
v___x_1442_ = l_Lean_Syntax_isOfKind(v_x_1438_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
lean_dec(v_x_1438_);
v___x_1465_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v_a_1440_);
return v___x_1466_;
}
else
{
lean_object* v___x_1467_; lean_object* v_liaTk_1468_; lean_object* v_mod_x3f_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___x_1487_; lean_object* v___x_1488_; uint8_t v___x_1489_; 
v___x_1467_ = lean_unsigned_to_nat(0u);
v_liaTk_1468_ = l_Lean_Syntax_getArg(v_x_1438_, v___x_1467_);
v___x_1487_ = lean_unsigned_to_nat(1u);
v___x_1488_ = l_Lean_Syntax_getArg(v_x_1438_, v___x_1487_);
lean_dec(v_x_1438_);
v___x_1489_ = l_Lean_Syntax_isNone(v___x_1488_);
if (v___x_1489_ == 0)
{
uint8_t v___x_1490_; 
lean_inc(v___x_1488_);
v___x_1490_ = l_Lean_Syntax_matchesNull(v___x_1488_, v___x_1487_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; lean_object* v___x_1492_; 
lean_dec(v___x_1488_);
lean_dec(v_liaTk_1468_);
v___x_1491_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1491_);
lean_ctor_set(v___x_1492_, 1, v_a_1440_);
return v___x_1492_;
}
else
{
lean_object* v_mod_x3f_1493_; lean_object* v___x_1494_; uint8_t v___x_1495_; 
v_mod_x3f_1493_ = l_Lean_Syntax_getArg(v___x_1488_, v___x_1467_);
lean_dec(v___x_1488_);
v___x_1494_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMod___closed__1));
lean_inc(v_mod_x3f_1493_);
v___x_1495_ = l_Lean_Syntax_isOfKind(v_mod_x3f_1493_, v___x_1494_);
if (v___x_1495_ == 0)
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
lean_dec(v_mod_x3f_1493_);
lean_dec(v_liaTk_1468_);
v___x_1496_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
lean_ctor_set(v___x_1497_, 1, v_a_1440_);
return v___x_1497_;
}
else
{
lean_object* v___x_1498_; 
v___x_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1498_, 0, v_mod_x3f_1493_);
v_mod_x3f_1470_ = v___x_1498_;
v___y_1471_ = v_a_1439_;
v___y_1472_ = v_a_1440_;
goto v___jp_1469_;
}
}
}
else
{
lean_object* v___x_1499_; 
lean_dec(v___x_1488_);
v___x_1499_ = lean_box(0);
v_mod_x3f_1470_ = v___x_1499_;
v___y_1471_ = v_a_1439_;
v___y_1472_ = v_a_1440_;
goto v___jp_1469_;
}
v___jp_1469_:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_Fmt_fmt(v_liaTk_1468_, v___y_1471_, v___y_1472_);
if (lean_ptr_tag(v___x_1473_) == 0)
{
if (!lean_is_scalar(v_mod_x3f_1470_))
{
lean_object* v_a_1477_; lean_object* v_a_1478_; lean_object* v_val_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
v_a_1477_ = lean_ctor_get(v___x_1473_, 0);
lean_inc(v_a_1477_);
v_a_1478_ = lean_ctor_get(v___x_1473_, 1);
lean_inc(v_a_1478_);
lean_dec_ref_known(v___x_1473_, 2);
v_val_1479_ = lean_ctor_get(v_mod_x3f_1470_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v_mod_x3f_1470_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v_mod_x3f_1470_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_val_1479_);
lean_dec(v_mod_x3f_1470_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_val_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
v___y_1444_ = v_a_1478_;
v___y_1445_ = v___y_1471_;
v___y_1446_ = v_a_1477_;
v___y_1447_ = v___x_1484_;
goto v___jp_1443_;
}
}
}
else
{
lean_object* v_a_1474_; lean_object* v_a_1475_; lean_object* v___x_1476_; 
v_a_1474_ = lean_ctor_get(v___x_1473_, 0);
lean_inc(v_a_1474_);
v_a_1475_ = lean_ctor_get(v___x_1473_, 1);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1473_, 2);
v___x_1476_ = lean_box(0);
v___y_1444_ = v_a_1475_;
v___y_1445_ = v___y_1471_;
v___y_1446_ = v_a_1474_;
v___y_1447_ = v___x_1476_;
goto v___jp_1443_;
}
}
else
{
lean_dec(v_mod_x3f_1470_);
return v___x_1473_;
}
}
}
v___jp_1443_:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_Fmt_fmt_x3f(v___y_1447_, v___y_1445_, v___y_1444_);
if (lean_ptr_tag(v___x_1448_) == 0)
{
lean_object* v_a_1449_; lean_object* v_a_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1464_; 
v_a_1449_ = lean_ctor_get(v___x_1448_, 0);
v_a_1450_ = lean_ctor_get(v___x_1448_, 1);
v_isSharedCheck_1464_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1452_ = v___x_1448_;
v_isShared_1453_ = v_isSharedCheck_1464_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_a_1450_);
lean_inc(v_a_1449_);
lean_dec(v___x_1448_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1464_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1454_ = lean_unsigned_to_nat(2u);
v___x_1455_ = lean_mk_empty_array_with_capacity(v___x_1454_);
v___x_1456_ = lean_array_push(v___x_1455_, v___y_1446_);
v___x_1457_ = lean_array_push(v___x_1456_, v_a_1449_);
v___x_1458_ = 0;
v___x_1459_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1459_, 0, v___x_1442_);
lean_ctor_set_uint8(v___x_1459_, 1, v___x_1458_);
lean_ctor_set_uint8(v___x_1459_, 2, v___x_1458_);
lean_ctor_set_uint8(v___x_1459_, 3, v___x_1458_);
v___x_1460_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1457_, v___x_1459_);
if (v_isShared_1453_ == 0)
{
lean_ctor_set(v___x_1452_, 0, v___x_1460_);
v___x_1462_ = v___x_1452_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_a_1450_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
else
{
lean_dec_ref(v___y_1446_);
return v___x_1448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaBangQuestionAttr___boxed(lean_object* v_x_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_Lean_Fmt_fmtLiaBangQuestionAttr(v_x_1500_, v_a_1501_, v_a_1502_);
lean_dec_ref(v_a_1501_);
return v_res_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1(){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1510_ = l_Lean_Fmt_fmtAttribute;
v___x_1511_ = ((lean_object*)(l_Lean_Fmt_fmtLiaBangQuestionAttr___closed__1));
v___x_1512_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___closed__1));
v___x_1513_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLiaBangQuestionAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1510_, v___x_1511_, v___x_1512_, v___x_1513_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___boxed(lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1();
v_res_1517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1517_, 0, _res.v0);
}
return v_res_1517_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Attr(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEq___regBuiltin_Lean_Fmt_fmtGrindEq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqRhs___regBuiltin_Lean_Fmt_fmtGrindEqRhs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBoth___regBuiltin_Lean_Fmt_fmtGrindEqBoth__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindEqBwd___regBuiltin_Lean_Fmt_fmtGrindEqBwd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBwd___regBuiltin_Lean_Fmt_fmtGrindBwd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindDef___regBuiltin_Lean_Fmt_fmtGrindDef__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindCasesEager___regBuiltin_Lean_Fmt_fmtGrindCasesEager__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindHomFallback___regBuiltin_Lean_Fmt_fmtGrindHomFallback__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindNorm___regBuiltin_Lean_Fmt_fmtGrindNorm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindSym___regBuiltin_Lean_Fmt_fmtGrindSym__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindMod___regBuiltin_Lean_Fmt_fmtGrindMod__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindAttr___regBuiltin_Lean_Fmt_fmtGrindAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangAttr___regBuiltin_Lean_Fmt_fmtGrindBangAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindQuestionAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtGrindBangQuestionAttr___regBuiltin_Lean_Fmt_fmtGrindBangQuestionAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaAttr___regBuiltin_Lean_Fmt_fmtLiaAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangAttr___regBuiltin_Lean_Fmt_fmtLiaBangAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaQuestionAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Attr_0__Lean_Fmt_fmtLiaBangQuestionAttr___regBuiltin_Lean_Fmt_fmtLiaBangQuestionAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Grind_Attr(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Grind_Attr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind_Attr(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Grind_Attr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Grind_Attr(builtin);
}
#ifdef __cplusplus
}
#endif
