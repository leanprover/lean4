// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.RCases
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.RCases import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_tuple(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_joinAltPats___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepHorizontalOrVertical(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatMed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatMed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatMed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatMed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatMed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatMed___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatMed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "rcasesPatMed"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatMed___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatMed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__3_value),LEAN_SCALAR_PTR_LITERAL(253, 13, 65, 195, 228, 27, 47, 149)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatMed___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatMed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatMed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRCasesPatMed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(68, 197, 25, 95, 219, 164, 180, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatLo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "rcasesPatLo"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatLo___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatLo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 222, 245, 138, 122, 92, 170, 214)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatLo___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatLo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatLo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatLo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtRCasesPatLo"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 48, 212, 24, 147, 251, 172, 255)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rcasesPat"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatOne___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "one"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatOne___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__2_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__1_value),LEAN_SCALAR_PTR_LITERAL(186, 152, 172, 228, 11, 240, 156, 168)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatOne___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatOne___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatOne___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatOne___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatOne___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatOne(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatOne___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRCasesPatOne"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(159, 251, 84, 147, 184, 227, 93, 25)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatExplicit___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 12, 240, 143, 52, 56, 179, 56)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatExplicit___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatExplicit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatExplicit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatExplicit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtRCasesPatExplicit"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 195, 87, 239, 216, 90, 76, 12)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatTuple___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tuple"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatTuple___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 241, 13, 230, 132, 227, 26, 91)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatTuple___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRCasesPatTuple___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtRCasesPatTuple___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatTuple___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatTuple(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatTuple___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtRCasesPatTuple"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 181, 138, 255, 235, 82, 129, 57)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRCasesPatParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Fmt_fmtRCasesPatParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l_Lean_Fmt_fmtRCasesPatParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 230, 23, 208, 164, 113, 201, 132)}};
static const lean_object* l_Lean_Fmt_fmtRCasesPatParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRCasesPatParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtRCasesPatParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 134, 111, 124, 163, 250, 7, 202)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRIntroPatOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rintroPat"};
static const lean_object* l_Lean_Fmt_fmtRIntroPatOne___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 93, 179, 129, 121, 199, 215, 253)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRCasesPatOne___closed__1_value),LEAN_SCALAR_PTR_LITERAL(40, 214, 202, 122, 59, 249, 35, 61)}};
static const lean_object* l_Lean_Fmt_fmtRIntroPatOne___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatOne(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatOne___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRIntroPatOne"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 71, 33, 127, 253, 54, 195, 19)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRIntroPatBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "binder"};
static const lean_object* l_Lean_Fmt_fmtRIntroPatBinder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRIntroPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 93, 179, 129, 121, 199, 215, 253)}};
static const lean_ctor_object l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 86, 105, 110, 83, 1, 132, 81)}};
static const lean_object* l_Lean_Fmt_fmtRIntroPatBinder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtRIntroPatBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtRIntroPatBinder___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRIntroPatBinder___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtRIntroPatBinder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 127, 193, 163, 100, 119, 82, 21)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticRCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rcases"};
static const lean_object* l_Lean_Fmt_fmtTacticRCases___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 76, 101, 33, 30, 11, 121, 59)}};
static const lean_object* l_Lean_Fmt_fmtTacticRCases___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticRCases___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRCases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRCases___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtTacticRCases"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 193, 175, 179, 194, 148, 220, 148)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticObtain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "obtain"};
static const lean_object* l_Lean_Fmt_fmtTacticObtain___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticObtain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 177, 143, 165, 56, 37, 104, 113)}};
static const lean_object* l_Lean_Fmt_fmtTacticObtain___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticObtain___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticObtain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticObtain___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtTacticObtain"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 192, 47, 122, 196, 100, 63, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticRIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rintro"};
static const lean_object* l_Lean_Fmt_fmtTacticRIntro___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticRIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 254, 242, 235, 94, 162, 254, 146)}};
static const lean_object* l_Lean_Fmt_fmtTacticRIntro___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticRIntro___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRIntro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRIntro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtTacticRIntro"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRCasesPatMed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 155, 40, 92, 200, 165, 28, 183)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatMed(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatMed___closed__4));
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
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v_pats_19_; lean_object* v___x_20_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = l_Lean_Syntax_getArg(v_x_10_, v___x_17_);
lean_dec(v_x_10_);
v_pats_19_ = l_Lean_Syntax_getArgs(v___x_18_);
lean_dec(v___x_18_);
v___x_20_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_19_, v_a_11_, v_a_12_);
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_33_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
v_a_22_ = lean_ctor_get(v___x_20_, 1);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_20_);
if (v_isSharedCheck_33_ == 0)
{
v___x_24_ = v___x_20_;
v_isShared_25_ = v_isSharedCheck_33_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_inc(v_a_21_);
lean_dec(v___x_20_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_33_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_31_; 
v___x_26_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_27_ = l_Lean_Fmt_joinAltPats___redArg(v___x_26_, v_a_21_);
lean_dec(v_a_21_);
v___x_28_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_27_, v___x_14_);
lean_dec_ref(v___x_27_);
v___x_29_ = l_Lean_Fmt_TaggedDoc_nested(v___x_28_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 0, v___x_29_);
v___x_31_ = v___x_24_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_32_, 1, v_a_22_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
else
{
lean_object* v_a_34_; lean_object* v_a_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_42_; 
v_a_34_ = lean_ctor_get(v___x_20_, 0);
v_a_35_ = lean_ctor_get(v___x_20_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_20_);
if (v_isSharedCheck_42_ == 0)
{
v___x_37_ = v___x_20_;
v_isShared_38_ = v_isSharedCheck_42_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_a_35_);
lean_inc(v_a_34_);
lean_dec(v___x_20_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_42_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_40_; 
if (v_isShared_38_ == 0)
{
v___x_40_ = v___x_37_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_a_34_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v_a_35_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatMed___boxed(lean_object* v_x_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_Fmt_fmtRCasesPatMed(v_x_43_, v_a_44_, v_a_45_);
lean_dec_ref(v_a_44_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1(){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_54_ = l_Lean_Fmt_fmtAttribute;
v___x_55_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatMed___closed__4));
v___x_56_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___closed__2));
v___x_57_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatMed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_54_, v___x_55_, v___x_56_, v___x_57_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___boxed(lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1();
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatLo(lean_object* v_x_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatLo___closed__1));
lean_inc(v_x_68_);
v___x_72_ = l_Lean_Syntax_isOfKind(v_x_68_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v___x_74_; 
lean_dec(v_x_68_);
v___x_73_ = l_Lean_Fmt_Error_partialFormatter;
v___x_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v_a_70_);
return v___x_74_;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; uint8_t v___x_78_; lean_object* v___y_80_; lean_object* v___y_81_; lean_object* v___y_82_; lean_object* v___y_83_; lean_object* v___y_84_; lean_object* v_colonTk_x3f_99_; lean_object* v_type_x3f_100_; lean_object* v___y_101_; lean_object* v___y_102_; 
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = l_Lean_Syntax_getArg(v_x_68_, v___x_75_);
v___x_77_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatMed___closed__4));
lean_inc(v___x_76_);
v___x_78_ = l_Lean_Syntax_isOfKind(v___x_76_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; 
lean_dec(v___x_76_);
lean_dec(v_x_68_);
v___x_120_ = l_Lean_Fmt_Error_partialFormatter;
v___x_121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
lean_ctor_set(v___x_121_, 1, v_a_70_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = l_Lean_Syntax_getArg(v_x_68_, v___x_122_);
lean_dec(v_x_68_);
v___x_124_ = l_Lean_Syntax_isNone(v___x_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_125_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_123_);
v___x_126_ = l_Lean_Syntax_matchesNull(v___x_123_, v___x_125_);
if (v___x_126_ == 0)
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec(v___x_123_);
lean_dec(v___x_76_);
v___x_127_ = l_Lean_Fmt_Error_partialFormatter;
v___x_128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
lean_ctor_set(v___x_128_, 1, v_a_70_);
return v___x_128_;
}
else
{
lean_object* v_colonTk_x3f_129_; lean_object* v_type_x3f_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v_colonTk_x3f_129_ = l_Lean_Syntax_getArg(v___x_123_, v___x_75_);
v_type_x3f_130_ = l_Lean_Syntax_getArg(v___x_123_, v___x_122_);
lean_dec(v___x_123_);
v___x_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_131_, 0, v_colonTk_x3f_129_);
v___x_132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_132_, 0, v_type_x3f_130_);
v_colonTk_x3f_99_ = v___x_131_;
v_type_x3f_100_ = v___x_132_;
v___y_101_ = v_a_69_;
v___y_102_ = v_a_70_;
goto v___jp_98_;
}
}
else
{
lean_object* v___x_133_; 
lean_dec(v___x_123_);
v___x_133_ = lean_box(0);
v_colonTk_x3f_99_ = v___x_133_;
v_type_x3f_100_ = v___x_133_;
v___y_101_ = v_a_69_;
v___y_102_ = v_a_70_;
goto v___jp_98_;
}
}
v___jp_79_:
{
lean_object* v___x_85_; 
v___x_85_ = l_Lean_Fmt_fmt_x3f(v___y_84_, v___y_83_, v___y_82_);
if (lean_ptr_tag(v___x_85_) == 0)
{
lean_object* v_a_86_; lean_object* v_a_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_97_; 
v_a_86_ = lean_ctor_get(v___x_85_, 0);
v_a_87_ = lean_ctor_get(v___x_85_, 1);
v_isSharedCheck_97_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_97_ == 0)
{
v___x_89_ = v___x_85_;
v_isShared_90_ = v_isSharedCheck_97_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_a_87_);
lean_inc(v_a_86_);
lean_dec(v___x_85_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_97_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_95_; 
v___x_91_ = 0;
v___x_92_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_92_, 0, v___x_78_);
lean_ctor_set_uint8(v___x_92_, 1, v___x_91_);
lean_ctor_set_uint8(v___x_92_, 2, v___x_78_);
lean_ctor_set_uint8(v___x_92_, 3, v___x_78_);
v___x_93_ = l_Lean_Fmt_Layouts_typeAscription(v___y_80_, v___y_81_, v_a_86_, v___x_92_);
lean_dec_ref_known(v___x_92_, 0);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 0, v___x_93_);
v___x_95_ = v___x_89_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_96_, 1, v_a_87_);
v___x_95_ = v_reuseFailAlloc_96_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
return v___x_95_;
}
}
}
else
{
lean_dec_ref(v___y_81_);
lean_dec_ref(v___y_80_);
return v___x_85_;
}
}
v___jp_98_:
{
lean_object* v___x_103_; 
v___x_103_ = l_Lean_Fmt_fmt(v___x_76_, v___y_101_, v___y_102_);
if (lean_ptr_tag(v___x_103_) == 0)
{
lean_object* v_a_104_; lean_object* v_a_105_; lean_object* v___x_106_; 
v_a_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc(v_a_104_);
v_a_105_ = lean_ctor_get(v___x_103_, 1);
lean_inc(v_a_105_);
lean_dec_ref_known(v___x_103_, 2);
v___x_106_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_99_, v___y_101_, v_a_105_);
if (lean_ptr_tag(v___x_106_) == 0)
{
if (!lean_is_scalar(v_type_x3f_100_))
{
lean_object* v_a_110_; lean_object* v_a_111_; lean_object* v_val_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_119_; 
v_a_110_ = lean_ctor_get(v___x_106_, 0);
lean_inc(v_a_110_);
v_a_111_ = lean_ctor_get(v___x_106_, 1);
lean_inc(v_a_111_);
lean_dec_ref_known(v___x_106_, 2);
v_val_112_ = lean_ctor_get(v_type_x3f_100_, 0);
v_isSharedCheck_119_ = !lean_is_exclusive(v_type_x3f_100_);
if (v_isSharedCheck_119_ == 0)
{
v___x_114_ = v_type_x3f_100_;
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_val_112_);
lean_dec(v_type_x3f_100_);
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
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_val_112_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
v___y_80_ = v_a_104_;
v___y_81_ = v_a_110_;
v___y_82_ = v_a_111_;
v___y_83_ = v___y_101_;
v___y_84_ = v___x_117_;
goto v___jp_79_;
}
}
}
else
{
lean_object* v_a_107_; lean_object* v_a_108_; lean_object* v___x_109_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc(v_a_107_);
v_a_108_ = lean_ctor_get(v___x_106_, 1);
lean_inc(v_a_108_);
lean_dec_ref_known(v___x_106_, 2);
v___x_109_ = lean_box(0);
v___y_80_ = v_a_104_;
v___y_81_ = v_a_107_;
v___y_82_ = v_a_108_;
v___y_83_ = v___y_101_;
v___y_84_ = v___x_109_;
goto v___jp_79_;
}
}
else
{
lean_dec(v_a_104_);
lean_dec(v_type_x3f_100_);
return v___x_106_;
}
}
else
{
lean_dec(v_type_x3f_100_);
lean_dec(v_colonTk_x3f_99_);
return v___x_103_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatLo___boxed(lean_object* v_x_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_Fmt_fmtRCasesPatLo(v_x_134_, v_a_135_, v_a_136_);
lean_dec_ref(v_a_135_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1(){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_144_ = l_Lean_Fmt_fmtAttribute;
v___x_145_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatLo___closed__1));
v___x_146_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___closed__1));
v___x_147_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatLo___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_144_, v___x_145_, v___x_146_, v___x_147_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___boxed(lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1();
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatOne(lean_object* v_x_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatOne___closed__2));
lean_inc(v_x_163_);
v___x_167_ = l_Lean_Syntax_isOfKind(v_x_163_, v___x_166_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; 
lean_dec(v_x_163_);
v___x_168_ = l_Lean_Fmt_Error_partialFormatter;
v___x_169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v_a_165_);
return v___x_169_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = l_Lean_Syntax_getArg(v_x_163_, v___x_170_);
lean_dec(v_x_163_);
v___x_172_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatOne___closed__4));
lean_inc(v___x_171_);
v___x_173_ = l_Lean_Syntax_isOfKind(v___x_171_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_dec(v___x_171_);
v___x_174_ = l_Lean_Fmt_Error_partialFormatter;
v___x_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v_a_165_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_Fmt_fmt(v___x_171_, v_a_164_, v_a_165_);
return v___x_176_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatOne___boxed(lean_object* v_x_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_Fmt_fmtRCasesPatOne(v_x_177_, v_a_178_, v_a_179_);
lean_dec_ref(v_a_178_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1(){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_187_ = l_Lean_Fmt_fmtAttribute;
v___x_188_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatOne___closed__2));
v___x_189_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___closed__1));
v___x_190_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatOne___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_187_, v___x_188_, v___x_189_, v___x_190_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___boxed(lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1();
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatExplicit(lean_object* v_x_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatExplicit___closed__1));
lean_inc(v_x_202_);
v___x_206_ = l_Lean_Syntax_isOfKind(v_x_202_, v___x_205_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; 
lean_dec(v_x_202_);
v___x_207_ = l_Lean_Fmt_Error_partialFormatter;
v___x_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_207_);
lean_ctor_set(v___x_208_, 1, v_a_204_);
return v___x_208_;
}
else
{
lean_object* v___x_209_; lean_object* v_atTk_210_; lean_object* v___x_211_; 
v___x_209_ = lean_unsigned_to_nat(0u);
v_atTk_210_ = l_Lean_Syntax_getArg(v_x_202_, v___x_209_);
v___x_211_ = l_Lean_Fmt_fmt(v_atTk_210_, v_a_203_, v_a_204_);
if (lean_ptr_tag(v___x_211_) == 0)
{
lean_object* v_a_212_; lean_object* v_a_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v_a_212_ = lean_ctor_get(v___x_211_, 0);
lean_inc(v_a_212_);
v_a_213_ = lean_ctor_get(v___x_211_, 1);
lean_inc(v_a_213_);
lean_dec_ref_known(v___x_211_, 2);
v___x_214_ = lean_unsigned_to_nat(1u);
v___x_215_ = l_Lean_Syntax_getArg(v_x_202_, v___x_214_);
lean_dec(v_x_202_);
v___x_216_ = l_Lean_Fmt_fmt(v___x_215_, v_a_203_, v_a_213_);
if (lean_ptr_tag(v___x_216_) == 0)
{
lean_object* v_a_217_; lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_227_; 
v_a_217_ = lean_ctor_get(v___x_216_, 0);
v_a_218_ = lean_ctor_get(v___x_216_, 1);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_216_);
if (v_isSharedCheck_227_ == 0)
{
v___x_220_ = v___x_216_;
v_isShared_221_ = v_isSharedCheck_227_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_inc(v_a_217_);
lean_dec(v___x_216_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_227_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
uint8_t v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_222_ = 0;
v___x_223_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_212_, v_a_217_, v___x_222_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v___x_223_);
v___x_225_ = v___x_220_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_a_218_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
}
else
{
lean_dec(v_a_212_);
return v___x_216_;
}
}
else
{
lean_dec(v_x_202_);
return v___x_211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatExplicit___boxed(lean_object* v_x_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Fmt_fmtRCasesPatExplicit(v_x_228_, v_a_229_, v_a_230_);
lean_dec_ref(v_a_229_);
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1(){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_238_ = l_Lean_Fmt_fmtAttribute;
v___x_239_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatExplicit___closed__1));
v___x_240_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___closed__1));
v___x_241_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatExplicit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_238_, v___x_239_, v___x_240_, v___x_241_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___boxed(lean_object* v_a_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1();
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatTuple(lean_object* v_x_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatTuple___closed__1));
lean_inc(v_x_254_);
v___x_258_ = l_Lean_Syntax_isOfKind(v_x_254_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec(v_x_254_);
v___x_259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v_a_256_);
return v___x_260_;
}
else
{
lean_object* v___x_261_; lean_object* v_lbTk_262_; lean_object* v___x_263_; 
v___x_261_ = lean_unsigned_to_nat(0u);
v_lbTk_262_ = l_Lean_Syntax_getArg(v_x_254_, v___x_261_);
v___x_263_ = l_Lean_Fmt_fmt(v_lbTk_262_, v_a_255_, v_a_256_);
if (lean_ptr_tag(v___x_263_) == 0)
{
lean_object* v_a_264_; lean_object* v_a_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v_pats_268_; lean_object* v___x_269_; 
v_a_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_a_264_);
v_a_265_ = lean_ctor_get(v___x_263_, 1);
lean_inc(v_a_265_);
lean_dec_ref_known(v___x_263_, 2);
v___x_266_ = lean_unsigned_to_nat(1u);
v___x_267_ = l_Lean_Syntax_getArg(v_x_254_, v___x_266_);
v_pats_268_ = l_Lean_Syntax_getArgs(v___x_267_);
lean_dec(v___x_267_);
v___x_269_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_268_, v_a_255_, v_a_265_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_a_271_; lean_object* v___x_272_; lean_object* v_rbTk_273_; lean_object* v___x_274_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_270_);
v_a_271_ = lean_ctor_get(v___x_269_, 1);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_269_, 2);
v___x_272_ = lean_unsigned_to_nat(2u);
v_rbTk_273_ = l_Lean_Syntax_getArg(v_x_254_, v___x_272_);
lean_dec(v_x_254_);
v___x_274_ = l_Lean_Fmt_fmt(v_rbTk_273_, v_a_255_, v_a_271_);
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v_a_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_285_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v_a_276_ = lean_ctor_get(v___x_274_, 1);
v_isSharedCheck_285_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_285_ == 0)
{
v___x_278_ = v___x_274_;
v_isShared_279_ = v_isSharedCheck_285_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_a_276_);
lean_inc(v_a_275_);
lean_dec(v___x_274_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_285_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_280_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatTuple___closed__2));
v___x_281_ = l_Lean_Fmt_Layouts_tuple(v___x_280_, v_a_264_, v_a_270_, v_a_275_);
lean_dec(v_a_270_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 0, v___x_281_);
v___x_283_ = v___x_278_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_a_276_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
}
else
{
lean_dec(v_a_270_);
lean_dec(v_a_264_);
return v___x_274_;
}
}
else
{
lean_object* v_a_286_; lean_object* v_a_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_294_; 
lean_dec(v_a_264_);
lean_dec(v_x_254_);
v_a_286_ = lean_ctor_get(v___x_269_, 0);
v_a_287_ = lean_ctor_get(v___x_269_, 1);
v_isSharedCheck_294_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_294_ == 0)
{
v___x_289_ = v___x_269_;
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_a_287_);
lean_inc(v_a_286_);
lean_dec(v___x_269_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_a_286_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_a_287_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
else
{
lean_dec(v_x_254_);
return v___x_263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatTuple___boxed(lean_object* v_x_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Lean_Fmt_fmtRCasesPatTuple(v_x_295_, v_a_296_, v_a_297_);
lean_dec_ref(v_a_296_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1(){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_305_ = l_Lean_Fmt_fmtAttribute;
v___x_306_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatTuple___closed__1));
v___x_307_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___closed__1));
v___x_308_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatTuple___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_305_, v___x_306_, v___x_307_, v___x_308_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___boxed(lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1();
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatParen(lean_object* v_x_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatParen___closed__1));
lean_inc(v_x_320_);
v___x_324_ = l_Lean_Syntax_isOfKind(v_x_320_, v___x_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___x_326_; 
lean_dec(v_x_320_);
v___x_325_ = l_Lean_Fmt_Error_partialFormatter;
v___x_326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v_a_322_);
return v___x_326_;
}
else
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = l_Lean_Syntax_getArg(v_x_320_, v___x_327_);
v___x_329_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatLo___closed__1));
lean_inc(v___x_328_);
v___x_330_ = l_Lean_Syntax_isOfKind(v___x_328_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; 
lean_dec(v___x_328_);
lean_dec(v_x_320_);
v___x_331_ = l_Lean_Fmt_Error_partialFormatter;
v___x_332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
lean_ctor_set(v___x_332_, 1, v_a_322_);
return v___x_332_;
}
else
{
lean_object* v___x_333_; lean_object* v_lbTk_334_; lean_object* v___x_335_; 
v___x_333_ = lean_unsigned_to_nat(0u);
v_lbTk_334_ = l_Lean_Syntax_getArg(v_x_320_, v___x_333_);
v___x_335_ = l_Lean_Fmt_fmt(v_lbTk_334_, v_a_321_, v_a_322_);
if (lean_ptr_tag(v___x_335_) == 0)
{
lean_object* v_a_336_; lean_object* v_a_337_; lean_object* v___x_338_; 
v_a_336_ = lean_ctor_get(v___x_335_, 0);
lean_inc(v_a_336_);
v_a_337_ = lean_ctor_get(v___x_335_, 1);
lean_inc(v_a_337_);
lean_dec_ref_known(v___x_335_, 2);
v___x_338_ = l_Lean_Fmt_fmt(v___x_328_, v_a_321_, v_a_337_);
if (lean_ptr_tag(v___x_338_) == 0)
{
lean_object* v_a_339_; lean_object* v_a_340_; lean_object* v___x_341_; lean_object* v_rbTk_342_; lean_object* v___x_343_; 
v_a_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_a_339_);
v_a_340_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_a_340_);
lean_dec_ref_known(v___x_338_, 2);
v___x_341_ = lean_unsigned_to_nat(2u);
v_rbTk_342_ = l_Lean_Syntax_getArg(v_x_320_, v___x_341_);
lean_dec(v_x_320_);
v___x_343_ = l_Lean_Fmt_fmt(v_rbTk_342_, v_a_321_, v_a_340_);
if (lean_ptr_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; lean_object* v_a_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_353_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
v_a_345_ = lean_ctor_get(v___x_343_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_353_ == 0)
{
v___x_347_ = v___x_343_;
v_isShared_348_ = v_isSharedCheck_353_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_a_345_);
lean_inc(v_a_344_);
lean_dec(v___x_343_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_353_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_349_; lean_object* v___x_351_; 
v___x_349_ = l_Lean_Fmt_Layouts_parens(v_a_336_, v_a_339_, v_a_344_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_349_);
v___x_351_ = v___x_347_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_a_345_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
else
{
lean_dec(v_a_339_);
lean_dec(v_a_336_);
return v___x_343_;
}
}
else
{
lean_dec(v_a_336_);
lean_dec(v_x_320_);
return v___x_338_;
}
}
else
{
lean_dec(v___x_328_);
lean_dec(v_x_320_);
return v___x_335_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRCasesPatParen___boxed(lean_object* v_x_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Fmt_fmtRCasesPatParen(v_x_354_, v_a_355_, v_a_356_);
lean_dec_ref(v_a_355_);
return v_res_357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1(){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_364_ = l_Lean_Fmt_fmtAttribute;
v___x_365_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatParen___closed__1));
v___x_366_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___closed__1));
v___x_367_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRCasesPatParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_364_, v___x_365_, v___x_366_, v___x_367_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___boxed(lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1();
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatOne(lean_object* v_x_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatOne___closed__1));
lean_inc(v_x_379_);
v___x_383_ = l_Lean_Syntax_isOfKind(v_x_379_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; 
lean_dec(v_x_379_);
v___x_384_ = l_Lean_Fmt_Error_partialFormatter;
v___x_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v_a_381_);
return v___x_385_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = l_Lean_Syntax_getArg(v_x_379_, v___x_386_);
lean_dec(v_x_379_);
v___x_388_ = l_Lean_Fmt_fmt(v___x_387_, v_a_380_, v_a_381_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatOne___boxed(lean_object* v_x_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_Fmt_fmtRIntroPatOne(v_x_389_, v_a_390_, v_a_391_);
lean_dec_ref(v_a_390_);
return v_res_392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1(){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_399_ = l_Lean_Fmt_fmtAttribute;
v___x_400_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatOne___closed__1));
v___x_401_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___closed__1));
v___x_402_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRIntroPatOne___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_399_, v___x_400_, v___x_401_, v___x_402_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___boxed(lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1();
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatBinder(lean_object* v_x_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_419_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatBinder___closed__1));
lean_inc(v_x_416_);
v___x_420_ = l_Lean_Syntax_isOfKind(v_x_416_, v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_422_; 
lean_dec(v_x_416_);
v___x_421_ = l_Lean_Fmt_Error_partialFormatter;
v___x_422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
lean_ctor_set(v___x_422_, 1, v_a_418_);
return v___x_422_;
}
else
{
lean_object* v___x_423_; lean_object* v_lbTk_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v_typeAscriptionTk_x3f_428_; lean_object* v_type_x3f_429_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_423_ = lean_unsigned_to_nat(0u);
v_lbTk_424_ = l_Lean_Syntax_getArg(v_x_416_, v___x_423_);
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = l_Lean_Syntax_getArg(v_x_416_, v___x_425_);
v___x_442_ = lean_unsigned_to_nat(2u);
v___x_443_ = l_Lean_Syntax_getArg(v_x_416_, v___x_442_);
v___x_444_ = l_Lean_Syntax_isNone(v___x_443_);
if (v___x_444_ == 0)
{
uint8_t v___x_445_; 
lean_inc(v___x_443_);
v___x_445_ = l_Lean_Syntax_matchesNull(v___x_443_, v___x_442_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
lean_dec(v___x_443_);
lean_dec(v___x_426_);
lean_dec(v_lbTk_424_);
lean_dec(v_x_416_);
v___x_446_ = l_Lean_Fmt_Error_partialFormatter;
v___x_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v_a_418_);
return v___x_447_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_448_; lean_object* v_type_x3f_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v_typeAscriptionTk_x3f_448_ = l_Lean_Syntax_getArg(v___x_443_, v___x_423_);
v_type_x3f_449_ = l_Lean_Syntax_getArg(v___x_443_, v___x_425_);
lean_dec(v___x_443_);
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v_typeAscriptionTk_x3f_448_);
v___x_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_451_, 0, v_type_x3f_449_);
v_typeAscriptionTk_x3f_428_ = v___x_450_;
v_type_x3f_429_ = v___x_451_;
v___y_430_ = v_a_417_;
v___y_431_ = v_a_418_;
goto v___jp_427_;
}
}
else
{
lean_object* v___x_452_; 
lean_dec(v___x_443_);
v___x_452_ = lean_box(0);
v_typeAscriptionTk_x3f_428_ = v___x_452_;
v_type_x3f_429_ = v___x_452_;
v___y_430_ = v_a_417_;
v___y_431_ = v_a_418_;
goto v___jp_427_;
}
v___jp_427_:
{
lean_object* v___x_432_; lean_object* v_rbTk_433_; lean_object* v_pats_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_432_ = lean_unsigned_to_nat(3u);
v_rbTk_433_ = l_Lean_Syntax_getArg(v_x_416_, v___x_432_);
lean_dec(v_x_416_);
v_pats_434_ = l_Lean_Syntax_getArgs(v___x_426_);
lean_dec(v___x_426_);
v___x_435_ = lean_mk_empty_array_with_capacity(v___x_425_);
lean_inc_ref(v___x_435_);
v___x_436_ = lean_array_push(v___x_435_, v_lbTk_424_);
v___x_437_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatBinder___closed__2));
v___x_438_ = lean_box(0);
v___x_439_ = lean_array_push(v___x_435_, v_rbTk_433_);
v___x_440_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_440_, 0, v___x_420_);
v___x_441_ = l_Lean_Fmt_fmtBinder(v___x_436_, v_pats_434_, v___x_437_, v_typeAscriptionTk_x3f_428_, v_type_x3f_429_, v___x_438_, v___x_439_, v___x_440_, v___y_430_, v___y_431_);
lean_dec_ref_known(v___x_440_, 0);
return v___x_441_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRIntroPatBinder___boxed(lean_object* v_x_453_, lean_object* v_a_454_, lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Lean_Fmt_fmtRIntroPatBinder(v_x_453_, v_a_454_, v_a_455_);
lean_dec_ref(v_a_454_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1(){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_463_ = l_Lean_Fmt_fmtAttribute;
v___x_464_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatBinder___closed__1));
v___x_465_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___closed__1));
v___x_466_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRIntroPatBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_463_, v___x_464_, v___x_465_, v___x_466_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___boxed(lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1();
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRCases(lean_object* v_x_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v___x_480_; uint8_t v___x_481_; lean_object* v___y_483_; lean_object* v___y_484_; lean_object* v___y_485_; lean_object* v___y_486_; lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; 
v___x_480_ = ((lean_object*)(l_Lean_Fmt_fmtTacticRCases___closed__1));
lean_inc(v_x_477_);
v___x_481_ = l_Lean_Syntax_isOfKind(v_x_477_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_511_; lean_object* v___x_512_; 
lean_dec(v_x_477_);
v___x_511_ = l_Lean_Fmt_Error_partialFormatter;
v___x_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
lean_ctor_set(v___x_512_, 1, v_a_479_);
return v___x_512_;
}
else
{
lean_object* v___x_513_; lean_object* v_rcasesTk_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_withTk_x3f_518_; lean_object* v_pat_x3f_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_513_ = lean_unsigned_to_nat(0u);
v_rcasesTk_514_ = l_Lean_Syntax_getArg(v_x_477_, v___x_513_);
v___x_515_ = lean_unsigned_to_nat(1u);
v___x_516_ = l_Lean_Syntax_getArg(v_x_477_, v___x_515_);
v___x_551_ = lean_unsigned_to_nat(2u);
v___x_552_ = l_Lean_Syntax_getArg(v_x_477_, v___x_551_);
lean_dec(v_x_477_);
v___x_553_ = l_Lean_Syntax_isNone(v___x_552_);
if (v___x_553_ == 0)
{
uint8_t v___x_554_; 
lean_inc(v___x_552_);
v___x_554_ = l_Lean_Syntax_matchesNull(v___x_552_, v___x_551_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; lean_object* v___x_556_; 
lean_dec(v___x_552_);
lean_dec(v___x_516_);
lean_dec(v_rcasesTk_514_);
v___x_555_ = l_Lean_Fmt_Error_partialFormatter;
v___x_556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_555_);
lean_ctor_set(v___x_556_, 1, v_a_479_);
return v___x_556_;
}
else
{
lean_object* v_pat_x3f_557_; lean_object* v___x_558_; uint8_t v___x_559_; 
v_pat_x3f_557_ = l_Lean_Syntax_getArg(v___x_552_, v___x_515_);
v___x_558_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatLo___closed__1));
lean_inc(v_pat_x3f_557_);
v___x_559_ = l_Lean_Syntax_isOfKind(v_pat_x3f_557_, v___x_558_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___x_561_; 
lean_dec(v_pat_x3f_557_);
lean_dec(v___x_552_);
lean_dec(v___x_516_);
lean_dec(v_rcasesTk_514_);
v___x_560_ = l_Lean_Fmt_Error_partialFormatter;
v___x_561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
lean_ctor_set(v___x_561_, 1, v_a_479_);
return v___x_561_;
}
else
{
lean_object* v_withTk_x3f_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v_withTk_x3f_562_ = l_Lean_Syntax_getArg(v___x_552_, v___x_513_);
lean_dec(v___x_552_);
v___x_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_563_, 0, v_withTk_x3f_562_);
v___x_564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_564_, 0, v_pat_x3f_557_);
v_withTk_x3f_518_ = v___x_563_;
v_pat_x3f_519_ = v___x_564_;
v___y_520_ = v_a_478_;
v___y_521_ = v_a_479_;
goto v___jp_517_;
}
}
}
else
{
lean_object* v___x_565_; 
lean_dec(v___x_552_);
v___x_565_ = lean_box(0);
v_withTk_x3f_518_ = v___x_565_;
v_pat_x3f_519_ = v___x_565_;
v___y_520_ = v_a_478_;
v___y_521_ = v_a_479_;
goto v___jp_517_;
}
v___jp_517_:
{
lean_object* v___x_522_; 
v___x_522_ = l_Lean_Fmt_fmt(v_rcasesTk_514_, v___y_520_, v___y_521_);
if (lean_ptr_tag(v___x_522_) == 0)
{
lean_object* v_a_523_; lean_object* v_a_524_; lean_object* v_targets_525_; lean_object* v___x_526_; 
v_a_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_a_523_);
v_a_524_ = lean_ctor_get(v___x_522_, 1);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_522_, 2);
v_targets_525_ = l_Lean_Syntax_getArgs(v___x_516_);
lean_dec(v___x_516_);
v___x_526_ = l_Lean_Fmt_fmtTSepArray___redArg(v_targets_525_, v___y_520_, v_a_524_);
if (lean_ptr_tag(v___x_526_) == 0)
{
lean_object* v_a_527_; lean_object* v_a_528_; lean_object* v___x_529_; 
v_a_527_ = lean_ctor_get(v___x_526_, 0);
lean_inc(v_a_527_);
v_a_528_ = lean_ctor_get(v___x_526_, 1);
lean_inc(v_a_528_);
lean_dec_ref_known(v___x_526_, 2);
v___x_529_ = l_Lean_Fmt_fmt_x3f(v_withTk_x3f_518_, v___y_520_, v_a_528_);
if (lean_ptr_tag(v___x_529_) == 0)
{
lean_object* v_a_530_; lean_object* v_a_531_; lean_object* v___x_532_; 
v_a_530_ = lean_ctor_get(v___x_529_, 0);
lean_inc(v_a_530_);
v_a_531_ = lean_ctor_get(v___x_529_, 1);
lean_inc(v_a_531_);
lean_dec_ref_known(v___x_529_, 2);
v___x_532_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatTuple___closed__2));
if (!lean_is_scalar(v_pat_x3f_519_))
{
lean_object* v_val_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_541_; 
v_val_534_ = lean_ctor_get(v_pat_x3f_519_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v_pat_x3f_519_);
if (v_isSharedCheck_541_ == 0)
{
v___x_536_ = v_pat_x3f_519_;
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_val_534_);
lean_dec(v_pat_x3f_519_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_539_; 
if (v_isShared_537_ == 0)
{
v___x_539_ = v___x_536_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_val_534_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
v___y_483_ = v_a_531_;
v___y_484_ = v_a_523_;
v___y_485_ = v_a_530_;
v___y_486_ = v___x_532_;
v___y_487_ = v___y_520_;
v___y_488_ = v_a_527_;
v___y_489_ = v___x_539_;
goto v___jp_482_;
}
}
}
else
{
lean_object* v___x_533_; 
v___x_533_ = lean_box(0);
v___y_483_ = v_a_531_;
v___y_484_ = v_a_523_;
v___y_485_ = v_a_530_;
v___y_486_ = v___x_532_;
v___y_487_ = v___y_520_;
v___y_488_ = v_a_527_;
v___y_489_ = v___x_533_;
goto v___jp_482_;
}
}
else
{
lean_dec(v_a_527_);
lean_dec(v_a_523_);
lean_dec(v_pat_x3f_519_);
return v___x_529_;
}
}
else
{
lean_object* v_a_542_; lean_object* v_a_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_550_; 
lean_dec(v_a_523_);
lean_dec(v_pat_x3f_519_);
lean_dec(v_withTk_x3f_518_);
v_a_542_ = lean_ctor_get(v___x_526_, 0);
v_a_543_ = lean_ctor_get(v___x_526_, 1);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_550_ == 0)
{
v___x_545_ = v___x_526_;
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_a_543_);
lean_inc(v_a_542_);
lean_dec(v___x_526_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v___x_548_; 
if (v_isShared_546_ == 0)
{
v___x_548_ = v___x_545_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_a_542_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_a_543_);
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
lean_dec(v_pat_x3f_519_);
lean_dec(v_withTk_x3f_518_);
lean_dec(v___x_516_);
return v___x_522_;
}
}
}
v___jp_482_:
{
lean_object* v___x_490_; 
v___x_490_ = l_Lean_Fmt_fmt_x3f(v___y_489_, v___y_487_, v___y_483_);
if (lean_ptr_tag(v___x_490_) == 0)
{
lean_object* v_a_491_; lean_object* v_a_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_510_; 
v_a_491_ = lean_ctor_get(v___x_490_, 0);
v_a_492_ = lean_ctor_get(v___x_490_, 1);
v_isSharedCheck_510_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_510_ == 0)
{
v___x_494_ = v___x_490_;
v_isShared_495_ = v_isSharedCheck_510_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_a_492_);
lean_inc(v_a_491_);
lean_dec(v___x_490_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_510_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
uint8_t v___x_496_; lean_object* v___x_497_; uint8_t v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_508_; 
v___x_496_ = 1;
lean_inc_ref(v___y_486_);
v___x_497_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___y_486_, v___y_484_, v___y_488_, v___x_496_);
lean_dec_ref(v___y_488_);
v___x_498_ = 0;
v___x_499_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_485_, v_a_491_, v___x_498_);
v___x_500_ = lean_unsigned_to_nat(2u);
v___x_501_ = lean_mk_empty_array_with_capacity(v___x_500_);
v___x_502_ = lean_array_push(v___x_501_, v___x_497_);
v___x_503_ = lean_array_push(v___x_502_, v___x_499_);
v___x_504_ = 0;
v___x_505_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_505_, 0, v___x_481_);
lean_ctor_set_uint8(v___x_505_, 1, v___x_504_);
lean_ctor_set_uint8(v___x_505_, 2, v___x_504_);
lean_ctor_set_uint8(v___x_505_, 3, v___x_504_);
v___x_506_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_503_, v___x_505_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 0, v___x_506_);
v___x_508_ = v___x_494_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v___x_506_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v_a_492_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
else
{
lean_dec_ref(v___y_488_);
lean_dec_ref(v___y_485_);
lean_dec_ref(v___y_484_);
return v___x_490_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRCases___boxed(lean_object* v_x_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Fmt_fmtTacticRCases(v_x_566_, v_a_567_, v_a_568_);
lean_dec_ref(v_a_567_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1(){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_576_ = l_Lean_Fmt_fmtAttribute;
v___x_577_ = ((lean_object*)(l_Lean_Fmt_fmtTacticRCases___closed__1));
v___x_578_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___closed__1));
v___x_579_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticRCases___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_576_, v___x_577_, v___x_578_, v___x_579_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___boxed(lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1();
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticObtain(lean_object* v_x_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v___x_593_; uint8_t v___x_594_; uint8_t v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; 
v___x_593_ = ((lean_object*)(l_Lean_Fmt_fmtTacticObtain___closed__1));
lean_inc(v_x_590_);
v___x_594_ = l_Lean_Syntax_isOfKind(v_x_590_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_625_; 
lean_dec(v_x_590_);
v___x_624_ = l_Lean_Fmt_Error_partialFormatter;
v___x_625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v_a_592_);
return v___x_625_;
}
else
{
lean_object* v___x_626_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v_obtainTk_681_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v_assignTk_x3f_687_; lean_object* v_vals_x3f_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___x_705_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v_colonTk_x3f_709_; lean_object* v_type_x3f_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v_pat_x3f_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___x_740_; uint8_t v___x_741_; 
v___x_626_ = lean_unsigned_to_nat(0u);
v_obtainTk_681_ = l_Lean_Syntax_getArg(v_x_590_, v___x_626_);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_740_ = l_Lean_Syntax_getArg(v_x_590_, v___x_705_);
v___x_741_ = l_Lean_Syntax_isNone(v___x_740_);
if (v___x_741_ == 0)
{
uint8_t v___x_742_; 
lean_inc(v___x_740_);
v___x_742_ = l_Lean_Syntax_matchesNull(v___x_740_, v___x_705_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; 
lean_dec(v___x_740_);
lean_dec(v_obtainTk_681_);
lean_dec(v_x_590_);
v___x_743_ = l_Lean_Fmt_Error_partialFormatter;
v___x_744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
lean_ctor_set(v___x_744_, 1, v_a_592_);
return v___x_744_;
}
else
{
lean_object* v_pat_x3f_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_pat_x3f_745_ = l_Lean_Syntax_getArg(v___x_740_, v___x_626_);
lean_dec(v___x_740_);
v___x_746_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatMed___closed__4));
lean_inc(v_pat_x3f_745_);
v___x_747_ = l_Lean_Syntax_isOfKind(v_pat_x3f_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; 
lean_dec(v_pat_x3f_745_);
lean_dec(v_obtainTk_681_);
lean_dec(v_x_590_);
v___x_748_ = l_Lean_Fmt_Error_partialFormatter;
v___x_749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
lean_ctor_set(v___x_749_, 1, v_a_592_);
return v___x_749_;
}
else
{
lean_object* v___x_750_; 
v___x_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_750_, 0, v_pat_x3f_745_);
v_pat_x3f_726_ = v___x_750_;
v___y_727_ = v_a_591_;
v___y_728_ = v_a_592_;
goto v___jp_725_;
}
}
}
else
{
lean_object* v___x_751_; 
lean_dec(v___x_740_);
v___x_751_ = lean_box(0);
v_pat_x3f_726_ = v___x_751_;
v___y_727_ = v_a_591_;
v___y_728_ = v_a_592_;
goto v___jp_725_;
}
v___jp_627_:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_Fmt_fmt_x3f(v___y_636_, v___y_632_, v___y_635_);
if (lean_ptr_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v_a_639_; lean_object* v___x_640_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
v_a_639_ = lean_ctor_get(v___x_637_, 1);
lean_inc(v_a_639_);
lean_dec_ref_known(v___x_637_, 2);
v___x_640_ = l_Lean_Fmt_fmt_x3f(v___y_630_, v___y_632_, v_a_639_);
if (lean_ptr_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v_a_642_; uint8_t v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_a_641_);
v_a_642_ = lean_ctor_get(v___x_640_, 1);
lean_inc(v_a_642_);
lean_dec_ref_known(v___x_640_, 2);
v___x_643_ = 0;
v___x_644_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_644_, 0, v___x_594_);
lean_ctor_set_uint8(v___x_644_, 1, v___x_643_);
lean_ctor_set_uint8(v___x_644_, 2, v___x_594_);
lean_ctor_set_uint8(v___x_644_, 3, v___x_594_);
v___x_645_ = l_Lean_Fmt_Layouts_typeAscription(v___y_634_, v___y_631_, v_a_638_, v___x_644_);
lean_dec_ref_known(v___x_644_, 0);
v___x_646_ = lean_mk_empty_array_with_capacity(v___y_628_);
v___x_647_ = lean_array_push(v___x_646_, v___y_629_);
v___x_648_ = lean_array_push(v___x_647_, v___x_645_);
v___x_649_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_649_, 0, v___x_594_);
lean_ctor_set_uint8(v___x_649_, 1, v___x_643_);
lean_ctor_set_uint8(v___x_649_, 2, v___x_643_);
lean_ctor_set_uint8(v___x_649_, 3, v___x_643_);
v___x_650_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_648_, v___x_649_);
v___x_651_ = ((lean_object*)(l_Lean_Fmt_fmtRCasesPatTuple___closed__2));
if (!lean_is_scalar(v___y_633_))
{
lean_object* v_val_653_; 
v_val_653_ = lean_ctor_get(v___y_633_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___y_633_, 1);
v___y_596_ = v___x_643_;
v___y_597_ = v_a_641_;
v___y_598_ = v_a_642_;
v___y_599_ = v___x_650_;
v___y_600_ = v___x_651_;
v___y_601_ = v___y_632_;
v___y_602_ = v_val_653_;
goto v___jp_595_;
}
else
{
lean_object* v___x_652_; 
v___x_652_ = ((lean_object*)(l_Lean_Fmt_fmtRIntroPatBinder___closed__2));
v___y_596_ = v___x_643_;
v___y_597_ = v_a_641_;
v___y_598_ = v_a_642_;
v___y_599_ = v___x_650_;
v___y_600_ = v___x_651_;
v___y_601_ = v___y_632_;
v___y_602_ = v___x_652_;
goto v___jp_595_;
}
}
else
{
lean_dec(v_a_638_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_631_);
lean_dec_ref(v___y_629_);
return v___x_640_;
}
}
else
{
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v___x_637_;
}
}
v___jp_654_:
{
lean_object* v___x_664_; 
v___x_664_ = l_Lean_Fmt_fmt_x3f(v___y_663_, v___y_661_, v___y_657_);
if (lean_ptr_tag(v___x_664_) == 0)
{
lean_object* v_a_665_; lean_object* v_a_666_; lean_object* v___x_667_; 
v_a_665_ = lean_ctor_get(v___x_664_, 0);
lean_inc(v_a_665_);
v_a_666_ = lean_ctor_get(v___x_664_, 1);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_664_, 2);
v___x_667_ = l_Lean_Fmt_fmt_x3f(v___y_660_, v___y_661_, v_a_666_);
if (lean_ptr_tag(v___x_667_) == 0)
{
if (!lean_is_scalar(v___y_655_))
{
lean_object* v_a_671_; lean_object* v_a_672_; lean_object* v_val_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_680_; 
v_a_671_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_671_);
v_a_672_ = lean_ctor_get(v___x_667_, 1);
lean_inc(v_a_672_);
lean_dec_ref_known(v___x_667_, 2);
v_val_673_ = lean_ctor_get(v___y_655_, 0);
v_isSharedCheck_680_ = !lean_is_exclusive(v___y_655_);
if (v_isSharedCheck_680_ == 0)
{
v___x_675_ = v___y_655_;
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_val_673_);
lean_dec(v___y_655_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_678_; 
if (v_isShared_676_ == 0)
{
v___x_678_ = v___x_675_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_val_673_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
v___y_628_ = v___y_656_;
v___y_629_ = v___y_658_;
v___y_630_ = v___y_659_;
v___y_631_ = v_a_671_;
v___y_632_ = v___y_661_;
v___y_633_ = v___y_662_;
v___y_634_ = v_a_665_;
v___y_635_ = v_a_672_;
v___y_636_ = v___x_678_;
goto v___jp_627_;
}
}
}
else
{
lean_object* v_a_668_; lean_object* v_a_669_; lean_object* v___x_670_; 
v_a_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_668_);
v_a_669_ = lean_ctor_get(v___x_667_, 1);
lean_inc(v_a_669_);
lean_dec_ref_known(v___x_667_, 2);
v___x_670_ = lean_box(0);
v___y_628_ = v___y_656_;
v___y_629_ = v___y_658_;
v___y_630_ = v___y_659_;
v___y_631_ = v_a_668_;
v___y_632_ = v___y_661_;
v___y_633_ = v___y_662_;
v___y_634_ = v_a_665_;
v___y_635_ = v_a_669_;
v___y_636_ = v___x_670_;
goto v___jp_627_;
}
}
else
{
lean_dec(v_a_665_);
lean_dec(v___y_662_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_655_);
return v___x_667_;
}
}
else
{
lean_dec(v___y_662_);
lean_dec(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_655_);
return v___x_664_;
}
}
v___jp_682_:
{
lean_object* v___x_691_; 
v___x_691_ = l_Lean_Fmt_fmt(v_obtainTk_681_, v___y_689_, v___y_690_);
if (lean_ptr_tag(v___x_691_) == 0)
{
if (!lean_is_scalar(v___y_686_))
{
lean_object* v_a_695_; lean_object* v_a_696_; lean_object* v_val_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_704_; 
v_a_695_ = lean_ctor_get(v___x_691_, 0);
lean_inc(v_a_695_);
v_a_696_ = lean_ctor_get(v___x_691_, 1);
lean_inc(v_a_696_);
lean_dec_ref_known(v___x_691_, 2);
v_val_697_ = lean_ctor_get(v___y_686_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___y_686_);
if (v_isSharedCheck_704_ == 0)
{
v___x_699_ = v___y_686_;
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_val_697_);
lean_dec(v___y_686_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_702_; 
if (v_isShared_700_ == 0)
{
v___x_702_ = v___x_699_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_val_697_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
v___y_655_ = v___y_684_;
v___y_656_ = v___y_683_;
v___y_657_ = v_a_696_;
v___y_658_ = v_a_695_;
v___y_659_ = v_assignTk_x3f_687_;
v___y_660_ = v___y_685_;
v___y_661_ = v___y_689_;
v___y_662_ = v_vals_x3f_688_;
v___y_663_ = v___x_702_;
goto v___jp_654_;
}
}
}
else
{
lean_object* v_a_692_; lean_object* v_a_693_; lean_object* v___x_694_; 
v_a_692_ = lean_ctor_get(v___x_691_, 0);
lean_inc(v_a_692_);
v_a_693_ = lean_ctor_get(v___x_691_, 1);
lean_inc(v_a_693_);
lean_dec_ref_known(v___x_691_, 2);
v___x_694_ = lean_box(0);
v___y_655_ = v___y_684_;
v___y_656_ = v___y_683_;
v___y_657_ = v_a_693_;
v___y_658_ = v_a_692_;
v___y_659_ = v_assignTk_x3f_687_;
v___y_660_ = v___y_685_;
v___y_661_ = v___y_689_;
v___y_662_ = v_vals_x3f_688_;
v___y_663_ = v___x_694_;
goto v___jp_654_;
}
}
else
{
lean_dec(v_vals_x3f_688_);
lean_dec(v_assignTk_x3f_687_);
lean_dec(v___y_686_);
lean_dec(v___y_685_);
lean_dec(v___y_684_);
return v___x_691_;
}
}
v___jp_706_:
{
lean_object* v___x_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_713_ = lean_unsigned_to_nat(3u);
v___x_714_ = l_Lean_Syntax_getArg(v_x_590_, v___x_713_);
lean_dec(v_x_590_);
v___x_715_ = l_Lean_Syntax_isNone(v___x_714_);
if (v___x_715_ == 0)
{
uint8_t v___x_716_; 
lean_inc(v___x_714_);
v___x_716_ = l_Lean_Syntax_matchesNull(v___x_714_, v___y_707_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; 
lean_dec(v___x_714_);
lean_dec(v_type_x3f_710_);
lean_dec(v_colonTk_x3f_709_);
lean_dec(v___y_708_);
lean_dec(v_obtainTk_681_);
v___x_717_ = l_Lean_Fmt_Error_partialFormatter;
v___x_718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
lean_ctor_set(v___x_718_, 1, v___y_712_);
return v___x_718_;
}
else
{
lean_object* v_assignTk_x3f_719_; lean_object* v___x_720_; lean_object* v_vals_x3f_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_assignTk_x3f_719_ = l_Lean_Syntax_getArg(v___x_714_, v___x_626_);
v___x_720_ = l_Lean_Syntax_getArg(v___x_714_, v___x_705_);
lean_dec(v___x_714_);
v_vals_x3f_721_ = l_Lean_Syntax_getArgs(v___x_720_);
lean_dec(v___x_720_);
v___x_722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_722_, 0, v_assignTk_x3f_719_);
v___x_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_723_, 0, v_vals_x3f_721_);
v___y_683_ = v___y_707_;
v___y_684_ = v_type_x3f_710_;
v___y_685_ = v_colonTk_x3f_709_;
v___y_686_ = v___y_708_;
v_assignTk_x3f_687_ = v___x_722_;
v_vals_x3f_688_ = v___x_723_;
v___y_689_ = v___y_711_;
v___y_690_ = v___y_712_;
goto v___jp_682_;
}
}
else
{
lean_object* v___x_724_; 
lean_dec(v___x_714_);
v___x_724_ = lean_box(0);
v___y_683_ = v___y_707_;
v___y_684_ = v_type_x3f_710_;
v___y_685_ = v_colonTk_x3f_709_;
v___y_686_ = v___y_708_;
v_assignTk_x3f_687_ = v___x_724_;
v_vals_x3f_688_ = v___x_724_;
v___y_689_ = v___y_711_;
v___y_690_ = v___y_712_;
goto v___jp_682_;
}
}
v___jp_725_:
{
lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_729_ = lean_unsigned_to_nat(2u);
v___x_730_ = l_Lean_Syntax_getArg(v_x_590_, v___x_729_);
v___x_731_ = l_Lean_Syntax_isNone(v___x_730_);
if (v___x_731_ == 0)
{
uint8_t v___x_732_; 
lean_inc(v___x_730_);
v___x_732_ = l_Lean_Syntax_matchesNull(v___x_730_, v___x_729_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_734_; 
lean_dec(v___x_730_);
lean_dec(v_pat_x3f_726_);
lean_dec(v_obtainTk_681_);
lean_dec(v_x_590_);
v___x_733_ = l_Lean_Fmt_Error_partialFormatter;
v___x_734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___y_728_);
return v___x_734_;
}
else
{
lean_object* v_colonTk_x3f_735_; lean_object* v_type_x3f_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
v_colonTk_x3f_735_ = l_Lean_Syntax_getArg(v___x_730_, v___x_626_);
v_type_x3f_736_ = l_Lean_Syntax_getArg(v___x_730_, v___x_705_);
lean_dec(v___x_730_);
v___x_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_737_, 0, v_colonTk_x3f_735_);
v___x_738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_738_, 0, v_type_x3f_736_);
v___y_707_ = v___x_729_;
v___y_708_ = v_pat_x3f_726_;
v_colonTk_x3f_709_ = v___x_737_;
v_type_x3f_710_ = v___x_738_;
v___y_711_ = v___y_727_;
v___y_712_ = v___y_728_;
goto v___jp_706_;
}
}
else
{
lean_object* v___x_739_; 
lean_dec(v___x_730_);
v___x_739_ = lean_box(0);
v___y_707_ = v___x_729_;
v___y_708_ = v_pat_x3f_726_;
v_colonTk_x3f_709_ = v___x_739_;
v_type_x3f_710_ = v___x_739_;
v___y_711_ = v___y_727_;
v___y_712_ = v___y_728_;
goto v___jp_706_;
}
}
}
v___jp_595_:
{
lean_object* v___x_603_; 
v___x_603_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_602_, v___y_601_, v___y_598_);
if (lean_ptr_tag(v___x_603_) == 0)
{
lean_object* v_a_604_; lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_614_; 
v_a_604_ = lean_ctor_get(v___x_603_, 0);
v_a_605_ = lean_ctor_get(v___x_603_, 1);
v_isSharedCheck_614_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_614_ == 0)
{
v___x_607_ = v___x_603_;
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_inc(v_a_604_);
lean_dec(v___x_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_612_; 
lean_inc_ref(v___y_600_);
v___x_609_ = l_Lean_Fmt_Layouts_sepHorizontalOrVertical(v___y_600_, v_a_604_, v___x_594_);
lean_dec(v_a_604_);
v___x_610_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___y_599_, v___y_597_, v___x_609_, v___y_596_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_610_);
v___x_612_ = v___x_607_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v_a_605_);
v___x_612_ = v_reuseFailAlloc_613_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
return v___x_612_;
}
}
}
else
{
lean_object* v_a_615_; lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_dec_ref(v___y_599_);
lean_dec_ref(v___y_597_);
v_a_615_ = lean_ctor_get(v___x_603_, 0);
v_a_616_ = lean_ctor_get(v___x_603_, 1);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_603_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_inc(v_a_615_);
lean_dec(v___x_603_);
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
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_615_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_a_616_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticObtain___boxed(lean_object* v_x_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_Lean_Fmt_fmtTacticObtain(v_x_752_, v_a_753_, v_a_754_);
lean_dec_ref(v_a_753_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1(){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_762_ = l_Lean_Fmt_fmtAttribute;
v___x_763_ = ((lean_object*)(l_Lean_Fmt_fmtTacticObtain___closed__1));
v___x_764_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___closed__1));
v___x_765_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticObtain___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_762_, v___x_763_, v___x_764_, v___x_765_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___boxed(lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1();
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRIntro(lean_object* v_x_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___x_779_; uint8_t v___x_780_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; 
v___x_779_ = ((lean_object*)(l_Lean_Fmt_fmtTacticRIntro___closed__1));
lean_inc(v_x_776_);
v___x_780_ = l_Lean_Syntax_isOfKind(v_x_776_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; 
lean_dec(v_x_776_);
v___x_808_ = l_Lean_Fmt_Error_partialFormatter;
v___x_809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
lean_ctor_set(v___x_809_, 1, v_a_778_);
return v___x_809_;
}
else
{
lean_object* v___x_810_; lean_object* v_rintroTk_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v_colonTk_x3f_815_; lean_object* v_type_x3f_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_810_ = lean_unsigned_to_nat(0u);
v_rintroTk_811_ = l_Lean_Syntax_getArg(v_x_776_, v___x_810_);
v___x_812_ = lean_unsigned_to_nat(1u);
v___x_813_ = l_Lean_Syntax_getArg(v_x_776_, v___x_812_);
v___x_849_ = lean_unsigned_to_nat(2u);
v___x_850_ = l_Lean_Syntax_getArg(v_x_776_, v___x_849_);
lean_dec(v_x_776_);
v___x_851_ = l_Lean_Syntax_isNone(v___x_850_);
if (v___x_851_ == 0)
{
uint8_t v___x_852_; 
lean_inc(v___x_850_);
v___x_852_ = l_Lean_Syntax_matchesNull(v___x_850_, v___x_849_);
if (v___x_852_ == 0)
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v___x_850_);
lean_dec(v___x_813_);
lean_dec(v_rintroTk_811_);
v___x_853_ = l_Lean_Fmt_Error_partialFormatter;
v___x_854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
lean_ctor_set(v___x_854_, 1, v_a_778_);
return v___x_854_;
}
else
{
lean_object* v_colonTk_x3f_855_; lean_object* v_type_x3f_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v_colonTk_x3f_855_ = l_Lean_Syntax_getArg(v___x_850_, v___x_810_);
v_type_x3f_856_ = l_Lean_Syntax_getArg(v___x_850_, v___x_812_);
lean_dec(v___x_850_);
v___x_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_857_, 0, v_colonTk_x3f_855_);
v___x_858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_858_, 0, v_type_x3f_856_);
v_colonTk_x3f_815_ = v___x_857_;
v_type_x3f_816_ = v___x_858_;
v___y_817_ = v_a_777_;
v___y_818_ = v_a_778_;
goto v___jp_814_;
}
}
else
{
lean_object* v___x_859_; 
lean_dec(v___x_850_);
v___x_859_ = lean_box(0);
v_colonTk_x3f_815_ = v___x_859_;
v_type_x3f_816_ = v___x_859_;
v___y_817_ = v_a_777_;
v___y_818_ = v_a_778_;
goto v___jp_814_;
}
v___jp_814_:
{
lean_object* v___x_819_; 
v___x_819_ = l_Lean_Fmt_fmt(v_rintroTk_811_, v___y_817_, v___y_818_);
if (lean_ptr_tag(v___x_819_) == 0)
{
lean_object* v_a_820_; lean_object* v_a_821_; lean_object* v_pats_822_; lean_object* v___x_823_; 
v_a_820_ = lean_ctor_get(v___x_819_, 0);
lean_inc(v_a_820_);
v_a_821_ = lean_ctor_get(v___x_819_, 1);
lean_inc(v_a_821_);
lean_dec_ref_known(v___x_819_, 2);
v_pats_822_ = l_Lean_Syntax_getArgs(v___x_813_);
lean_dec(v___x_813_);
v___x_823_ = l_Lean_Fmt_fmtArray___redArg(v_pats_822_, v___y_817_, v_a_821_);
if (lean_ptr_tag(v___x_823_) == 0)
{
lean_object* v_a_824_; lean_object* v_a_825_; lean_object* v___x_826_; 
v_a_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_a_824_);
v_a_825_ = lean_ctor_get(v___x_823_, 1);
lean_inc(v_a_825_);
lean_dec_ref_known(v___x_823_, 2);
v___x_826_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_815_, v___y_817_, v_a_825_);
if (lean_ptr_tag(v___x_826_) == 0)
{
if (!lean_is_scalar(v_type_x3f_816_))
{
lean_object* v_a_830_; lean_object* v_a_831_; lean_object* v_val_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_839_; 
v_a_830_ = lean_ctor_get(v___x_826_, 0);
lean_inc(v_a_830_);
v_a_831_ = lean_ctor_get(v___x_826_, 1);
lean_inc(v_a_831_);
lean_dec_ref_known(v___x_826_, 2);
v_val_832_ = lean_ctor_get(v_type_x3f_816_, 0);
v_isSharedCheck_839_ = !lean_is_exclusive(v_type_x3f_816_);
if (v_isSharedCheck_839_ == 0)
{
v___x_834_ = v_type_x3f_816_;
v_isShared_835_ = v_isSharedCheck_839_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_val_832_);
lean_dec(v_type_x3f_816_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_839_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_837_; 
if (v_isShared_835_ == 0)
{
v___x_837_ = v___x_834_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_val_832_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
v___y_782_ = v_a_820_;
v___y_783_ = v_a_831_;
v___y_784_ = v_a_830_;
v___y_785_ = v_a_824_;
v___y_786_ = v___y_817_;
v___y_787_ = v___x_837_;
goto v___jp_781_;
}
}
}
else
{
lean_object* v_a_827_; lean_object* v_a_828_; lean_object* v___x_829_; 
v_a_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc(v_a_827_);
v_a_828_ = lean_ctor_get(v___x_826_, 1);
lean_inc(v_a_828_);
lean_dec_ref_known(v___x_826_, 2);
v___x_829_ = lean_box(0);
v___y_782_ = v_a_820_;
v___y_783_ = v_a_828_;
v___y_784_ = v_a_827_;
v___y_785_ = v_a_824_;
v___y_786_ = v___y_817_;
v___y_787_ = v___x_829_;
goto v___jp_781_;
}
}
else
{
lean_dec(v_a_824_);
lean_dec(v_a_820_);
lean_dec(v_type_x3f_816_);
return v___x_826_;
}
}
else
{
lean_object* v_a_840_; lean_object* v_a_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_848_; 
lean_dec(v_a_820_);
lean_dec(v_type_x3f_816_);
lean_dec(v_colonTk_x3f_815_);
v_a_840_ = lean_ctor_get(v___x_823_, 0);
v_a_841_ = lean_ctor_get(v___x_823_, 1);
v_isSharedCheck_848_ = !lean_is_exclusive(v___x_823_);
if (v_isSharedCheck_848_ == 0)
{
v___x_843_ = v___x_823_;
v_isShared_844_ = v_isSharedCheck_848_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_a_841_);
lean_inc(v_a_840_);
lean_dec(v___x_823_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_848_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_846_; 
if (v_isShared_844_ == 0)
{
v___x_846_ = v___x_843_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_a_840_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_a_841_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
else
{
lean_dec(v_type_x3f_816_);
lean_dec(v_colonTk_x3f_815_);
lean_dec(v___x_813_);
return v___x_819_;
}
}
}
v___jp_781_:
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_Fmt_fmt_x3f(v___y_787_, v___y_786_, v___y_783_);
if (lean_ptr_tag(v___x_788_) == 0)
{
lean_object* v_a_789_; lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_807_; 
v_a_789_ = lean_ctor_get(v___x_788_, 0);
v_a_790_ = lean_ctor_get(v___x_788_, 1);
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_788_);
if (v_isSharedCheck_807_ == 0)
{
v___x_792_ = v___x_788_;
v_isShared_793_ = v_isSharedCheck_807_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_inc(v_a_789_);
lean_dec(v___x_788_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_807_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_794_; uint8_t v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_794_ = l_Lean_Fmt_Layouts_fill(v___y_785_);
lean_dec_ref(v___y_785_);
v___x_795_ = 0;
v___x_796_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_796_, 0, v___x_780_);
lean_ctor_set_uint8(v___x_796_, 1, v___x_795_);
lean_ctor_set_uint8(v___x_796_, 2, v___x_780_);
lean_ctor_set_uint8(v___x_796_, 3, v___x_780_);
v___x_797_ = l_Lean_Fmt_Layouts_typeAscription(v___x_794_, v___y_784_, v_a_789_, v___x_796_);
lean_dec_ref_known(v___x_796_, 0);
v___x_798_ = lean_unsigned_to_nat(2u);
v___x_799_ = lean_mk_empty_array_with_capacity(v___x_798_);
v___x_800_ = lean_array_push(v___x_799_, v___y_782_);
v___x_801_ = lean_array_push(v___x_800_, v___x_797_);
v___x_802_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_802_, 0, v___x_780_);
lean_ctor_set_uint8(v___x_802_, 1, v___x_795_);
lean_ctor_set_uint8(v___x_802_, 2, v___x_795_);
lean_ctor_set_uint8(v___x_802_, 3, v___x_795_);
v___x_803_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_801_, v___x_802_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 0, v___x_803_);
v___x_805_ = v___x_792_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_a_790_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
else
{
lean_dec_ref(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec_ref(v___y_782_);
return v___x_788_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticRIntro___boxed(lean_object* v_x_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_Lean_Fmt_fmtTacticRIntro(v_x_860_, v_a_861_, v_a_862_);
lean_dec_ref(v_a_861_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1(){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_870_ = l_Lean_Fmt_fmtAttribute;
v___x_871_ = ((lean_object*)(l_Lean_Fmt_fmtTacticRIntro___closed__1));
v___x_872_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___closed__1));
v___x_873_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticRIntro___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_870_, v___x_871_, v___x_872_, v___x_873_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___boxed(lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1();
v_res_877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_877_, 0, _res.v0);
}
return v_res_877_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_RCases(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatMed___regBuiltin_Lean_Fmt_fmtRCasesPatMed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatLo___regBuiltin_Lean_Fmt_fmtRCasesPatLo__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatOne___regBuiltin_Lean_Fmt_fmtRCasesPatOne__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatExplicit___regBuiltin_Lean_Fmt_fmtRCasesPatExplicit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatTuple___regBuiltin_Lean_Fmt_fmtRCasesPatTuple__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRCasesPatParen___regBuiltin_Lean_Fmt_fmtRCasesPatParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatOne___regBuiltin_Lean_Fmt_fmtRIntroPatOne__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtRIntroPatBinder___regBuiltin_Lean_Fmt_fmtRIntroPatBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRCases___regBuiltin_Lean_Fmt_fmtTacticRCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticObtain___regBuiltin_Lean_Fmt_fmtTacticObtain__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_RCases_0__Lean_Fmt_fmtTacticRIntro___regBuiltin_Lean_Fmt_fmtTacticRIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_RCases(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_RCases(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_RCases(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_RCases(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_RCases(builtin);
}
#ifdef __cplusplus
}
#endif
