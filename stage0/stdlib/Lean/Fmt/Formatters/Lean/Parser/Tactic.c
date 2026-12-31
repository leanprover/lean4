// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Tactic
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Lean.Parser.Term.Basic meta import Lean.Parser.Tactic import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnknownTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnknownTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unknown"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 186, 215, 255, 42, 124, 128, 137)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtUnknownTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__6 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(115, 107, 85, 51, 88, 178, 24, 153)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "match"};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 36, 240, 216, 203, 28, 130, 220)}};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__4_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "motive"};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__7_value),LEAN_SCALAR_PTR_LITERAL(81, 58, 182, 248, 224, 44, 170, 90)}};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtTacticMatch___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "generalizingParam"};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__9_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticMatch___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__10_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__9_value),LEAN_SCALAR_PTR_LITERAL(147, 206, 52, 232, 193, 222, 34, 109)}};
static const lean_object* l_Lean_Fmt_fmtTacticMatch___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtTacticMatch___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticMatch(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticMatch___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtTacticMatch"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(218, 138, 214, 111, 200, 217, 115, 35)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIntroMatch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "introMatch"};
static const lean_object* l_Lean_Fmt_fmtIntroMatch___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtIntroMatch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 42, 46, 143, 104, 41, 172, 166)}};
static const lean_object* l_Lean_Fmt_fmtIntroMatch___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIntroMatch___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIntroMatch(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIntroMatch___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtIntroMatch"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 73, 87, 37, 132, 116, 70, 157)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnknownTactic(lean_object* v_stx_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_1_, v___x_4_, v_a_3_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v_a_7_; lean_object* v___x_8_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_6_);
v_a_7_ = lean_ctor_get(v___x_5_, 1);
lean_inc(v_a_7_);
lean_dec_ref_known(v___x_5_, 2);
v___x_8_ = l_Lean_Fmt_fmt(v_a_6_, v_a_2_, v_a_7_);
return v___x_8_;
}
else
{
lean_object* v_a_9_; lean_object* v_a_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_17_; 
v_a_9_ = lean_ctor_get(v___x_5_, 0);
v_a_10_ = lean_ctor_get(v___x_5_, 1);
v_isSharedCheck_17_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_17_ == 0)
{
v___x_12_ = v___x_5_;
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_a_10_);
lean_inc(v_a_9_);
lean_dec(v___x_5_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___x_15_; 
if (v_isShared_13_ == 0)
{
v___x_15_ = v___x_12_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_a_9_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v_a_10_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnknownTactic___boxed(lean_object* v_stx_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l_Lean_Fmt_fmtUnknownTactic(v_stx_18_, v_a_19_, v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_stx_18_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_38_ = l_Lean_Fmt_fmtAttribute;
v___x_39_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__4));
v___x_40_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___closed__7));
v___x_41_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnknownTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_38_, v___x_39_, v___x_40_, v___x_41_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___boxed(lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1();
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticMatch(lean_object* v_x_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_77_; uint8_t v___x_78_; lean_object* v___y_80_; lean_object* v___y_81_; lean_object* v___y_82_; lean_object* v___y_83_; lean_object* v___y_84_; lean_object* v___y_85_; lean_object* v___y_86_; lean_object* v___y_87_; lean_object* v___y_88_; lean_object* v___y_89_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___y_132_; lean_object* v___y_133_; lean_object* v___y_134_; lean_object* v___y_135_; lean_object* v___y_136_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v___y_139_; 
v___x_77_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__1));
lean_inc(v_x_74_);
v___x_78_ = l_Lean_Syntax_isOfKind(v_x_74_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; 
lean_dec(v_x_74_);
v___x_154_ = l_Lean_Fmt_Error_partialFormatter;
v___x_155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v_a_76_);
return v___x_155_;
}
else
{
lean_object* v___x_156_; lean_object* v_matchTk_157_; lean_object* v___y_159_; lean_object* v_motive_x3f_160_; lean_object* v___y_161_; lean_object* v___y_162_; lean_object* v___x_187_; lean_object* v_generalizingParam_x3f_189_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v_matchTk_157_ = l_Lean_Syntax_getArg(v_x_74_, v___x_156_);
v___x_187_ = lean_unsigned_to_nat(1u);
v___x_205_ = l_Lean_Syntax_getArg(v_x_74_, v___x_187_);
v___x_206_ = l_Lean_Syntax_isNone(v___x_205_);
if (v___x_206_ == 0)
{
uint8_t v___x_207_; 
lean_inc(v___x_205_);
v___x_207_ = l_Lean_Syntax_matchesNull(v___x_205_, v___x_187_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v___x_209_; 
lean_dec(v___x_205_);
lean_dec(v_matchTk_157_);
lean_dec(v_x_74_);
v___x_208_ = l_Lean_Fmt_Error_partialFormatter;
v___x_209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
lean_ctor_set(v___x_209_, 1, v_a_76_);
return v___x_209_;
}
else
{
lean_object* v_generalizingParam_x3f_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v_generalizingParam_x3f_210_ = l_Lean_Syntax_getArg(v___x_205_, v___x_156_);
lean_dec(v___x_205_);
v___x_211_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__10));
lean_inc(v_generalizingParam_x3f_210_);
v___x_212_ = l_Lean_Syntax_isOfKind(v_generalizingParam_x3f_210_, v___x_211_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_dec(v_generalizingParam_x3f_210_);
lean_dec(v_matchTk_157_);
lean_dec(v_x_74_);
v___x_213_ = l_Lean_Fmt_Error_partialFormatter;
v___x_214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v_a_76_);
return v___x_214_;
}
else
{
lean_object* v___x_215_; 
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v_generalizingParam_x3f_210_);
v_generalizingParam_x3f_189_ = v___x_215_;
v___y_190_ = v_a_75_;
v___y_191_ = v_a_76_;
goto v___jp_188_;
}
}
}
else
{
lean_object* v___x_216_; 
lean_dec(v___x_205_);
v___x_216_ = lean_box(0);
v_generalizingParam_x3f_189_ = v___x_216_;
v___y_190_ = v_a_75_;
v___y_191_ = v_a_76_;
goto v___jp_188_;
}
v___jp_158_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_163_ = lean_unsigned_to_nat(5u);
v___x_164_ = l_Lean_Syntax_getArg(v_x_74_, v___x_163_);
v___x_165_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__5));
lean_inc(v___x_164_);
v___x_166_ = l_Lean_Syntax_isOfKind(v___x_164_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; 
lean_dec(v___x_164_);
lean_dec(v_motive_x3f_160_);
lean_dec(v___y_159_);
lean_dec(v_matchTk_157_);
lean_dec(v_x_74_);
v___x_167_ = l_Lean_Fmt_Error_partialFormatter;
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v___y_162_);
return v___x_168_;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_Fmt_fmt(v_matchTk_157_, v___y_161_, v___y_162_);
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; lean_object* v_a_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v_withTk_175_; lean_object* v___x_176_; lean_object* v_matchDiscrs_177_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
v_a_171_ = lean_ctor_get(v___x_169_, 1);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_169_, 2);
v___x_172_ = lean_unsigned_to_nat(3u);
v___x_173_ = l_Lean_Syntax_getArg(v_x_74_, v___x_172_);
v___x_174_ = lean_unsigned_to_nat(4u);
v_withTk_175_ = l_Lean_Syntax_getArg(v_x_74_, v___x_174_);
lean_dec(v_x_74_);
v___x_176_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__6));
v_matchDiscrs_177_ = l_Lean_Syntax_getArgs(v___x_173_);
lean_dec(v___x_173_);
if (!lean_is_scalar(v___y_159_))
{
lean_object* v_val_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_186_; 
v_val_179_ = lean_ctor_get(v___y_159_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___y_159_);
if (v_isSharedCheck_186_ == 0)
{
v___x_181_ = v___y_159_;
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_val_179_);
lean_dec(v___y_159_);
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
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_val_179_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
v___y_130_ = v_a_171_;
v___y_131_ = v___x_172_;
v___y_132_ = v_withTk_175_;
v___y_133_ = v___x_176_;
v___y_134_ = v_motive_x3f_160_;
v___y_135_ = v___x_164_;
v___y_136_ = v___y_161_;
v___y_137_ = v_a_170_;
v___y_138_ = v_matchDiscrs_177_;
v___y_139_ = v___x_184_;
goto v___jp_129_;
}
}
}
else
{
lean_object* v___x_178_; 
v___x_178_ = lean_box(0);
v___y_130_ = v_a_171_;
v___y_131_ = v___x_172_;
v___y_132_ = v_withTk_175_;
v___y_133_ = v___x_176_;
v___y_134_ = v_motive_x3f_160_;
v___y_135_ = v___x_164_;
v___y_136_ = v___y_161_;
v___y_137_ = v_a_170_;
v___y_138_ = v_matchDiscrs_177_;
v___y_139_ = v___x_178_;
goto v___jp_129_;
}
}
else
{
lean_dec(v___x_164_);
lean_dec(v_motive_x3f_160_);
lean_dec(v___y_159_);
lean_dec(v_x_74_);
return v___x_169_;
}
}
}
v___jp_188_:
{
lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_192_ = lean_unsigned_to_nat(2u);
v___x_193_ = l_Lean_Syntax_getArg(v_x_74_, v___x_192_);
v___x_194_ = l_Lean_Syntax_isNone(v___x_193_);
if (v___x_194_ == 0)
{
uint8_t v___x_195_; 
lean_inc(v___x_193_);
v___x_195_ = l_Lean_Syntax_matchesNull(v___x_193_, v___x_187_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; lean_object* v___x_197_; 
lean_dec(v___x_193_);
lean_dec(v_generalizingParam_x3f_189_);
lean_dec(v_matchTk_157_);
lean_dec(v_x_74_);
v___x_196_ = l_Lean_Fmt_Error_partialFormatter;
v___x_197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v___y_191_);
return v___x_197_;
}
else
{
lean_object* v_motive_x3f_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_motive_x3f_198_ = l_Lean_Syntax_getArg(v___x_193_, v___x_156_);
lean_dec(v___x_193_);
v___x_199_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__8));
lean_inc(v_motive_x3f_198_);
v___x_200_ = l_Lean_Syntax_isOfKind(v_motive_x3f_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; 
lean_dec(v_motive_x3f_198_);
lean_dec(v_generalizingParam_x3f_189_);
lean_dec(v_matchTk_157_);
lean_dec(v_x_74_);
v___x_201_ = l_Lean_Fmt_Error_partialFormatter;
v___x_202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v___y_191_);
return v___x_202_;
}
else
{
lean_object* v___x_203_; 
v___x_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_203_, 0, v_motive_x3f_198_);
v___y_159_ = v_generalizingParam_x3f_189_;
v_motive_x3f_160_ = v___x_203_;
v___y_161_ = v___y_190_;
v___y_162_ = v___y_191_;
goto v___jp_158_;
}
}
}
else
{
lean_object* v___x_204_; 
lean_dec(v___x_193_);
v___x_204_ = lean_box(0);
v___y_159_ = v_generalizingParam_x3f_189_;
v_motive_x3f_160_ = v___x_204_;
v___y_161_ = v___y_190_;
v___y_162_ = v___y_191_;
goto v___jp_158_;
}
}
}
v___jp_79_:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_Fmt_fmt_x3f(v___y_89_, v___y_86_, v___y_84_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v_a_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_91_);
v_a_92_ = lean_ctor_get(v___x_90_, 1);
lean_inc(v_a_92_);
lean_dec_ref_known(v___x_90_, 2);
v___x_93_ = 0;
v___x_94_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_94_, 0, v___x_78_);
lean_ctor_set_uint8(v___x_94_, 1, v___x_93_);
lean_ctor_set_uint8(v___x_94_, 2, v___x_93_);
lean_ctor_set_uint8(v___x_94_, 3, v___x_93_);
v___x_95_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_88_, v___y_86_, v_a_92_);
if (lean_ptr_tag(v___x_95_) == 0)
{
lean_object* v_a_96_; lean_object* v_a_97_; lean_object* v___x_98_; 
v_a_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_96_);
v_a_97_ = lean_ctor_get(v___x_95_, 1);
lean_inc(v_a_97_);
lean_dec_ref_known(v___x_95_, 2);
v___x_98_ = l_Lean_Fmt_fmt(v___y_83_, v___y_86_, v_a_97_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v_a_100_; lean_object* v___x_101_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
lean_inc(v_a_99_);
v_a_100_ = lean_ctor_get(v___x_98_, 1);
lean_inc(v_a_100_);
lean_dec_ref_known(v___x_98_, 2);
v___x_101_ = l_Lean_Fmt_fmt(v___y_85_, v___y_86_, v_a_100_);
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v_a_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_119_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
v_a_103_ = lean_ctor_get(v___x_101_, 1);
v_isSharedCheck_119_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_119_ == 0)
{
v___x_105_ = v___x_101_;
v_isShared_106_ = v_isSharedCheck_119_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_a_103_);
lean_inc(v_a_102_);
lean_dec(v___x_101_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_119_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_117_; 
v___x_107_ = lean_mk_empty_array_with_capacity(v___y_81_);
v___x_108_ = lean_array_push(v___x_107_, v___y_87_);
v___x_109_ = lean_array_push(v___x_108_, v___y_80_);
v___x_110_ = lean_array_push(v___x_109_, v_a_91_);
v___x_111_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_110_, v___x_94_);
v___x_112_ = 1;
lean_inc_ref(v___y_82_);
v___x_113_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___y_82_, v___x_111_, v_a_96_, v___x_112_);
lean_dec(v_a_96_);
v___x_114_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__2));
v___x_115_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_113_, v_a_99_, v_a_102_, v___x_114_);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 0, v___x_115_);
v___x_117_ = v___x_105_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_a_103_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
else
{
lean_dec(v_a_99_);
lean_dec(v_a_96_);
lean_dec_ref_known(v___x_94_, 0);
lean_dec(v_a_91_);
lean_dec_ref(v___y_87_);
lean_dec_ref(v___y_80_);
return v___x_101_;
}
}
else
{
lean_dec(v_a_96_);
lean_dec_ref_known(v___x_94_, 0);
lean_dec(v_a_91_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_80_);
return v___x_98_;
}
}
else
{
lean_object* v_a_120_; lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_128_; 
lean_dec_ref_known(v___x_94_, 0);
lean_dec(v_a_91_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_85_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_80_);
v_a_120_ = lean_ctor_get(v___x_95_, 0);
v_a_121_ = lean_ctor_get(v___x_95_, 1);
v_isSharedCheck_128_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_128_ == 0)
{
v___x_123_ = v___x_95_;
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_inc(v_a_120_);
lean_dec(v___x_95_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_126_; 
if (v_isShared_124_ == 0)
{
v___x_126_ = v___x_123_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_a_120_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_a_121_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
}
}
else
{
lean_dec_ref(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_85_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_80_);
return v___x_90_;
}
}
v___jp_129_:
{
lean_object* v___x_140_; 
v___x_140_ = l_Lean_Fmt_fmt_x3f(v___y_139_, v___y_136_, v___y_130_);
if (lean_ptr_tag(v___x_140_) == 0)
{
if (!lean_is_scalar(v___y_134_))
{
lean_object* v_a_144_; lean_object* v_a_145_; lean_object* v_val_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_153_; 
v_a_144_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_a_144_);
v_a_145_ = lean_ctor_get(v___x_140_, 1);
lean_inc(v_a_145_);
lean_dec_ref_known(v___x_140_, 2);
v_val_146_ = lean_ctor_get(v___y_134_, 0);
v_isSharedCheck_153_ = !lean_is_exclusive(v___y_134_);
if (v_isSharedCheck_153_ == 0)
{
v___x_148_ = v___y_134_;
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_val_146_);
lean_dec(v___y_134_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_val_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
v___y_80_ = v_a_144_;
v___y_81_ = v___y_131_;
v___y_82_ = v___y_133_;
v___y_83_ = v___y_132_;
v___y_84_ = v_a_145_;
v___y_85_ = v___y_135_;
v___y_86_ = v___y_136_;
v___y_87_ = v___y_137_;
v___y_88_ = v___y_138_;
v___y_89_ = v___x_151_;
goto v___jp_79_;
}
}
}
else
{
lean_object* v_a_141_; lean_object* v_a_142_; lean_object* v___x_143_; 
v_a_141_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_a_141_);
v_a_142_ = lean_ctor_get(v___x_140_, 1);
lean_inc(v_a_142_);
lean_dec_ref_known(v___x_140_, 2);
v___x_143_ = lean_box(0);
v___y_80_ = v_a_141_;
v___y_81_ = v___y_131_;
v___y_82_ = v___y_133_;
v___y_83_ = v___y_132_;
v___y_84_ = v_a_142_;
v___y_85_ = v___y_135_;
v___y_86_ = v___y_136_;
v___y_87_ = v___y_137_;
v___y_88_ = v___y_138_;
v___y_89_ = v___x_143_;
goto v___jp_79_;
}
}
else
{
lean_dec_ref(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_135_);
lean_dec(v___y_134_);
lean_dec(v___y_132_);
return v___x_140_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticMatch___boxed(lean_object* v_x_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_Lean_Fmt_fmtTacticMatch(v_x_217_, v_a_218_, v_a_219_);
lean_dec_ref(v_a_218_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1(){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_227_ = l_Lean_Fmt_fmtAttribute;
v___x_228_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__1));
v___x_229_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___closed__1));
v___x_230_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticMatch___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_227_, v___x_228_, v___x_229_, v___x_230_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___boxed(lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1();
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIntroMatch(lean_object* v_x_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = ((lean_object*)(l_Lean_Fmt_fmtIntroMatch___closed__1));
lean_inc(v_x_241_);
v___x_245_ = l_Lean_Syntax_isOfKind(v_x_241_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; 
lean_dec(v_x_241_);
v___x_246_ = l_Lean_Fmt_Error_partialFormatter;
v___x_247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v_a_243_);
return v___x_247_;
}
else
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = l_Lean_Syntax_getArg(v_x_241_, v___x_248_);
v___x_250_ = ((lean_object*)(l_Lean_Fmt_fmtTacticMatch___closed__5));
lean_inc(v___x_249_);
v___x_251_ = l_Lean_Syntax_isOfKind(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; 
lean_dec(v___x_249_);
lean_dec(v_x_241_);
v___x_252_ = l_Lean_Fmt_Error_partialFormatter;
v___x_253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v_a_243_);
return v___x_253_;
}
else
{
lean_object* v___x_254_; lean_object* v_introTk_255_; lean_object* v___x_256_; 
v___x_254_ = lean_unsigned_to_nat(0u);
v_introTk_255_ = l_Lean_Syntax_getArg(v_x_241_, v___x_254_);
lean_dec(v_x_241_);
v___x_256_ = l_Lean_Fmt_fmt(v_introTk_255_, v_a_242_, v_a_243_);
if (lean_ptr_tag(v___x_256_) == 0)
{
lean_object* v_a_257_; lean_object* v_a_258_; lean_object* v___x_259_; 
v_a_257_ = lean_ctor_get(v___x_256_, 0);
lean_inc(v_a_257_);
v_a_258_ = lean_ctor_get(v___x_256_, 1);
lean_inc(v_a_258_);
lean_dec_ref_known(v___x_256_, 2);
v___x_259_ = l_Lean_Fmt_fmt(v___x_249_, v_a_242_, v_a_258_);
if (lean_ptr_tag(v___x_259_) == 0)
{
lean_object* v_a_260_; lean_object* v_a_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_273_; 
v_a_260_ = lean_ctor_get(v___x_259_, 0);
v_a_261_ = lean_ctor_get(v___x_259_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v___x_259_);
if (v_isSharedCheck_273_ == 0)
{
v___x_263_ = v___x_259_;
v_isShared_264_ = v_isSharedCheck_273_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_a_261_);
lean_inc(v_a_260_);
lean_dec(v___x_259_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_273_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_271_; 
v___x_265_ = lean_unsigned_to_nat(2u);
v___x_266_ = lean_mk_empty_array_with_capacity(v___x_265_);
v___x_267_ = lean_array_push(v___x_266_, v_a_257_);
v___x_268_ = lean_array_push(v___x_267_, v_a_260_);
v___x_269_ = l_Lean_Fmt_Layouts_lines(v___x_268_);
lean_dec_ref(v___x_268_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_269_);
v___x_271_ = v___x_263_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_269_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_a_261_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
return v___x_271_;
}
}
}
else
{
lean_dec(v_a_257_);
return v___x_259_;
}
}
else
{
lean_dec(v___x_249_);
return v___x_256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIntroMatch___boxed(lean_object* v_x_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Lean_Fmt_fmtIntroMatch(v_x_274_, v_a_275_, v_a_276_);
lean_dec_ref(v_a_275_);
return v_res_277_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1(){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_284_ = l_Lean_Fmt_fmtAttribute;
v___x_285_ = ((lean_object*)(l_Lean_Fmt_fmtIntroMatch___closed__1));
v___x_286_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___closed__1));
v___x_287_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIntroMatch___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_284_, v___x_285_, v___x_286_, v___x_287_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___boxed(lean_object* v_a_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1();
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
return v_res_291_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtUnknownTactic___regBuiltin_Lean_Fmt_fmtUnknownTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtTacticMatch___regBuiltin_Lean_Fmt_fmtTacticMatch__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Tactic_0__Lean_Fmt_fmtIntroMatch___regBuiltin_Lean_Fmt_fmtIntroMatch__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Tactic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Tactic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Tactic(builtin);
}
#ifdef __cplusplus
}
#endif
