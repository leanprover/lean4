// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Level
// Imports: public import Lean.Fmt.Formatters.Lean.Parser.Term.Basic public import Lean.Fmt.FmtM.Basic meta import Lean.Parser.Level import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAppLike(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
static const lean_string_object l_Lean_Fmt_fmtLevelParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtLevelParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtLevelParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtLevelParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtLevelParen___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Level"};
static const lean_object* l_Lean_Fmt_fmtLevelParen___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtLevelParen___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Fmt_fmtLevelParen___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelParen___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__3_value),LEAN_SCALAR_PTR_LITERAL(67, 200, 57, 231, 14, 244, 115, 229)}};
static const lean_object* l_Lean_Fmt_fmtLevelParen___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtLevelParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(122, 125, 237, 251, 231, 187, 184, 6)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLevelMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "max"};
static const lean_object* l_Lean_Fmt_fmtLevelMax___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelMax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 181, 1, 145, 170, 142, 100, 97)}};
static const lean_object* l_Lean_Fmt_fmtLevelMax___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLevelMax___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelMax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelMax___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtLevelMax"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 249, 118, 73, 204, 113, 22, 87)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLevelIMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "imax"};
static const lean_object* l_Lean_Fmt_fmtLevelIMax___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Fmt_fmtLevelIMax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 169, 176, 27, 219, 169, 119, 28)}};
static const lean_object* l_Lean_Fmt_fmtLevelIMax___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLevelIMax___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelIMax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelIMax___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtLevelIMax"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 206, 213, 38, 250, 235, 150, 161)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelHole(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelHole___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(144, 86, 172, 30, 114, 81, 66, 18)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtLevelHole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(193, 52, 214, 195, 122, 139, 78, 218)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_fmtAddLit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddLit___closed__0;
static lean_once_cell_t l_Lean_Fmt_fmtAddLit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddLit___closed__1;
static lean_once_cell_t l_Lean_Fmt_fmtAddLit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddLit___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAddLit;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "addLit"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 243, 225, 2, 30, 243, 80, 174)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtAddLit"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtLevelParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(68, 226, 92, 123, 181, 205, 184, 43)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelParen(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtLevelParen___closed__4));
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
lean_object* v_a_20_; lean_object* v_a_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_a_20_);
v_a_21_ = lean_ctor_get(v___x_19_, 1);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_19_, 2);
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = l_Lean_Syntax_getArg(v_x_10_, v___x_22_);
v___x_24_ = l_Lean_Fmt_fmt(v___x_23_, v_a_11_, v_a_21_);
if (lean_ptr_tag(v___x_24_) == 0)
{
lean_object* v_a_25_; lean_object* v_a_26_; lean_object* v___x_27_; lean_object* v_rbTk_28_; lean_object* v___x_29_; 
v_a_25_ = lean_ctor_get(v___x_24_, 0);
lean_inc(v_a_25_);
v_a_26_ = lean_ctor_get(v___x_24_, 1);
lean_inc(v_a_26_);
lean_dec_ref_known(v___x_24_, 2);
v___x_27_ = lean_unsigned_to_nat(2u);
v_rbTk_28_ = l_Lean_Syntax_getArg(v_x_10_, v___x_27_);
lean_dec(v_x_10_);
v___x_29_ = l_Lean_Fmt_fmt(v_rbTk_28_, v_a_11_, v_a_26_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_39_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
v_a_31_ = lean_ctor_get(v___x_29_, 1);
v_isSharedCheck_39_ = !lean_is_exclusive(v___x_29_);
if (v_isSharedCheck_39_ == 0)
{
v___x_33_ = v___x_29_;
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_inc(v_a_30_);
lean_dec(v___x_29_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_35_ = l_Lean_Fmt_Layouts_parens(v_a_20_, v_a_25_, v_a_30_);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 0, v___x_35_);
v___x_37_ = v___x_33_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_38_, 1, v_a_31_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
else
{
lean_dec(v_a_25_);
lean_dec(v_a_20_);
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
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelParen___boxed(lean_object* v_x_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_Fmt_fmtLevelParen(v_x_40_, v_a_41_, v_a_42_);
lean_dec_ref(v_a_41_);
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1(){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_51_ = l_Lean_Fmt_fmtAttribute;
v___x_52_ = ((lean_object*)(l_Lean_Fmt_fmtLevelParen___closed__4));
v___x_53_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___closed__2));
v___x_54_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLevelParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_51_, v___x_52_, v___x_53_, v___x_54_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___boxed(lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1();
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelMax(lean_object* v_x_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_68_ = ((lean_object*)(l_Lean_Fmt_fmtLevelMax___closed__1));
lean_inc(v_x_65_);
v___x_69_ = l_Lean_Syntax_isOfKind(v_x_65_, v___x_68_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___x_71_; 
lean_dec(v_x_65_);
v___x_70_ = l_Lean_Fmt_Error_partialFormatter;
v___x_71_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
lean_ctor_set(v___x_71_, 1, v_a_67_);
return v___x_71_;
}
else
{
lean_object* v___x_72_; lean_object* v_maxTk_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_levels_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v_maxTk_73_ = l_Lean_Syntax_getArg(v_x_65_, v___x_72_);
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = l_Lean_Syntax_getArg(v_x_65_, v___x_74_);
lean_dec(v_x_65_);
v_levels_76_ = l_Lean_Syntax_getArgs(v___x_75_);
lean_dec(v___x_75_);
v___x_77_ = lean_mk_empty_array_with_capacity(v___x_74_);
v___x_78_ = lean_array_push(v___x_77_, v_maxTk_73_);
v___x_79_ = l_Array_append___redArg(v___x_78_, v_levels_76_);
lean_dec_ref(v_levels_76_);
v___x_80_ = l_Lean_Fmt_fmtAppLike(v___x_79_, v_a_66_, v_a_67_);
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelMax___boxed(lean_object* v_x_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_Fmt_fmtLevelMax(v_x_81_, v_a_82_, v_a_83_);
lean_dec_ref(v_a_82_);
return v_res_84_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1(){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_91_ = l_Lean_Fmt_fmtAttribute;
v___x_92_ = ((lean_object*)(l_Lean_Fmt_fmtLevelMax___closed__1));
v___x_93_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___closed__1));
v___x_94_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLevelMax___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_91_, v___x_92_, v___x_93_, v___x_94_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___boxed(lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1();
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelIMax(lean_object* v_x_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_108_ = ((lean_object*)(l_Lean_Fmt_fmtLevelIMax___closed__1));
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
lean_object* v___x_112_; lean_object* v_imaxTk_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v_levels_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_112_ = lean_unsigned_to_nat(0u);
v_imaxTk_113_ = l_Lean_Syntax_getArg(v_x_105_, v___x_112_);
v___x_114_ = lean_unsigned_to_nat(1u);
v___x_115_ = l_Lean_Syntax_getArg(v_x_105_, v___x_114_);
lean_dec(v_x_105_);
v_levels_116_ = l_Lean_Syntax_getArgs(v___x_115_);
lean_dec(v___x_115_);
v___x_117_ = lean_mk_empty_array_with_capacity(v___x_114_);
v___x_118_ = lean_array_push(v___x_117_, v_imaxTk_113_);
v___x_119_ = l_Array_append___redArg(v___x_118_, v_levels_116_);
lean_dec_ref(v_levels_116_);
v___x_120_ = l_Lean_Fmt_fmtAppLike(v___x_119_, v_a_106_, v_a_107_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelIMax___boxed(lean_object* v_x_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_Lean_Fmt_fmtLevelIMax(v_x_121_, v_a_122_, v_a_123_);
lean_dec_ref(v_a_122_);
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1(){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_131_ = l_Lean_Fmt_fmtAttribute;
v___x_132_ = ((lean_object*)(l_Lean_Fmt_fmtLevelIMax___closed__1));
v___x_133_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___closed__1));
v___x_134_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLevelIMax___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_131_, v___x_132_, v___x_133_, v___x_134_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___boxed(lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1();
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelHole(lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Lean_Fmt_fmtAtomic(v_a_139_, v_a_140_, v_a_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLevelHole___boxed(lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_Lean_Fmt_fmtLevelHole(v_a_143_, v_a_144_, v_a_145_);
lean_dec_ref(v_a_144_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1(){
_start:
{
lean_object* v___f_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___f_160_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__0));
v___x_161_ = l_Lean_Fmt_fmtAttribute;
v___x_162_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__2));
v___x_163_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_161_, v___x_162_, v___x_163_, v___f_160_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___boxed(lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1();
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
return v_res_167_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddLit___closed__0(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_168_ = lean_box(0);
v___x_169_ = lean_unsigned_to_nat(16u);
v___x_170_ = lean_mk_array(v___x_169_, v___x_168_);
return v___x_170_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddLit___closed__1(void){
_start:
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_171_ = lean_obj_once(&l_Lean_Fmt_fmtAddLit___closed__0, &l_Lean_Fmt_fmtAddLit___closed__0_once, _init_l_Lean_Fmt_fmtAddLit___closed__0);
v___x_172_ = lean_unsigned_to_nat(0u);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
return v___x_173_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddLit___closed__2(void){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; lean_object* v___x_177_; 
v___x_174_ = lean_obj_once(&l_Lean_Fmt_fmtAddLit___closed__1, &l_Lean_Fmt_fmtAddLit___closed__1_once, _init_l_Lean_Fmt_fmtAddLit___closed__1);
v___x_175_ = lean_box(0);
v___x_176_ = 0;
v___x_177_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_177_, 0, v___x_175_);
lean_ctor_set(v___x_177_, 1, v___x_174_);
lean_ctor_set_uint8(v___x_177_, sizeof(void*)*2, v___x_176_);
lean_ctor_set_uint8(v___x_177_, sizeof(void*)*2 + 1, v___x_176_);
return v___x_177_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddLit(void){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = lean_obj_once(&l_Lean_Fmt_fmtAddLit___closed__2, &l_Lean_Fmt_fmtAddLit___closed__2_once, _init_l_Lean_Fmt_fmtAddLit___closed__2);
return v___x_178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1(){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_191_ = l_Lean_Fmt_infixFmtAttribute;
v___x_192_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__1));
v___x_193_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___closed__3));
v___x_194_ = l_Lean_Fmt_fmtAddLit;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_191_, v___x_192_, v___x_193_, v___x_194_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___boxed(lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1();
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
return v_res_198_;
}
}
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Level(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelParen___regBuiltin_Lean_Fmt_fmtLevelParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelMax___regBuiltin_Lean_Fmt_fmtLevelMax__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelIMax___regBuiltin_Lean_Fmt_fmtLevelIMax__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtLevelHole___regBuiltin_Lean_Fmt_fmtLevelHole__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtAddLit = _init_l_Lean_Fmt_fmtAddLit();
lean_mark_persistent(l_Lean_Fmt_fmtAddLit);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Level_0__Lean_Fmt_fmtAddLit___regBuiltin_Lean_Fmt_fmtAddLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Level(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Level(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Level(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Level(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Level(builtin);
}
#ifdef __cplusplus
}
#endif
