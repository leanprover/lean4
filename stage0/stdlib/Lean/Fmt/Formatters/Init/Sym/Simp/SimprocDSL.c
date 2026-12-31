// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Sym.Simp.SimprocDSL
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Sym.Simp.SimprocDSL import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocAndThen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(60) << 1) | 1)),((lean_object*)(((size_t)(61) << 1) | 1)),((lean_object*)(((size_t)(60) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtSymSimprocAndThen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocAndThen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocAndThen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocAndThen___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtSymSimprocAndThen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocAndThen___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtSymSimprocAndThen___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymSimprocAndThen___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtSymSimprocAndThen___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymSimprocAndThen___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtSymSimprocAndThen___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymSimprocAndThen___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocAndThen;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andThen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(231, 0, 84, 101, 13, 130, 212, 7)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSymSimprocAndThen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__7 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(169, 119, 168, 215, 224, 241, 118, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocOrElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(20) << 1) | 1)),((lean_object*)(((size_t)(21) << 1) | 1)),((lean_object*)(((size_t)(20) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtSymSimprocOrElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocOrElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocOrElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocOrElse___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtSymSimprocOrElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocOrElse___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtSymSimprocOrElse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymSimprocOrElse___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocOrElse;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 15, 104, 108, 253, 175, 57, 154)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtSymSimprocOrElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(213, 249, 127, 174, 140, 218, 38, 1)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "rewriteSet"};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 237, 151, 14, 163, 181, 113, 140)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteSet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteSet___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSymSimpRewriteSet"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 152, 66, 20, 208, 173, 182, 7)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "rewriteInline"};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 37, 144, 204, 240, 250, 222, 75)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSymSimpRewriteInline___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpRewriteInline___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtSymSimpRewriteInline"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 175, 195, 50, 17, 243, 184, 8)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpArith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "arith"};
static const lean_object* l_Lean_Fmt_fmtSymSimpArith___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpArith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 150, 20, 176, 103, 123, 10, 91)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpArith___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpArith___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpArith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpArith___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSymSimpArith"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 30, 23, 2, 232, 126, 48, 153)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimprocParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "simprocParen"};
static const lean_object* l_Lean_Fmt_fmtSymSimprocParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimprocParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 24, 83, 62, 216, 237, 199, 219)}};
static const lean_object* l_Lean_Fmt_fmtSymSimprocParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimprocParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtSymSimprocParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 107, 105, 80, 14, 92, 241, 203)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDischargerParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dischParen"};
static const lean_object* l_Lean_Fmt_fmtSymDischargerParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(46, 183, 106, 149, 74, 106, 130, 246)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDischargerParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 60, 196, 44, 146, 171, 74, 5)}};
static const lean_object* l_Lean_Fmt_fmtSymDischargerParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDischargerParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDischargerParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDischargerParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtSymDischargerParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 121, 161, 55, 48, 219, 66, 43)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldPre___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "symSimpFieldPre"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldPre___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__1_value),LEAN_SCALAR_PTR_LITERAL(55, 39, 173, 182, 117, 84, 135, 127)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldPre___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPre(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPre___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtSymSimpFieldPre"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 13, 11, 150, 81, 88, 210, 36)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldPost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "symSimpFieldPost"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldPost___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 158, 112, 0, 222, 65, 195, 224)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldPost___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPost___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPost(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPost___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtSymSimpFieldPost"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 223, 208, 198, 222, 145, 53, 150)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "symSimpFieldDischarger"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 167, 59, 102, 151, 253, 11, 252)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "fmtSymSimpFieldDischarger"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 209, 176, 155, 28, 243, 247, 253)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "symSimpFieldMaxSteps"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 59, 159, 191, 234, 244, 46, 27)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtSymSimpFieldMaxSteps"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 133, 215, 249, 246, 192, 21, 249)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "symSimpFieldMaxDischargeDepth"};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 101, 101, 105, 195, 9, 110, 88)}};
static const lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "fmtSymSimpFieldMaxDischargeDepth"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 17, 204, 30, 51, 97, 182, 68)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRegisterSymSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "registerSymSimp"};
static const lean_object* l_Lean_Fmt_fmtRegisterSymSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 45, 50, 162, 52, 223, 148, 3)}};
static const lean_object* l_Lean_Fmt_fmtRegisterSymSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymSimp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtRegisterSymSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 41, 251, 49, 92, 199, 57, 52)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___boxed(lean_object*);
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__2(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = lean_box(0);
v___x_7_ = lean_unsigned_to_nat(16u);
v___x_8_ = lean_mk_array(v___x_7_, v___x_6_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_obj_once(&l_Lean_Fmt_fmtSymSimprocAndThen___closed__2, &l_Lean_Fmt_fmtSymSimprocAndThen___closed__2_once, _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__2);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_9_);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__4(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_15_; 
v___x_12_ = lean_obj_once(&l_Lean_Fmt_fmtSymSimprocAndThen___closed__3, &l_Lean_Fmt_fmtSymSimprocAndThen___closed__3_once, _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__3);
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimprocAndThen___closed__1));
v___x_14_ = 0;
v___x_15_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_15_, 0, v___x_13_);
lean_ctor_set(v___x_15_, 1, v___x_12_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2, v___x_14_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2 + 1, v___x_14_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocAndThen(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Fmt_fmtSymSimprocAndThen___closed__4, &l_Lean_Fmt_fmtSymSimprocAndThen___closed__4_once, _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__4);
return v___x_16_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1(){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_35_ = l_Lean_Fmt_infixFmtAttribute;
v___x_36_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__5));
v___x_37_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___closed__8));
v___x_38_ = l_Lean_Fmt_fmtSymSimprocAndThen;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_35_, v___x_36_, v___x_37_, v___x_38_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___boxed(lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1();
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
return v_res_42_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocOrElse___closed__2(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v___x_50_; lean_object* v___x_51_; 
v___x_48_ = lean_obj_once(&l_Lean_Fmt_fmtSymSimprocAndThen___closed__3, &l_Lean_Fmt_fmtSymSimprocAndThen___closed__3_once, _init_l_Lean_Fmt_fmtSymSimprocAndThen___closed__3);
v___x_49_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimprocOrElse___closed__1));
v___x_50_ = 0;
v___x_51_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_51_, 0, v___x_49_);
lean_ctor_set(v___x_51_, 1, v___x_48_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*2, v___x_50_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*2 + 1, v___x_50_);
return v___x_51_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymSimprocOrElse(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_obj_once(&l_Lean_Fmt_fmtSymSimprocOrElse___closed__2, &l_Lean_Fmt_fmtSymSimprocOrElse___closed__2_once, _init_l_Lean_Fmt_fmtSymSimprocOrElse___closed__2);
return v___x_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1(){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = l_Lean_Fmt_infixFmtAttribute;
v___x_67_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__1));
v___x_68_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___closed__3));
v___x_69_ = l_Lean_Fmt_fmtSymSimprocOrElse;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_66_, v___x_67_, v___x_68_, v___x_69_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___boxed(lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1();
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet(lean_object* v_x_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_87_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1));
lean_inc(v_x_84_);
v___x_88_ = l_Lean_Syntax_isOfKind(v_x_84_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___x_90_; 
lean_dec(v_x_84_);
v___x_89_ = l_Lean_Fmt_Error_partialFormatter;
v___x_90_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v_a_86_);
return v___x_90_;
}
else
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___y_96_; lean_object* v___y_97_; lean_object* v___y_98_; lean_object* v___y_99_; lean_object* v___y_100_; lean_object* v___y_101_; 
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = l_Lean_Syntax_getArg(v_x_84_, v___x_91_);
v___x_93_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteSet___closed__3));
lean_inc(v___x_92_);
v___x_94_ = l_Lean_Syntax_isOfKind(v___x_92_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v___x_92_);
lean_dec(v_x_84_);
v___x_126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_86_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; lean_object* v_rewriteTk_129_; lean_object* v_withTk_x3f_131_; lean_object* v_discharger_x3f_132_; lean_object* v___y_133_; lean_object* v___y_134_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v_rewriteTk_129_ = l_Lean_Syntax_getArg(v_x_84_, v___x_128_);
v___x_155_ = lean_unsigned_to_nat(2u);
v___x_156_ = l_Lean_Syntax_getArg(v_x_84_, v___x_155_);
lean_dec(v_x_84_);
v___x_157_ = l_Lean_Syntax_isNone(v___x_156_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; 
lean_inc(v___x_156_);
v___x_158_ = l_Lean_Syntax_matchesNull(v___x_156_, v___x_155_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
lean_dec(v___x_156_);
lean_dec(v_rewriteTk_129_);
lean_dec(v___x_92_);
v___x_159_ = l_Lean_Fmt_Error_partialFormatter;
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v_a_86_);
return v___x_160_;
}
else
{
lean_object* v_withTk_x3f_161_; lean_object* v_discharger_x3f_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v_withTk_x3f_161_ = l_Lean_Syntax_getArg(v___x_156_, v___x_128_);
v_discharger_x3f_162_ = l_Lean_Syntax_getArg(v___x_156_, v___x_91_);
lean_dec(v___x_156_);
v___x_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_163_, 0, v_withTk_x3f_161_);
v___x_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_164_, 0, v_discharger_x3f_162_);
v_withTk_x3f_131_ = v___x_163_;
v_discharger_x3f_132_ = v___x_164_;
v___y_133_ = v_a_85_;
v___y_134_ = v_a_86_;
goto v___jp_130_;
}
}
else
{
lean_object* v___x_165_; 
lean_dec(v___x_156_);
v___x_165_ = lean_box(0);
v_withTk_x3f_131_ = v___x_165_;
v_discharger_x3f_132_ = v___x_165_;
v___y_133_ = v_a_85_;
v___y_134_ = v_a_86_;
goto v___jp_130_;
}
v___jp_130_:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_Fmt_fmt(v_rewriteTk_129_, v___y_133_, v___y_134_);
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v_a_137_; lean_object* v___x_138_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
v_a_137_ = lean_ctor_get(v___x_135_, 1);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_135_, 2);
v___x_138_ = l_Lean_Fmt_fmt(v___x_92_, v___y_133_, v_a_137_);
if (lean_ptr_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v_a_140_; lean_object* v___x_141_; 
v_a_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_a_139_);
v_a_140_ = lean_ctor_get(v___x_138_, 1);
lean_inc(v_a_140_);
lean_dec_ref_known(v___x_138_, 2);
v___x_141_ = l_Lean_Fmt_fmt_x3f(v_withTk_x3f_131_, v___y_133_, v_a_140_);
if (lean_ptr_tag(v___x_141_) == 0)
{
if (!lean_is_scalar(v_discharger_x3f_132_))
{
lean_object* v_a_145_; lean_object* v_a_146_; lean_object* v_val_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_154_; 
v_a_145_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_a_145_);
v_a_146_ = lean_ctor_get(v___x_141_, 1);
lean_inc(v_a_146_);
lean_dec_ref_known(v___x_141_, 2);
v_val_147_ = lean_ctor_get(v_discharger_x3f_132_, 0);
v_isSharedCheck_154_ = !lean_is_exclusive(v_discharger_x3f_132_);
if (v_isSharedCheck_154_ == 0)
{
v___x_149_ = v_discharger_x3f_132_;
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_val_147_);
lean_dec(v_discharger_x3f_132_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_152_; 
if (v_isShared_150_ == 0)
{
v___x_152_ = v___x_149_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_val_147_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
v___y_96_ = v_a_146_;
v___y_97_ = v_a_145_;
v___y_98_ = v_a_139_;
v___y_99_ = v_a_136_;
v___y_100_ = v___y_133_;
v___y_101_ = v___x_152_;
goto v___jp_95_;
}
}
}
else
{
lean_object* v_a_142_; lean_object* v_a_143_; lean_object* v___x_144_; 
v_a_142_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_a_142_);
v_a_143_ = lean_ctor_get(v___x_141_, 1);
lean_inc(v_a_143_);
lean_dec_ref_known(v___x_141_, 2);
v___x_144_ = lean_box(0);
v___y_96_ = v_a_143_;
v___y_97_ = v_a_142_;
v___y_98_ = v_a_139_;
v___y_99_ = v_a_136_;
v___y_100_ = v___y_133_;
v___y_101_ = v___x_144_;
goto v___jp_95_;
}
}
else
{
lean_dec(v_a_139_);
lean_dec(v_a_136_);
lean_dec(v_discharger_x3f_132_);
return v___x_141_;
}
}
else
{
lean_dec(v_a_136_);
lean_dec(v_discharger_x3f_132_);
lean_dec(v_withTk_x3f_131_);
return v___x_138_;
}
}
else
{
lean_dec(v_discharger_x3f_132_);
lean_dec(v_withTk_x3f_131_);
lean_dec(v___x_92_);
return v___x_135_;
}
}
}
v___jp_95_:
{
lean_object* v___x_102_; 
v___x_102_ = l_Lean_Fmt_fmt_x3f(v___y_101_, v___y_100_, v___y_96_);
if (lean_ptr_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v_a_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_125_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
v_a_104_ = lean_ctor_get(v___x_102_, 1);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_102_);
if (v_isSharedCheck_125_ == 0)
{
v___x_106_ = v___x_102_;
v_isShared_107_ = v_isSharedCheck_125_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_a_104_);
lean_inc(v_a_103_);
lean_dec(v___x_102_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_125_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_123_; 
v___x_108_ = lean_unsigned_to_nat(2u);
v___x_109_ = lean_mk_empty_array_with_capacity(v___x_108_);
lean_inc_ref(v___x_109_);
v___x_110_ = lean_array_push(v___x_109_, v___y_99_);
v___x_111_ = lean_array_push(v___x_110_, v___y_98_);
v___x_112_ = 0;
v___x_113_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_113_, 0, v___x_94_);
lean_ctor_set_uint8(v___x_113_, 1, v___x_112_);
lean_ctor_set_uint8(v___x_113_, 2, v___x_112_);
lean_ctor_set_uint8(v___x_113_, 3, v___x_112_);
v___x_114_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_111_, v___x_113_);
v___x_115_ = 0;
v___x_116_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_97_, v_a_103_, v___x_115_);
v___x_117_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_117_, 0, v___x_114_);
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*1, v___x_94_);
v___x_118_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_118_, 0, v___x_116_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*1, v___x_94_);
v___x_119_ = lean_array_push(v___x_109_, v___x_117_);
v___x_120_ = lean_array_push(v___x_119_, v___x_118_);
v___x_121_ = l_Lean_Fmt_Layouts_blocks(v___x_120_, v___x_94_);
lean_dec_ref(v___x_120_);
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 0, v___x_121_);
v___x_123_ = v___x_106_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_a_104_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
else
{
lean_dec_ref(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec_ref(v___y_97_);
return v___x_102_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteSet___boxed(lean_object* v_x_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_Fmt_fmtSymSimpRewriteSet(v_x_166_, v_a_167_, v_a_168_);
lean_dec_ref(v_a_167_);
return v_res_169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1(){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_176_ = l_Lean_Fmt_fmtAttribute;
v___x_177_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteSet___closed__1));
v___x_178_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___closed__1));
v___x_179_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpRewriteSet___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_176_, v___x_177_, v___x_178_, v___x_179_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___boxed(lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1();
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline(lean_object* v_x_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1));
lean_inc(v_x_192_);
v___x_196_ = l_Lean_Syntax_isOfKind(v_x_192_, v___x_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; 
lean_dec(v_x_192_);
v___x_197_ = l_Lean_Fmt_Error_partialFormatter;
v___x_198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_a_194_);
return v___x_198_;
}
else
{
lean_object* v___x_199_; lean_object* v_rewriteTk_200_; lean_object* v___x_201_; lean_object* v_lbTk_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___y_207_; lean_object* v___y_208_; lean_object* v___y_209_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v_rbTk_239_; lean_object* v_withTk_x3f_241_; lean_object* v_discharger_x3f_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_199_ = lean_unsigned_to_nat(0u);
v_rewriteTk_200_ = l_Lean_Syntax_getArg(v_x_192_, v___x_199_);
v___x_201_ = lean_unsigned_to_nat(1u);
v_lbTk_202_ = l_Lean_Syntax_getArg(v_x_192_, v___x_201_);
v___x_203_ = lean_unsigned_to_nat(2u);
v___x_204_ = l_Lean_Syntax_getArg(v_x_192_, v___x_203_);
v___x_205_ = lean_unsigned_to_nat(3u);
v_rbTk_239_ = l_Lean_Syntax_getArg(v_x_192_, v___x_205_);
v___x_280_ = lean_unsigned_to_nat(4u);
v___x_281_ = l_Lean_Syntax_getArg(v_x_192_, v___x_280_);
lean_dec(v_x_192_);
v___x_282_ = l_Lean_Syntax_isNone(v___x_281_);
if (v___x_282_ == 0)
{
uint8_t v___x_283_; 
lean_inc(v___x_281_);
v___x_283_ = l_Lean_Syntax_matchesNull(v___x_281_, v___x_203_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec(v___x_281_);
lean_dec(v_rbTk_239_);
lean_dec(v___x_204_);
lean_dec(v_lbTk_202_);
lean_dec(v_rewriteTk_200_);
v___x_284_ = l_Lean_Fmt_Error_partialFormatter;
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v_a_194_);
return v___x_285_;
}
else
{
lean_object* v_withTk_x3f_286_; lean_object* v_discharger_x3f_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v_withTk_x3f_286_ = l_Lean_Syntax_getArg(v___x_281_, v___x_199_);
v_discharger_x3f_287_ = l_Lean_Syntax_getArg(v___x_281_, v___x_201_);
lean_dec(v___x_281_);
v___x_288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_288_, 0, v_withTk_x3f_286_);
v___x_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_289_, 0, v_discharger_x3f_287_);
v_withTk_x3f_241_ = v___x_288_;
v_discharger_x3f_242_ = v___x_289_;
v___y_243_ = v_a_193_;
v___y_244_ = v_a_194_;
goto v___jp_240_;
}
}
else
{
lean_object* v___x_290_; 
lean_dec(v___x_281_);
v___x_290_ = lean_box(0);
v_withTk_x3f_241_ = v___x_290_;
v_discharger_x3f_242_ = v___x_290_;
v___y_243_ = v_a_193_;
v___y_244_ = v_a_194_;
goto v___jp_240_;
}
v___jp_206_:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Fmt_fmt_x3f(v___y_215_, v___y_212_, v___y_211_);
if (lean_ptr_tag(v___x_216_) == 0)
{
lean_object* v_a_217_; lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_238_; 
v_a_217_ = lean_ctor_get(v___x_216_, 0);
v_a_218_ = lean_ctor_get(v___x_216_, 1);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_216_);
if (v_isSharedCheck_238_ == 0)
{
v___x_220_ = v___x_216_;
v_isShared_221_ = v_isSharedCheck_238_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_inc(v_a_217_);
lean_dec(v___x_216_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_238_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
uint8_t v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_222_ = 0;
v___x_223_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_223_, 0, v___x_222_);
lean_ctor_set_uint8(v___x_223_, 1, v___x_196_);
lean_inc_ref(v___y_210_);
v___x_224_ = l_Lean_Fmt_Layouts_collection(v___y_210_, v___y_209_, v___y_207_, v___y_213_, v___x_223_);
lean_dec_ref(v___y_207_);
v___x_225_ = 0;
v___x_226_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_208_, v_a_217_, v___x_225_);
v___x_227_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_227_, 0, v___y_214_);
lean_ctor_set_uint8(v___x_227_, sizeof(void*)*1, v___x_196_);
v___x_228_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_228_, 0, v___x_224_);
lean_ctor_set_uint8(v___x_228_, sizeof(void*)*1, v___x_196_);
v___x_229_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_229_, 0, v___x_226_);
lean_ctor_set_uint8(v___x_229_, sizeof(void*)*1, v___x_196_);
v___x_230_ = lean_mk_empty_array_with_capacity(v___x_205_);
v___x_231_ = lean_array_push(v___x_230_, v___x_227_);
v___x_232_ = lean_array_push(v___x_231_, v___x_228_);
v___x_233_ = lean_array_push(v___x_232_, v___x_229_);
v___x_234_ = l_Lean_Fmt_Layouts_blocks(v___x_233_, v___x_196_);
lean_dec_ref(v___x_233_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v___x_234_);
v___x_236_ = v___x_220_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_a_218_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
}
else
{
lean_dec_ref(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec_ref(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec_ref(v___y_207_);
return v___x_216_;
}
}
v___jp_240_:
{
lean_object* v___x_245_; 
v___x_245_ = l_Lean_Fmt_fmt(v_rewriteTk_200_, v___y_243_, v___y_244_);
if (lean_ptr_tag(v___x_245_) == 0)
{
lean_object* v_a_246_; lean_object* v_a_247_; lean_object* v___x_248_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
v_a_247_ = lean_ctor_get(v___x_245_, 1);
lean_inc(v_a_247_);
lean_dec_ref_known(v___x_245_, 2);
v___x_248_ = l_Lean_Fmt_fmt(v_lbTk_202_, v___y_243_, v_a_247_);
if (lean_ptr_tag(v___x_248_) == 0)
{
lean_object* v_a_249_; lean_object* v_a_250_; lean_object* v_thms_251_; lean_object* v___x_252_; 
v_a_249_ = lean_ctor_get(v___x_248_, 0);
lean_inc(v_a_249_);
v_a_250_ = lean_ctor_get(v___x_248_, 1);
lean_inc(v_a_250_);
lean_dec_ref_known(v___x_248_, 2);
v_thms_251_ = l_Lean_Syntax_getArgs(v___x_204_);
lean_dec(v___x_204_);
v___x_252_ = l_Lean_Fmt_fmtTSepArray___redArg(v_thms_251_, v___y_243_, v_a_250_);
if (lean_ptr_tag(v___x_252_) == 0)
{
lean_object* v_a_253_; lean_object* v_a_254_; lean_object* v___x_255_; 
v_a_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_a_253_);
v_a_254_ = lean_ctor_get(v___x_252_, 1);
lean_inc(v_a_254_);
lean_dec_ref_known(v___x_252_, 2);
v___x_255_ = l_Lean_Fmt_fmt(v_rbTk_239_, v___y_243_, v_a_254_);
if (lean_ptr_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; lean_object* v_a_257_; lean_object* v___x_258_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_256_);
v_a_257_ = lean_ctor_get(v___x_255_, 1);
lean_inc(v_a_257_);
lean_dec_ref_known(v___x_255_, 2);
v___x_258_ = l_Lean_Fmt_fmt_x3f(v_withTk_x3f_241_, v___y_243_, v_a_257_);
if (lean_ptr_tag(v___x_258_) == 0)
{
lean_object* v_a_259_; lean_object* v_a_260_; lean_object* v___x_261_; 
v_a_259_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_a_259_);
v_a_260_ = lean_ctor_get(v___x_258_, 1);
lean_inc(v_a_260_);
lean_dec_ref_known(v___x_258_, 2);
v___x_261_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteInline___closed__2));
if (!lean_is_scalar(v_discharger_x3f_242_))
{
lean_object* v_val_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_270_; 
v_val_263_ = lean_ctor_get(v_discharger_x3f_242_, 0);
v_isSharedCheck_270_ = !lean_is_exclusive(v_discharger_x3f_242_);
if (v_isSharedCheck_270_ == 0)
{
v___x_265_ = v_discharger_x3f_242_;
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_val_263_);
lean_dec(v_discharger_x3f_242_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_268_; 
if (v_isShared_266_ == 0)
{
v___x_268_ = v___x_265_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_val_263_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
v___y_207_ = v_a_253_;
v___y_208_ = v_a_259_;
v___y_209_ = v_a_249_;
v___y_210_ = v___x_261_;
v___y_211_ = v_a_260_;
v___y_212_ = v___y_243_;
v___y_213_ = v_a_256_;
v___y_214_ = v_a_246_;
v___y_215_ = v___x_268_;
goto v___jp_206_;
}
}
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_box(0);
v___y_207_ = v_a_253_;
v___y_208_ = v_a_259_;
v___y_209_ = v_a_249_;
v___y_210_ = v___x_261_;
v___y_211_ = v_a_260_;
v___y_212_ = v___y_243_;
v___y_213_ = v_a_256_;
v___y_214_ = v_a_246_;
v___y_215_ = v___x_262_;
goto v___jp_206_;
}
}
else
{
lean_dec(v_a_256_);
lean_dec(v_a_253_);
lean_dec(v_a_249_);
lean_dec(v_a_246_);
lean_dec(v_discharger_x3f_242_);
return v___x_258_;
}
}
else
{
lean_dec(v_a_253_);
lean_dec(v_a_249_);
lean_dec(v_a_246_);
lean_dec(v_discharger_x3f_242_);
lean_dec(v_withTk_x3f_241_);
return v___x_255_;
}
}
else
{
lean_object* v_a_271_; lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
lean_dec(v_a_249_);
lean_dec(v_a_246_);
lean_dec(v_discharger_x3f_242_);
lean_dec(v_withTk_x3f_241_);
lean_dec(v_rbTk_239_);
v_a_271_ = lean_ctor_get(v___x_252_, 0);
v_a_272_ = lean_ctor_get(v___x_252_, 1);
v_isSharedCheck_279_ = !lean_is_exclusive(v___x_252_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v___x_252_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_inc(v_a_271_);
lean_dec(v___x_252_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_271_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_a_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
else
{
lean_dec(v_a_246_);
lean_dec(v_discharger_x3f_242_);
lean_dec(v_withTk_x3f_241_);
lean_dec(v_rbTk_239_);
lean_dec(v___x_204_);
return v___x_248_;
}
}
else
{
lean_dec(v_discharger_x3f_242_);
lean_dec(v_withTk_x3f_241_);
lean_dec(v_rbTk_239_);
lean_dec(v___x_204_);
lean_dec(v_lbTk_202_);
return v___x_245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpRewriteInline___boxed(lean_object* v_x_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Fmt_fmtSymSimpRewriteInline(v_x_291_, v_a_292_, v_a_293_);
lean_dec_ref(v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1(){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_301_ = l_Lean_Fmt_fmtAttribute;
v___x_302_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteInline___closed__1));
v___x_303_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___closed__1));
v___x_304_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpRewriteInline___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_301_, v___x_302_, v___x_303_, v___x_304_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___boxed(lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1();
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpArith(lean_object* v_x_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v___x_319_; uint8_t v___x_320_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; 
v___x_319_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpArith___closed__1));
lean_inc(v_x_316_);
v___x_320_ = l_Lean_Syntax_isOfKind(v_x_316_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_346_; lean_object* v___x_347_; 
lean_dec(v_x_316_);
v___x_346_ = l_Lean_Fmt_Error_partialFormatter;
v___x_347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
lean_ctor_set(v___x_347_, 1, v_a_318_);
return v___x_347_;
}
else
{
lean_object* v___x_348_; lean_object* v_arithTk_349_; lean_object* v_withTk_x3f_351_; lean_object* v_discharger_x3f_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_348_ = lean_unsigned_to_nat(0u);
v_arithTk_349_ = l_Lean_Syntax_getArg(v_x_316_, v___x_348_);
v___x_372_ = lean_unsigned_to_nat(1u);
v___x_373_ = l_Lean_Syntax_getArg(v_x_316_, v___x_372_);
lean_dec(v_x_316_);
v___x_374_ = l_Lean_Syntax_isNone(v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_373_);
v___x_376_ = l_Lean_Syntax_matchesNull(v___x_373_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_378_; 
lean_dec(v___x_373_);
lean_dec(v_arithTk_349_);
v___x_377_ = l_Lean_Fmt_Error_partialFormatter;
v___x_378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
lean_ctor_set(v___x_378_, 1, v_a_318_);
return v___x_378_;
}
else
{
lean_object* v_withTk_x3f_379_; lean_object* v_discharger_x3f_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v_withTk_x3f_379_ = l_Lean_Syntax_getArg(v___x_373_, v___x_348_);
v_discharger_x3f_380_ = l_Lean_Syntax_getArg(v___x_373_, v___x_372_);
lean_dec(v___x_373_);
v___x_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_381_, 0, v_withTk_x3f_379_);
v___x_382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_382_, 0, v_discharger_x3f_380_);
v_withTk_x3f_351_ = v___x_381_;
v_discharger_x3f_352_ = v___x_382_;
v___y_353_ = v_a_317_;
v___y_354_ = v_a_318_;
goto v___jp_350_;
}
}
else
{
lean_object* v___x_383_; 
lean_dec(v___x_373_);
v___x_383_ = lean_box(0);
v_withTk_x3f_351_ = v___x_383_;
v_discharger_x3f_352_ = v___x_383_;
v___y_353_ = v_a_317_;
v___y_354_ = v_a_318_;
goto v___jp_350_;
}
v___jp_350_:
{
lean_object* v___x_355_; 
v___x_355_ = l_Lean_Fmt_fmt(v_arithTk_349_, v___y_353_, v___y_354_);
if (lean_ptr_tag(v___x_355_) == 0)
{
lean_object* v_a_356_; lean_object* v_a_357_; lean_object* v___x_358_; 
v_a_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc(v_a_356_);
v_a_357_ = lean_ctor_get(v___x_355_, 1);
lean_inc(v_a_357_);
lean_dec_ref_known(v___x_355_, 2);
v___x_358_ = l_Lean_Fmt_fmt_x3f(v_withTk_x3f_351_, v___y_353_, v_a_357_);
if (lean_ptr_tag(v___x_358_) == 0)
{
if (!lean_is_scalar(v_discharger_x3f_352_))
{
lean_object* v_a_362_; lean_object* v_a_363_; lean_object* v_val_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_371_; 
v_a_362_ = lean_ctor_get(v___x_358_, 0);
lean_inc(v_a_362_);
v_a_363_ = lean_ctor_get(v___x_358_, 1);
lean_inc(v_a_363_);
lean_dec_ref_known(v___x_358_, 2);
v_val_364_ = lean_ctor_get(v_discharger_x3f_352_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v_discharger_x3f_352_);
if (v_isSharedCheck_371_ == 0)
{
v___x_366_ = v_discharger_x3f_352_;
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_val_364_);
lean_dec(v_discharger_x3f_352_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_val_364_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
v___y_322_ = v_a_356_;
v___y_323_ = v_a_363_;
v___y_324_ = v_a_362_;
v___y_325_ = v___y_353_;
v___y_326_ = v___x_369_;
goto v___jp_321_;
}
}
}
else
{
lean_object* v_a_359_; lean_object* v_a_360_; lean_object* v___x_361_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc(v_a_359_);
v_a_360_ = lean_ctor_get(v___x_358_, 1);
lean_inc(v_a_360_);
lean_dec_ref_known(v___x_358_, 2);
v___x_361_ = lean_box(0);
v___y_322_ = v_a_356_;
v___y_323_ = v_a_360_;
v___y_324_ = v_a_359_;
v___y_325_ = v___y_353_;
v___y_326_ = v___x_361_;
goto v___jp_321_;
}
}
else
{
lean_dec(v_a_356_);
lean_dec(v_discharger_x3f_352_);
return v___x_358_;
}
}
else
{
lean_dec(v_discharger_x3f_352_);
lean_dec(v_withTk_x3f_351_);
return v___x_355_;
}
}
}
v___jp_321_:
{
lean_object* v___x_327_; 
v___x_327_ = l_Lean_Fmt_fmt_x3f(v___y_326_, v___y_325_, v___y_323_);
if (lean_ptr_tag(v___x_327_) == 0)
{
lean_object* v_a_328_; lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_345_; 
v_a_328_ = lean_ctor_get(v___x_327_, 0);
v_a_329_ = lean_ctor_get(v___x_327_, 1);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_327_);
if (v_isSharedCheck_345_ == 0)
{
v___x_331_ = v___x_327_;
v_isShared_332_ = v_isSharedCheck_345_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_inc(v_a_328_);
lean_dec(v___x_327_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_345_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
uint8_t v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_333_ = 0;
v___x_334_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_324_, v_a_328_, v___x_333_);
v___x_335_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_335_, 0, v___y_322_);
lean_ctor_set_uint8(v___x_335_, sizeof(void*)*1, v___x_320_);
v___x_336_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_336_, 0, v___x_334_);
lean_ctor_set_uint8(v___x_336_, sizeof(void*)*1, v___x_320_);
v___x_337_ = lean_unsigned_to_nat(2u);
v___x_338_ = lean_mk_empty_array_with_capacity(v___x_337_);
v___x_339_ = lean_array_push(v___x_338_, v___x_335_);
v___x_340_ = lean_array_push(v___x_339_, v___x_336_);
v___x_341_ = l_Lean_Fmt_Layouts_blocks(v___x_340_, v___x_320_);
lean_dec_ref(v___x_340_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_341_);
v___x_343_ = v___x_331_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_a_329_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
else
{
lean_dec_ref(v___y_324_);
lean_dec_ref(v___y_322_);
return v___x_327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpArith___boxed(lean_object* v_x_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_Fmt_fmtSymSimpArith(v_x_384_, v_a_385_, v_a_386_);
lean_dec_ref(v_a_385_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1(){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = l_Lean_Fmt_fmtAttribute;
v___x_395_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpArith___closed__1));
v___x_396_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___closed__1));
v___x_397_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpArith___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_394_, v___x_395_, v___x_396_, v___x_397_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___boxed(lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1();
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocParen(lean_object* v_x_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimprocParen___closed__1));
lean_inc(v_x_409_);
v___x_413_ = l_Lean_Syntax_isOfKind(v_x_409_, v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; lean_object* v___x_415_; 
lean_dec(v_x_409_);
v___x_414_ = l_Lean_Fmt_Error_partialFormatter;
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v_a_411_);
return v___x_415_;
}
else
{
lean_object* v___x_416_; lean_object* v_lbTk_417_; lean_object* v___x_418_; 
v___x_416_ = lean_unsigned_to_nat(0u);
v_lbTk_417_ = l_Lean_Syntax_getArg(v_x_409_, v___x_416_);
v___x_418_ = l_Lean_Fmt_fmt(v_lbTk_417_, v_a_410_, v_a_411_);
if (lean_ptr_tag(v___x_418_) == 0)
{
lean_object* v_a_419_; lean_object* v_a_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_a_419_ = lean_ctor_get(v___x_418_, 0);
lean_inc(v_a_419_);
v_a_420_ = lean_ctor_get(v___x_418_, 1);
lean_inc(v_a_420_);
lean_dec_ref_known(v___x_418_, 2);
v___x_421_ = lean_unsigned_to_nat(1u);
v___x_422_ = l_Lean_Syntax_getArg(v_x_409_, v___x_421_);
v___x_423_ = l_Lean_Fmt_fmt(v___x_422_, v_a_410_, v_a_420_);
if (lean_ptr_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v_a_425_; lean_object* v___x_426_; lean_object* v_rbTk_427_; lean_object* v___x_428_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_a_424_);
v_a_425_ = lean_ctor_get(v___x_423_, 1);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_423_, 2);
v___x_426_ = lean_unsigned_to_nat(2u);
v_rbTk_427_ = l_Lean_Syntax_getArg(v_x_409_, v___x_426_);
lean_dec(v_x_409_);
v___x_428_ = l_Lean_Fmt_fmt(v_rbTk_427_, v_a_410_, v_a_425_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v_a_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_438_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
v_a_430_ = lean_ctor_get(v___x_428_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_438_ == 0)
{
v___x_432_ = v___x_428_;
v_isShared_433_ = v_isSharedCheck_438_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_a_430_);
lean_inc(v_a_429_);
lean_dec(v___x_428_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_438_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_434_; lean_object* v___x_436_; 
v___x_434_ = l_Lean_Fmt_Layouts_parens(v_a_419_, v_a_424_, v_a_429_);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 0, v___x_434_);
v___x_436_ = v___x_432_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_a_430_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
else
{
lean_dec(v_a_424_);
lean_dec(v_a_419_);
return v___x_428_;
}
}
else
{
lean_dec(v_a_419_);
lean_dec(v_x_409_);
return v___x_423_;
}
}
else
{
lean_dec(v_x_409_);
return v___x_418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimprocParen___boxed(lean_object* v_x_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Lean_Fmt_fmtSymSimprocParen(v_x_439_, v_a_440_, v_a_441_);
lean_dec_ref(v_a_440_);
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1(){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = l_Lean_Fmt_fmtAttribute;
v___x_450_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimprocParen___closed__1));
v___x_451_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___closed__1));
v___x_452_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimprocParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_449_, v___x_450_, v___x_451_, v___x_452_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___boxed(lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1();
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDischargerParen(lean_object* v_x_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = ((lean_object*)(l_Lean_Fmt_fmtSymDischargerParen___closed__1));
lean_inc(v_x_464_);
v___x_468_ = l_Lean_Syntax_isOfKind(v_x_464_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v___x_470_; 
lean_dec(v_x_464_);
v___x_469_ = l_Lean_Fmt_Error_partialFormatter;
v___x_470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v_a_466_);
return v___x_470_;
}
else
{
lean_object* v___x_471_; lean_object* v_lbTk_472_; lean_object* v___x_473_; 
v___x_471_ = lean_unsigned_to_nat(0u);
v_lbTk_472_ = l_Lean_Syntax_getArg(v_x_464_, v___x_471_);
v___x_473_ = l_Lean_Fmt_fmt(v_lbTk_472_, v_a_465_, v_a_466_);
if (lean_ptr_tag(v___x_473_) == 0)
{
lean_object* v_a_474_; lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v_a_474_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_a_474_);
v_a_475_ = lean_ctor_get(v___x_473_, 1);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_473_, 2);
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = l_Lean_Syntax_getArg(v_x_464_, v___x_476_);
v___x_478_ = l_Lean_Fmt_fmt(v___x_477_, v_a_465_, v_a_475_);
if (lean_ptr_tag(v___x_478_) == 0)
{
lean_object* v_a_479_; lean_object* v_a_480_; lean_object* v___x_481_; lean_object* v_rbTk_482_; lean_object* v___x_483_; 
v_a_479_ = lean_ctor_get(v___x_478_, 0);
lean_inc(v_a_479_);
v_a_480_ = lean_ctor_get(v___x_478_, 1);
lean_inc(v_a_480_);
lean_dec_ref_known(v___x_478_, 2);
v___x_481_ = lean_unsigned_to_nat(2u);
v_rbTk_482_ = l_Lean_Syntax_getArg(v_x_464_, v___x_481_);
lean_dec(v_x_464_);
v___x_483_ = l_Lean_Fmt_fmt(v_rbTk_482_, v_a_465_, v_a_480_);
if (lean_ptr_tag(v___x_483_) == 0)
{
lean_object* v_a_484_; lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_493_; 
v_a_484_ = lean_ctor_get(v___x_483_, 0);
v_a_485_ = lean_ctor_get(v___x_483_, 1);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_483_);
if (v_isSharedCheck_493_ == 0)
{
v___x_487_ = v___x_483_;
v_isShared_488_ = v_isSharedCheck_493_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_inc(v_a_484_);
lean_dec(v___x_483_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_493_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; lean_object* v___x_491_; 
v___x_489_ = l_Lean_Fmt_Layouts_parens(v_a_474_, v_a_479_, v_a_484_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_489_);
v___x_491_ = v___x_487_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_489_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_a_485_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
else
{
lean_dec(v_a_479_);
lean_dec(v_a_474_);
return v___x_483_;
}
}
else
{
lean_dec(v_a_474_);
lean_dec(v_x_464_);
return v___x_478_;
}
}
else
{
lean_dec(v_x_464_);
return v___x_473_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDischargerParen___boxed(lean_object* v_x_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_Lean_Fmt_fmtSymDischargerParen(v_x_494_, v_a_495_, v_a_496_);
lean_dec_ref(v_a_495_);
return v_res_497_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1(){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_504_ = l_Lean_Fmt_fmtAttribute;
v___x_505_ = ((lean_object*)(l_Lean_Fmt_fmtSymDischargerParen___closed__1));
v___x_506_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___closed__1));
v___x_507_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDischargerParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_504_, v___x_505_, v___x_506_, v___x_507_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___boxed(lean_object* v_a_510_){
_start:
{
lean_object* v_res_511_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1();
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPre(lean_object* v_x_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_522_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldPre___closed__2));
lean_inc(v_x_519_);
v___x_523_ = l_Lean_Syntax_isOfKind(v_x_519_, v___x_522_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v_x_519_);
v___x_524_ = l_Lean_Fmt_Error_partialFormatter;
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
lean_ctor_set(v___x_525_, 1, v_a_521_);
return v___x_525_;
}
else
{
lean_object* v___x_526_; lean_object* v_preTk_527_; lean_object* v___x_528_; 
v___x_526_ = lean_unsigned_to_nat(0u);
v_preTk_527_ = l_Lean_Syntax_getArg(v_x_519_, v___x_526_);
v___x_528_ = l_Lean_Fmt_fmt(v_preTk_527_, v_a_520_, v_a_521_);
if (lean_ptr_tag(v___x_528_) == 0)
{
lean_object* v_a_529_; lean_object* v_a_530_; lean_object* v___x_531_; lean_object* v_colonEqTk_532_; lean_object* v___x_533_; 
v_a_529_ = lean_ctor_get(v___x_528_, 0);
lean_inc(v_a_529_);
v_a_530_ = lean_ctor_get(v___x_528_, 1);
lean_inc(v_a_530_);
lean_dec_ref_known(v___x_528_, 2);
v___x_531_ = lean_unsigned_to_nat(1u);
v_colonEqTk_532_ = l_Lean_Syntax_getArg(v_x_519_, v___x_531_);
v___x_533_ = l_Lean_Fmt_fmt(v_colonEqTk_532_, v_a_520_, v_a_530_);
if (lean_ptr_tag(v___x_533_) == 0)
{
lean_object* v_a_534_; lean_object* v_a_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_a_534_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_a_534_);
v_a_535_ = lean_ctor_get(v___x_533_, 1);
lean_inc(v_a_535_);
lean_dec_ref_known(v___x_533_, 2);
v___x_536_ = lean_unsigned_to_nat(2u);
v___x_537_ = l_Lean_Syntax_getArg(v_x_519_, v___x_536_);
lean_dec(v_x_519_);
v___x_538_ = l_Lean_Fmt_fmt(v___x_537_, v_a_520_, v_a_535_);
if (lean_ptr_tag(v___x_538_) == 0)
{
lean_object* v_a_539_; lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_549_; 
v_a_539_ = lean_ctor_get(v___x_538_, 0);
v_a_540_ = lean_ctor_get(v___x_538_, 1);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_549_ == 0)
{
v___x_542_ = v___x_538_;
v_isShared_543_ = v_isSharedCheck_549_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_inc(v_a_539_);
lean_dec(v___x_538_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_549_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
uint8_t v___x_544_; lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_544_ = 0;
v___x_545_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_529_, v_a_534_, v_a_539_, v___x_544_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v___x_545_);
v___x_547_ = v___x_542_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_a_540_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
else
{
lean_dec(v_a_534_);
lean_dec(v_a_529_);
return v___x_538_;
}
}
else
{
lean_dec(v_a_529_);
lean_dec(v_x_519_);
return v___x_533_;
}
}
else
{
lean_dec(v_x_519_);
return v___x_528_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPre___boxed(lean_object* v_x_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Fmt_fmtSymSimpFieldPre(v_x_550_, v_a_551_, v_a_552_);
lean_dec_ref(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1(){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_560_ = l_Lean_Fmt_fmtAttribute;
v___x_561_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldPre___closed__2));
v___x_562_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___closed__1));
v___x_563_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpFieldPre___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_560_, v___x_561_, v___x_562_, v___x_563_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___boxed(lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1();
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPost(lean_object* v_x_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldPost___closed__1));
lean_inc(v_x_574_);
v___x_578_ = l_Lean_Syntax_isOfKind(v_x_574_, v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec(v_x_574_);
v___x_579_ = l_Lean_Fmt_Error_partialFormatter;
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v_a_576_);
return v___x_580_;
}
else
{
lean_object* v___x_581_; lean_object* v_postTk_582_; lean_object* v___x_583_; 
v___x_581_ = lean_unsigned_to_nat(0u);
v_postTk_582_ = l_Lean_Syntax_getArg(v_x_574_, v___x_581_);
v___x_583_ = l_Lean_Fmt_fmt(v_postTk_582_, v_a_575_, v_a_576_);
if (lean_ptr_tag(v___x_583_) == 0)
{
lean_object* v_a_584_; lean_object* v_a_585_; lean_object* v___x_586_; lean_object* v_colonEqTk_587_; lean_object* v___x_588_; 
v_a_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc(v_a_584_);
v_a_585_ = lean_ctor_get(v___x_583_, 1);
lean_inc(v_a_585_);
lean_dec_ref_known(v___x_583_, 2);
v___x_586_ = lean_unsigned_to_nat(1u);
v_colonEqTk_587_ = l_Lean_Syntax_getArg(v_x_574_, v___x_586_);
v___x_588_ = l_Lean_Fmt_fmt(v_colonEqTk_587_, v_a_575_, v_a_585_);
if (lean_ptr_tag(v___x_588_) == 0)
{
lean_object* v_a_589_; lean_object* v_a_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v_a_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_a_589_);
v_a_590_ = lean_ctor_get(v___x_588_, 1);
lean_inc(v_a_590_);
lean_dec_ref_known(v___x_588_, 2);
v___x_591_ = lean_unsigned_to_nat(2u);
v___x_592_ = l_Lean_Syntax_getArg(v_x_574_, v___x_591_);
lean_dec(v_x_574_);
v___x_593_ = l_Lean_Fmt_fmt(v___x_592_, v_a_575_, v_a_590_);
if (lean_ptr_tag(v___x_593_) == 0)
{
lean_object* v_a_594_; lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_604_; 
v_a_594_ = lean_ctor_get(v___x_593_, 0);
v_a_595_ = lean_ctor_get(v___x_593_, 1);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_604_ == 0)
{
v___x_597_ = v___x_593_;
v_isShared_598_ = v_isSharedCheck_604_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_inc(v_a_594_);
lean_dec(v___x_593_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_604_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
uint8_t v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_599_ = 0;
v___x_600_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_584_, v_a_589_, v_a_594_, v___x_599_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 0, v___x_600_);
v___x_602_ = v___x_597_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_a_595_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
else
{
lean_dec(v_a_589_);
lean_dec(v_a_584_);
return v___x_593_;
}
}
else
{
lean_dec(v_a_584_);
lean_dec(v_x_574_);
return v___x_588_;
}
}
else
{
lean_dec(v_x_574_);
return v___x_583_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldPost___boxed(lean_object* v_x_605_, lean_object* v_a_606_, lean_object* v_a_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Lean_Fmt_fmtSymSimpFieldPost(v_x_605_, v_a_606_, v_a_607_);
lean_dec_ref(v_a_606_);
return v_res_608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1(){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_615_ = l_Lean_Fmt_fmtAttribute;
v___x_616_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldPost___closed__1));
v___x_617_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___closed__1));
v___x_618_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpFieldPost___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_615_, v___x_616_, v___x_617_, v___x_618_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___boxed(lean_object* v_a_621_){
_start:
{
lean_object* v_res_622_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1();
v_res_622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_622_, 0, _res.v0);
}
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger(lean_object* v_x_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_632_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1));
lean_inc(v_x_629_);
v___x_633_ = l_Lean_Syntax_isOfKind(v_x_629_, v___x_632_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___x_635_; 
lean_dec(v_x_629_);
v___x_634_ = l_Lean_Fmt_Error_partialFormatter;
v___x_635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
lean_ctor_set(v___x_635_, 1, v_a_631_);
return v___x_635_;
}
else
{
lean_object* v___x_636_; lean_object* v_dischargerTk_637_; lean_object* v___x_638_; 
v___x_636_ = lean_unsigned_to_nat(0u);
v_dischargerTk_637_ = l_Lean_Syntax_getArg(v_x_629_, v___x_636_);
v___x_638_ = l_Lean_Fmt_fmt(v_dischargerTk_637_, v_a_630_, v_a_631_);
if (lean_ptr_tag(v___x_638_) == 0)
{
lean_object* v_a_639_; lean_object* v_a_640_; lean_object* v___x_641_; lean_object* v_colonEqTk_642_; lean_object* v___x_643_; 
v_a_639_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_a_639_);
v_a_640_ = lean_ctor_get(v___x_638_, 1);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_638_, 2);
v___x_641_ = lean_unsigned_to_nat(1u);
v_colonEqTk_642_ = l_Lean_Syntax_getArg(v_x_629_, v___x_641_);
v___x_643_ = l_Lean_Fmt_fmt(v_colonEqTk_642_, v_a_630_, v_a_640_);
if (lean_ptr_tag(v___x_643_) == 0)
{
lean_object* v_a_644_; lean_object* v_a_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_a_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_a_644_);
v_a_645_ = lean_ctor_get(v___x_643_, 1);
lean_inc(v_a_645_);
lean_dec_ref_known(v___x_643_, 2);
v___x_646_ = lean_unsigned_to_nat(2u);
v___x_647_ = l_Lean_Syntax_getArg(v_x_629_, v___x_646_);
lean_dec(v_x_629_);
v___x_648_ = l_Lean_Fmt_fmt(v___x_647_, v_a_630_, v_a_645_);
if (lean_ptr_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_659_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
v_a_650_ = lean_ctor_get(v___x_648_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_659_ == 0)
{
v___x_652_ = v___x_648_;
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_inc(v_a_649_);
lean_dec(v___x_648_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
uint8_t v___x_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_654_ = 0;
v___x_655_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_639_, v_a_644_, v_a_649_, v___x_654_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 0, v___x_655_);
v___x_657_ = v___x_652_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v_a_650_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
else
{
lean_dec(v_a_644_);
lean_dec(v_a_639_);
return v___x_648_;
}
}
else
{
lean_dec(v_a_639_);
lean_dec(v_x_629_);
return v___x_643_;
}
}
else
{
lean_dec(v_x_629_);
return v___x_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldDischarger___boxed(lean_object* v_x_660_, lean_object* v_a_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_Fmt_fmtSymSimpFieldDischarger(v_x_660_, v_a_661_, v_a_662_);
lean_dec_ref(v_a_661_);
return v_res_663_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1(){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_670_ = l_Lean_Fmt_fmtAttribute;
v___x_671_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldDischarger___closed__1));
v___x_672_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___closed__1));
v___x_673_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpFieldDischarger___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_670_, v___x_671_, v___x_672_, v___x_673_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___boxed(lean_object* v_a_676_){
_start:
{
lean_object* v_res_677_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1();
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps(lean_object* v_x_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_690_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1));
lean_inc(v_x_687_);
v___x_691_ = l_Lean_Syntax_isOfKind(v_x_687_, v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec(v_x_687_);
v___x_692_ = l_Lean_Fmt_Error_partialFormatter;
v___x_693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_a_689_);
return v___x_693_;
}
else
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; uint8_t v___x_697_; 
v___x_694_ = lean_unsigned_to_nat(2u);
v___x_695_ = l_Lean_Syntax_getArg(v_x_687_, v___x_694_);
v___x_696_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__3));
lean_inc(v___x_695_);
v___x_697_ = l_Lean_Syntax_isOfKind(v___x_695_, v___x_696_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; 
lean_dec(v___x_695_);
lean_dec(v_x_687_);
v___x_698_ = l_Lean_Fmt_Error_partialFormatter;
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
lean_ctor_set(v___x_699_, 1, v_a_689_);
return v___x_699_;
}
else
{
lean_object* v___x_700_; lean_object* v_maxStepsTk_701_; lean_object* v___x_702_; 
v___x_700_ = lean_unsigned_to_nat(0u);
v_maxStepsTk_701_ = l_Lean_Syntax_getArg(v_x_687_, v___x_700_);
v___x_702_ = l_Lean_Fmt_fmt(v_maxStepsTk_701_, v_a_688_, v_a_689_);
if (lean_ptr_tag(v___x_702_) == 0)
{
lean_object* v_a_703_; lean_object* v_a_704_; lean_object* v___x_705_; lean_object* v_colonEqTk_706_; lean_object* v___x_707_; 
v_a_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc(v_a_703_);
v_a_704_ = lean_ctor_get(v___x_702_, 1);
lean_inc(v_a_704_);
lean_dec_ref_known(v___x_702_, 2);
v___x_705_ = lean_unsigned_to_nat(1u);
v_colonEqTk_706_ = l_Lean_Syntax_getArg(v_x_687_, v___x_705_);
lean_dec(v_x_687_);
v___x_707_ = l_Lean_Fmt_fmt(v_colonEqTk_706_, v_a_688_, v_a_704_);
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v_a_709_; lean_object* v___x_710_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
v_a_709_ = lean_ctor_get(v___x_707_, 1);
lean_inc(v_a_709_);
lean_dec_ref_known(v___x_707_, 2);
v___x_710_ = l_Lean_Fmt_fmt(v___x_695_, v_a_688_, v_a_709_);
if (lean_ptr_tag(v___x_710_) == 0)
{
lean_object* v_a_711_; lean_object* v_a_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_721_; 
v_a_711_ = lean_ctor_get(v___x_710_, 0);
v_a_712_ = lean_ctor_get(v___x_710_, 1);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_721_ == 0)
{
v___x_714_ = v___x_710_;
v_isShared_715_ = v_isSharedCheck_721_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_a_712_);
lean_inc(v_a_711_);
lean_dec(v___x_710_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_721_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
uint8_t v___x_716_; lean_object* v___x_717_; lean_object* v___x_719_; 
v___x_716_ = 0;
v___x_717_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_703_, v_a_708_, v_a_711_, v___x_716_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 0, v___x_717_);
v___x_719_ = v___x_714_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_a_712_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
return v___x_719_;
}
}
}
else
{
lean_dec(v_a_708_);
lean_dec(v_a_703_);
return v___x_710_;
}
}
else
{
lean_dec(v_a_703_);
lean_dec(v___x_695_);
return v___x_707_;
}
}
else
{
lean_dec(v___x_695_);
lean_dec(v_x_687_);
return v___x_702_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxSteps___boxed(lean_object* v_x_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Lean_Fmt_fmtSymSimpFieldMaxSteps(v_x_722_, v_a_723_, v_a_724_);
lean_dec_ref(v_a_723_);
return v_res_725_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1(){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_732_ = l_Lean_Fmt_fmtAttribute;
v___x_733_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__1));
v___x_734_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___closed__1));
v___x_735_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpFieldMaxSteps___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_732_, v___x_733_, v___x_734_, v___x_735_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___boxed(lean_object* v_a_738_){
_start:
{
lean_object* v_res_739_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1();
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth(lean_object* v_x_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1));
lean_inc(v_x_746_);
v___x_750_ = l_Lean_Syntax_isOfKind(v_x_746_, v___x_749_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; 
lean_dec(v_x_746_);
v___x_751_ = l_Lean_Fmt_Error_partialFormatter;
v___x_752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_751_);
lean_ctor_set(v___x_752_, 1, v_a_748_);
return v___x_752_;
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_753_ = lean_unsigned_to_nat(2u);
v___x_754_ = l_Lean_Syntax_getArg(v_x_746_, v___x_753_);
v___x_755_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxSteps___closed__3));
lean_inc(v___x_754_);
v___x_756_ = l_Lean_Syntax_isOfKind(v___x_754_, v___x_755_);
if (v___x_756_ == 0)
{
lean_object* v___x_757_; lean_object* v___x_758_; 
lean_dec(v___x_754_);
lean_dec(v_x_746_);
v___x_757_ = l_Lean_Fmt_Error_partialFormatter;
v___x_758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
lean_ctor_set(v___x_758_, 1, v_a_748_);
return v___x_758_;
}
else
{
lean_object* v___x_759_; lean_object* v_maxDischargeDepthTk_760_; lean_object* v___x_761_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v_maxDischargeDepthTk_760_ = l_Lean_Syntax_getArg(v_x_746_, v___x_759_);
v___x_761_ = l_Lean_Fmt_fmt(v_maxDischargeDepthTk_760_, v_a_747_, v_a_748_);
if (lean_ptr_tag(v___x_761_) == 0)
{
lean_object* v_a_762_; lean_object* v_a_763_; lean_object* v___x_764_; lean_object* v_colonEqTk_765_; lean_object* v___x_766_; 
v_a_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc(v_a_762_);
v_a_763_ = lean_ctor_get(v___x_761_, 1);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_761_, 2);
v___x_764_ = lean_unsigned_to_nat(1u);
v_colonEqTk_765_ = l_Lean_Syntax_getArg(v_x_746_, v___x_764_);
lean_dec(v_x_746_);
v___x_766_ = l_Lean_Fmt_fmt(v_colonEqTk_765_, v_a_747_, v_a_763_);
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_object* v_a_767_; lean_object* v_a_768_; lean_object* v___x_769_; 
v_a_767_ = lean_ctor_get(v___x_766_, 0);
lean_inc(v_a_767_);
v_a_768_ = lean_ctor_get(v___x_766_, 1);
lean_inc(v_a_768_);
lean_dec_ref_known(v___x_766_, 2);
v___x_769_ = l_Lean_Fmt_fmt(v___x_754_, v_a_747_, v_a_768_);
if (lean_ptr_tag(v___x_769_) == 0)
{
lean_object* v_a_770_; lean_object* v_a_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_780_; 
v_a_770_ = lean_ctor_get(v___x_769_, 0);
v_a_771_ = lean_ctor_get(v___x_769_, 1);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_780_ == 0)
{
v___x_773_ = v___x_769_;
v_isShared_774_ = v_isSharedCheck_780_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_a_771_);
lean_inc(v_a_770_);
lean_dec(v___x_769_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_780_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
uint8_t v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_775_ = 0;
v___x_776_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_762_, v_a_767_, v_a_770_, v___x_775_);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 0, v___x_776_);
v___x_778_ = v___x_773_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_a_771_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
else
{
lean_dec(v_a_767_);
lean_dec(v_a_762_);
return v___x_769_;
}
}
else
{
lean_dec(v_a_762_);
lean_dec(v___x_754_);
return v___x_766_;
}
}
else
{
lean_dec(v___x_754_);
lean_dec(v_x_746_);
return v___x_761_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___boxed(lean_object* v_x_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth(v_x_781_, v_a_782_, v_a_783_);
lean_dec_ref(v_a_782_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1(){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_791_ = l_Lean_Fmt_fmtAttribute;
v___x_792_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___closed__1));
v___x_793_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___closed__1));
v___x_794_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_791_, v___x_792_, v___x_793_, v___x_794_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___boxed(lean_object* v_a_797_){
_start:
{
lean_object* v_res_798_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1();
v_res_798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_798_, 0, _res.v0);
}
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymSimp(lean_object* v_x_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterSymSimp___closed__1));
lean_inc(v_x_805_);
v___x_809_ = l_Lean_Syntax_isOfKind(v_x_805_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; 
lean_dec(v_x_805_);
v___x_810_ = l_Lean_Fmt_Error_partialFormatter;
v___x_811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
lean_ctor_set(v___x_811_, 1, v_a_807_);
return v___x_811_;
}
else
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; uint8_t v___x_815_; 
v___x_812_ = lean_unsigned_to_nat(1u);
v___x_813_ = l_Lean_Syntax_getArg(v_x_805_, v___x_812_);
v___x_814_ = ((lean_object*)(l_Lean_Fmt_fmtSymSimpRewriteSet___closed__3));
lean_inc(v___x_813_);
v___x_815_ = l_Lean_Syntax_isOfKind(v___x_813_, v___x_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_817_; 
lean_dec(v___x_813_);
lean_dec(v_x_805_);
v___x_816_ = l_Lean_Fmt_Error_partialFormatter;
v___x_817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
lean_ctor_set(v___x_817_, 1, v_a_807_);
return v___x_817_;
}
else
{
lean_object* v___x_818_; lean_object* v_registerSymSimpTk_819_; lean_object* v___x_820_; 
v___x_818_ = lean_unsigned_to_nat(0u);
v_registerSymSimpTk_819_ = l_Lean_Syntax_getArg(v_x_805_, v___x_818_);
v___x_820_ = l_Lean_Fmt_fmt(v_registerSymSimpTk_819_, v_a_806_, v_a_807_);
if (lean_ptr_tag(v___x_820_) == 0)
{
lean_object* v_a_821_; lean_object* v_a_822_; lean_object* v___x_823_; 
v_a_821_ = lean_ctor_get(v___x_820_, 0);
lean_inc(v_a_821_);
v_a_822_ = lean_ctor_get(v___x_820_, 1);
lean_inc(v_a_822_);
lean_dec_ref_known(v___x_820_, 2);
v___x_823_ = l_Lean_Fmt_fmt(v___x_813_, v_a_806_, v_a_822_);
if (lean_ptr_tag(v___x_823_) == 0)
{
lean_object* v_a_824_; lean_object* v_a_825_; lean_object* v___x_826_; lean_object* v_whereTk_827_; lean_object* v___x_828_; 
v_a_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_a_824_);
v_a_825_ = lean_ctor_get(v___x_823_, 1);
lean_inc(v_a_825_);
lean_dec_ref_known(v___x_823_, 2);
v___x_826_ = lean_unsigned_to_nat(2u);
v_whereTk_827_ = l_Lean_Syntax_getArg(v_x_805_, v___x_826_);
v___x_828_ = l_Lean_Fmt_fmt(v_whereTk_827_, v_a_806_, v_a_825_);
if (lean_ptr_tag(v___x_828_) == 0)
{
lean_object* v_a_829_; lean_object* v_a_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v_fields_833_; lean_object* v___x_834_; 
v_a_829_ = lean_ctor_get(v___x_828_, 0);
lean_inc(v_a_829_);
v_a_830_ = lean_ctor_get(v___x_828_, 1);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_828_, 2);
v___x_831_ = lean_unsigned_to_nat(3u);
v___x_832_ = l_Lean_Syntax_getArg(v_x_805_, v___x_831_);
lean_dec(v_x_805_);
v_fields_833_ = l_Lean_Syntax_getArgs(v___x_832_);
lean_dec(v___x_832_);
v___x_834_ = l_Lean_Fmt_fmtArray___redArg(v_fields_833_, v_a_806_, v_a_830_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; lean_object* v_a_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_852_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
v_a_836_ = lean_ctor_get(v___x_834_, 1);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_852_ == 0)
{
v___x_838_ = v___x_834_;
v_isShared_839_ = v_isSharedCheck_852_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_a_836_);
lean_inc(v_a_835_);
lean_dec(v___x_834_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_852_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_840_ = lean_mk_empty_array_with_capacity(v___x_826_);
v___x_841_ = lean_array_push(v___x_840_, v_a_821_);
v___x_842_ = lean_array_push(v___x_841_, v_a_824_);
v___x_843_ = 0;
v___x_844_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_844_, 0, v___x_815_);
lean_ctor_set_uint8(v___x_844_, 1, v___x_843_);
lean_ctor_set_uint8(v___x_844_, 2, v___x_843_);
lean_ctor_set_uint8(v___x_844_, 3, v___x_843_);
v___x_845_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_842_, v___x_844_);
v___x_846_ = l_Lean_Fmt_Layouts_lines(v_a_835_);
lean_dec(v_a_835_);
v___x_847_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_847_, 0, v___x_843_);
lean_ctor_set_uint8(v___x_847_, 1, v___x_815_);
v___x_848_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_845_, v_a_829_, v___x_846_, v___x_847_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 0, v___x_848_);
v___x_850_ = v___x_838_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_a_836_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
else
{
lean_object* v_a_853_; lean_object* v_a_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_861_; 
lean_dec(v_a_829_);
lean_dec(v_a_824_);
lean_dec(v_a_821_);
v_a_853_ = lean_ctor_get(v___x_834_, 0);
v_a_854_ = lean_ctor_get(v___x_834_, 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_861_ == 0)
{
v___x_856_ = v___x_834_;
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_a_854_);
lean_inc(v_a_853_);
lean_dec(v___x_834_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_859_; 
if (v_isShared_857_ == 0)
{
v___x_859_ = v___x_856_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_a_853_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v_a_854_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
else
{
lean_dec(v_a_824_);
lean_dec(v_a_821_);
lean_dec(v_x_805_);
return v___x_828_;
}
}
else
{
lean_dec(v_a_821_);
lean_dec(v_x_805_);
return v___x_823_;
}
}
else
{
lean_dec(v___x_813_);
lean_dec(v_x_805_);
return v___x_820_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymSimp___boxed(lean_object* v_x_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Fmt_fmtRegisterSymSimp(v_x_862_, v_a_863_, v_a_864_);
lean_dec_ref(v_a_863_);
return v_res_865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1(){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_872_ = l_Lean_Fmt_fmtAttribute;
v___x_873_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterSymSimp___closed__1));
v___x_874_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___closed__1));
v___x_875_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRegisterSymSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_872_, v___x_873_, v___x_874_, v___x_875_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___boxed(lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1();
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
return v_res_879_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(uint8_t builtin) {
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
l_Lean_Fmt_fmtSymSimprocAndThen = _init_l_Lean_Fmt_fmtSymSimprocAndThen();
lean_mark_persistent(l_Lean_Fmt_fmtSymSimprocAndThen);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymSimprocAndThen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSymSimprocOrElse = _init_l_Lean_Fmt_fmtSymSimprocOrElse();
lean_mark_persistent(l_Lean_Fmt_fmtSymSimprocOrElse);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymSimprocOrElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteSet___regBuiltin_Lean_Fmt_fmtSymSimpRewriteSet__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymSimpRewriteInline__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpArith___regBuiltin_Lean_Fmt_fmtSymSimpArith__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimprocParen___regBuiltin_Lean_Fmt_fmtSymSimprocParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymDischargerParen___regBuiltin_Lean_Fmt_fmtSymDischargerParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymSimpFieldPre__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymSimpFieldPost__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldDischarger___regBuiltin_Lean_Fmt_fmtSymSimpFieldDischarger__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxSteps__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth___regBuiltin_Lean_Fmt_fmtSymSimpFieldMaxDischargeDepth__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL_0__Lean_Fmt_fmtRegisterSymSimp___regBuiltin_Lean_Fmt_fmtRegisterSymSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Sym_Simp_SimprocDSL(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Sym_Simp_SimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Sym_Simp_SimprocDSL(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Simp_SimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Sym_Simp_SimprocDSL(builtin);
}
#ifdef __cplusplus
}
#endif
