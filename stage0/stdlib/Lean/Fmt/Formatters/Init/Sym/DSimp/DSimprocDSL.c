// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Sym.DSimp.DSimprocDSL
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Sym.DSimp.DSimprocDSL import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocAndThen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(60) << 1) | 1)),((lean_object*)(((size_t)(61) << 1) | 1)),((lean_object*)(((size_t)(60) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocAndThen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocAndThen;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "DSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andThen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(255, 19, 66, 194, 48, 33, 24, 203)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(98, 127, 28, 43, 8, 10, 206, 209)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtSymDSimprocAndThen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__7 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(12, 127, 234, 178, 186, 203, 17, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocOrElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(20) << 1) | 1)),((lean_object*)(((size_t)(21) << 1) | 1)),((lean_object*)(((size_t)(20) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocOrElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocOrElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocOrElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocOrElse___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocOrElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocOrElse___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocOrElse;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(255, 19, 66, 194, 48, 33, 24, 203)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 38, 83, 219, 45, 100, 192, 172)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSymDSimprocOrElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 223, 37, 255, 101, 133, 161, 56)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "rewriteInline"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(255, 19, 66, 194, 48, 33, 24, 203)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__0_value),LEAN_SCALAR_PTR_LITERAL(114, 166, 225, 126, 93, 224, 221, 229)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtSymDSimpRewriteInline"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 71, 178, 69, 12, 114, 177, 201)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDSimprocParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "dsimprocParen"};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 243, 118, 39, 175, 170, 127, 242)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(255, 19, 66, 194, 48, 33, 24, 203)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 214, 0, 33, 63, 91, 131, 171)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimprocParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimprocParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtSymDSimprocParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 122, 191, 71, 70, 100, 27, 171)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "symDSimpFieldPre"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__1_value),LEAN_SCALAR_PTR_LITERAL(208, 114, 136, 35, 117, 78, 189, 21)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtSymDSimpFieldPre"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 2, 148, 55, 153, 251, 28, 11)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDSimpFieldPost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "symDSimpFieldPost"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 214, 53, 10, 203, 191, 152, 98)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSymDSimpFieldPost"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 32, 14, 166, 207, 243, 180, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "symDSimpFieldMaxSteps"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 215, 8, 180, 95, 67, 128, 125)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtSymDSimpFieldMaxSteps"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 71, 236, 147, 41, 41, 97, 20)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "registerSymDSimp"};
static const lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSymDSimpFieldPre___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 34, 78, 198, 88, 88, 53, 165)}};
static const lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterSymDSimp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRegisterSymDSimp___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymDSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtRegisterSymDSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(197, 165, 23, 30, 62, 252, 93, 117)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___boxed(lean_object*);
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = lean_box(0);
v___x_7_ = lean_unsigned_to_nat(16u);
v___x_8_ = lean_mk_array(v___x_7_, v___x_6_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_obj_once(&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2, &l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2_once, _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__2);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_9_);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_15_; 
v___x_12_ = lean_obj_once(&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3, &l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3_once, _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3);
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimprocAndThen___closed__1));
v___x_14_ = 0;
v___x_15_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_15_, 0, v___x_13_);
lean_ctor_set(v___x_15_, 1, v___x_12_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2, v___x_14_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2 + 1, v___x_14_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocAndThen(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4, &l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4_once, _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__4);
return v___x_16_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1(){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_35_ = l_Lean_Fmt_infixFmtAttribute;
v___x_36_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__5));
v___x_37_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___closed__8));
v___x_38_ = l_Lean_Fmt_fmtSymDSimprocAndThen;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_35_, v___x_36_, v___x_37_, v___x_38_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___boxed(lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1();
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
return v_res_42_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v___x_50_; lean_object* v___x_51_; 
v___x_48_ = lean_obj_once(&l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3, &l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3_once, _init_l_Lean_Fmt_fmtSymDSimprocAndThen___closed__3);
v___x_49_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimprocOrElse___closed__1));
v___x_50_ = 0;
v___x_51_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_51_, 0, v___x_49_);
lean_ctor_set(v___x_51_, 1, v___x_48_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*2, v___x_50_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*2 + 1, v___x_50_);
return v___x_51_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSymDSimprocOrElse(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_obj_once(&l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2, &l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2_once, _init_l_Lean_Fmt_fmtSymDSimprocOrElse___closed__2);
return v___x_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1(){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = l_Lean_Fmt_infixFmtAttribute;
v___x_67_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__1));
v___x_68_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___closed__3));
v___x_69_ = l_Lean_Fmt_fmtSymDSimprocOrElse;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_66_, v___x_67_, v___x_68_, v___x_69_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___boxed(lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1();
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline(lean_object* v_x_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1));
lean_inc(v_x_82_);
v___x_86_ = l_Lean_Syntax_isOfKind(v_x_82_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_87_; lean_object* v___x_88_; 
lean_dec(v_x_82_);
v___x_87_ = l_Lean_Fmt_Error_partialFormatter;
v___x_88_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v_a_84_);
return v___x_88_;
}
else
{
lean_object* v___x_89_; lean_object* v_rewriteTk_90_; lean_object* v___x_91_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v_rewriteTk_90_ = l_Lean_Syntax_getArg(v_x_82_, v___x_89_);
v___x_91_ = l_Lean_Fmt_fmt(v_rewriteTk_90_, v_a_83_, v_a_84_);
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v_a_93_; lean_object* v___x_94_; lean_object* v_lbTk_95_; lean_object* v___x_96_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc(v_a_92_);
v_a_93_ = lean_ctor_get(v___x_91_, 1);
lean_inc(v_a_93_);
lean_dec_ref_known(v___x_91_, 2);
v___x_94_ = lean_unsigned_to_nat(1u);
v_lbTk_95_ = l_Lean_Syntax_getArg(v_x_82_, v___x_94_);
v___x_96_ = l_Lean_Fmt_fmt(v_lbTk_95_, v_a_83_, v_a_93_);
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v_a_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v_thms_101_; lean_object* v___x_102_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_a_97_);
v_a_98_ = lean_ctor_get(v___x_96_, 1);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_96_, 2);
v___x_99_ = lean_unsigned_to_nat(2u);
v___x_100_ = l_Lean_Syntax_getArg(v_x_82_, v___x_99_);
v_thms_101_ = l_Lean_Syntax_getArgs(v___x_100_);
lean_dec(v___x_100_);
v___x_102_ = l_Lean_Fmt_fmtTSepArray___redArg(v_thms_101_, v_a_83_, v_a_98_);
if (lean_ptr_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v_a_104_; lean_object* v___x_105_; lean_object* v_rbTk_106_; lean_object* v___x_107_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_103_);
v_a_104_ = lean_ctor_get(v___x_102_, 1);
lean_inc(v_a_104_);
lean_dec_ref_known(v___x_102_, 2);
v___x_105_ = lean_unsigned_to_nat(3u);
v_rbTk_106_ = l_Lean_Syntax_getArg(v_x_82_, v___x_105_);
lean_dec(v_x_82_);
v___x_107_ = l_Lean_Fmt_fmt(v_rbTk_106_, v_a_83_, v_a_104_);
if (lean_ptr_tag(v___x_107_) == 0)
{
lean_object* v_a_108_; lean_object* v_a_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_126_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
v_a_109_ = lean_ctor_get(v___x_107_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_126_ == 0)
{
v___x_111_ = v___x_107_;
v_isShared_112_ = v_isSharedCheck_126_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_a_109_);
lean_inc(v_a_108_);
lean_dec(v___x_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_126_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_113_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__2));
v___x_114_ = 0;
v___x_115_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_115_, 0, v___x_114_);
lean_ctor_set_uint8(v___x_115_, 1, v___x_86_);
v___x_116_ = l_Lean_Fmt_Layouts_collection(v___x_113_, v_a_97_, v_a_103_, v_a_108_, v___x_115_);
lean_dec(v_a_103_);
v___x_117_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_117_, 0, v_a_92_);
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*1, v___x_86_);
v___x_118_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_118_, 0, v___x_116_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*1, v___x_86_);
v___x_119_ = lean_mk_empty_array_with_capacity(v___x_99_);
v___x_120_ = lean_array_push(v___x_119_, v___x_117_);
v___x_121_ = lean_array_push(v___x_120_, v___x_118_);
v___x_122_ = l_Lean_Fmt_Layouts_blocks(v___x_121_, v___x_86_);
lean_dec_ref(v___x_121_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_122_);
v___x_124_ = v___x_111_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_a_109_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
}
else
{
lean_dec(v_a_103_);
lean_dec(v_a_97_);
lean_dec(v_a_92_);
return v___x_107_;
}
}
else
{
lean_object* v_a_127_; lean_object* v_a_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_135_; 
lean_dec(v_a_97_);
lean_dec(v_a_92_);
lean_dec(v_x_82_);
v_a_127_ = lean_ctor_get(v___x_102_, 0);
v_a_128_ = lean_ctor_get(v___x_102_, 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v___x_102_);
if (v_isSharedCheck_135_ == 0)
{
v___x_130_ = v___x_102_;
v_isShared_131_ = v_isSharedCheck_135_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_a_128_);
lean_inc(v_a_127_);
lean_dec(v___x_102_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_135_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_a_127_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_a_128_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
else
{
lean_dec(v_a_92_);
lean_dec(v_x_82_);
return v___x_96_;
}
}
else
{
lean_dec(v_x_82_);
return v___x_91_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpRewriteInline___boxed(lean_object* v_x_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Lean_Fmt_fmtSymDSimpRewriteInline(v_x_136_, v_a_137_, v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1(){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_146_ = l_Lean_Fmt_fmtAttribute;
v___x_147_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpRewriteInline___closed__1));
v___x_148_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___closed__1));
v___x_149_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDSimpRewriteInline___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_146_, v___x_147_, v___x_148_, v___x_149_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___boxed(lean_object* v_a_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1();
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocParen(lean_object* v_x_161_, lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimprocParen___closed__1));
lean_inc(v_x_161_);
v___x_165_ = l_Lean_Syntax_isOfKind(v_x_161_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; 
lean_dec(v_x_161_);
v___x_166_ = l_Lean_Fmt_Error_partialFormatter;
v___x_167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
lean_ctor_set(v___x_167_, 1, v_a_163_);
return v___x_167_;
}
else
{
lean_object* v___x_168_; lean_object* v_lbTk_169_; lean_object* v___x_170_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v_lbTk_169_ = l_Lean_Syntax_getArg(v_x_161_, v___x_168_);
v___x_170_ = l_Lean_Fmt_fmt(v_lbTk_169_, v_a_162_, v_a_163_);
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; lean_object* v_a_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_171_);
v_a_172_ = lean_ctor_get(v___x_170_, 1);
lean_inc(v_a_172_);
lean_dec_ref_known(v___x_170_, 2);
v___x_173_ = lean_unsigned_to_nat(1u);
v___x_174_ = l_Lean_Syntax_getArg(v_x_161_, v___x_173_);
v___x_175_ = l_Lean_Fmt_fmt(v___x_174_, v_a_162_, v_a_172_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_178_; lean_object* v_rbTk_179_; lean_object* v___x_180_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_a_176_);
v_a_177_ = lean_ctor_get(v___x_175_, 1);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_175_, 2);
v___x_178_ = lean_unsigned_to_nat(2u);
v_rbTk_179_ = l_Lean_Syntax_getArg(v_x_161_, v___x_178_);
lean_dec(v_x_161_);
v___x_180_ = l_Lean_Fmt_fmt(v_rbTk_179_, v_a_162_, v_a_177_);
if (lean_ptr_tag(v___x_180_) == 0)
{
lean_object* v_a_181_; lean_object* v_a_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_190_; 
v_a_181_ = lean_ctor_get(v___x_180_, 0);
v_a_182_ = lean_ctor_get(v___x_180_, 1);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_180_);
if (v_isSharedCheck_190_ == 0)
{
v___x_184_ = v___x_180_;
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_a_182_);
lean_inc(v_a_181_);
lean_dec(v___x_180_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = l_Lean_Fmt_Layouts_parens(v_a_171_, v_a_176_, v_a_181_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_186_);
v___x_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_a_182_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
else
{
lean_dec(v_a_176_);
lean_dec(v_a_171_);
return v___x_180_;
}
}
else
{
lean_dec(v_a_171_);
lean_dec(v_x_161_);
return v___x_175_;
}
}
else
{
lean_dec(v_x_161_);
return v___x_170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimprocParen___boxed(lean_object* v_x_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Lean_Fmt_fmtSymDSimprocParen(v_x_191_, v_a_192_, v_a_193_);
lean_dec_ref(v_a_192_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1(){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_201_ = l_Lean_Fmt_fmtAttribute;
v___x_202_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimprocParen___closed__1));
v___x_203_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___closed__1));
v___x_204_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDSimprocParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_201_, v___x_202_, v___x_203_, v___x_204_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___boxed(lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1();
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre(lean_object* v_x_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2));
lean_inc(v_x_216_);
v___x_220_ = l_Lean_Syntax_isOfKind(v_x_216_, v___x_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; 
lean_dec(v_x_216_);
v___x_221_ = l_Lean_Fmt_Error_partialFormatter;
v___x_222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v_a_218_);
return v___x_222_;
}
else
{
lean_object* v___x_223_; lean_object* v_preTk_224_; lean_object* v___x_225_; 
v___x_223_ = lean_unsigned_to_nat(0u);
v_preTk_224_ = l_Lean_Syntax_getArg(v_x_216_, v___x_223_);
v___x_225_ = l_Lean_Fmt_fmt(v_preTk_224_, v_a_217_, v_a_218_);
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; lean_object* v_a_227_; lean_object* v___x_228_; lean_object* v_colonEqTk_229_; lean_object* v___x_230_; 
v_a_226_ = lean_ctor_get(v___x_225_, 0);
lean_inc(v_a_226_);
v_a_227_ = lean_ctor_get(v___x_225_, 1);
lean_inc(v_a_227_);
lean_dec_ref_known(v___x_225_, 2);
v___x_228_ = lean_unsigned_to_nat(1u);
v_colonEqTk_229_ = l_Lean_Syntax_getArg(v_x_216_, v___x_228_);
v___x_230_ = l_Lean_Fmt_fmt(v_colonEqTk_229_, v_a_217_, v_a_227_);
if (lean_ptr_tag(v___x_230_) == 0)
{
lean_object* v_a_231_; lean_object* v_a_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v_a_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_a_231_);
v_a_232_ = lean_ctor_get(v___x_230_, 1);
lean_inc(v_a_232_);
lean_dec_ref_known(v___x_230_, 2);
v___x_233_ = lean_unsigned_to_nat(2u);
v___x_234_ = l_Lean_Syntax_getArg(v_x_216_, v___x_233_);
lean_dec(v_x_216_);
v___x_235_ = l_Lean_Fmt_fmt(v___x_234_, v_a_217_, v_a_232_);
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v_a_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_246_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
v_a_237_ = lean_ctor_get(v___x_235_, 1);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_246_ == 0)
{
v___x_239_ = v___x_235_;
v_isShared_240_ = v_isSharedCheck_246_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_a_237_);
lean_inc(v_a_236_);
lean_dec(v___x_235_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_246_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_241_ = 0;
v___x_242_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_226_, v_a_231_, v_a_236_, v___x_241_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___x_242_);
v___x_244_ = v___x_239_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_a_237_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
else
{
lean_dec(v_a_231_);
lean_dec(v_a_226_);
return v___x_235_;
}
}
else
{
lean_dec(v_a_226_);
lean_dec(v_x_216_);
return v___x_230_;
}
}
else
{
lean_dec(v_x_216_);
return v___x_225_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPre___boxed(lean_object* v_x_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_Fmt_fmtSymDSimpFieldPre(v_x_247_, v_a_248_, v_a_249_);
lean_dec_ref(v_a_248_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1(){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_257_ = l_Lean_Fmt_fmtAttribute;
v___x_258_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldPre___closed__2));
v___x_259_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___closed__1));
v___x_260_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDSimpFieldPre___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_257_, v___x_258_, v___x_259_, v___x_260_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___boxed(lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1();
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost(lean_object* v_x_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_274_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1));
lean_inc(v_x_271_);
v___x_275_ = l_Lean_Syntax_isOfKind(v_x_271_, v___x_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v_x_271_);
v___x_276_ = l_Lean_Fmt_Error_partialFormatter;
v___x_277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v_a_273_);
return v___x_277_;
}
else
{
lean_object* v___x_278_; lean_object* v_postTk_279_; lean_object* v___x_280_; 
v___x_278_ = lean_unsigned_to_nat(0u);
v_postTk_279_ = l_Lean_Syntax_getArg(v_x_271_, v___x_278_);
v___x_280_ = l_Lean_Fmt_fmt(v_postTk_279_, v_a_272_, v_a_273_);
if (lean_ptr_tag(v___x_280_) == 0)
{
lean_object* v_a_281_; lean_object* v_a_282_; lean_object* v___x_283_; lean_object* v_colonEqTk_284_; lean_object* v___x_285_; 
v_a_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_a_281_);
v_a_282_ = lean_ctor_get(v___x_280_, 1);
lean_inc(v_a_282_);
lean_dec_ref_known(v___x_280_, 2);
v___x_283_ = lean_unsigned_to_nat(1u);
v_colonEqTk_284_ = l_Lean_Syntax_getArg(v_x_271_, v___x_283_);
v___x_285_ = l_Lean_Fmt_fmt(v_colonEqTk_284_, v_a_272_, v_a_282_);
if (lean_ptr_tag(v___x_285_) == 0)
{
lean_object* v_a_286_; lean_object* v_a_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v_a_286_ = lean_ctor_get(v___x_285_, 0);
lean_inc(v_a_286_);
v_a_287_ = lean_ctor_get(v___x_285_, 1);
lean_inc(v_a_287_);
lean_dec_ref_known(v___x_285_, 2);
v___x_288_ = lean_unsigned_to_nat(2u);
v___x_289_ = l_Lean_Syntax_getArg(v_x_271_, v___x_288_);
lean_dec(v_x_271_);
v___x_290_ = l_Lean_Fmt_fmt(v___x_289_, v_a_272_, v_a_287_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_301_; 
v_a_291_ = lean_ctor_get(v___x_290_, 0);
v_a_292_ = lean_ctor_get(v___x_290_, 1);
v_isSharedCheck_301_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_301_ == 0)
{
v___x_294_ = v___x_290_;
v_isShared_295_ = v_isSharedCheck_301_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_a_292_);
lean_inc(v_a_291_);
lean_dec(v___x_290_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_301_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
uint8_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_296_ = 0;
v___x_297_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_281_, v_a_286_, v_a_291_, v___x_296_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 0, v___x_297_);
v___x_299_ = v___x_294_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_a_292_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
else
{
lean_dec(v_a_286_);
lean_dec(v_a_281_);
return v___x_290_;
}
}
else
{
lean_dec(v_a_281_);
lean_dec(v_x_271_);
return v___x_285_;
}
}
else
{
lean_dec(v_x_271_);
return v___x_280_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldPost___boxed(lean_object* v_x_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_Fmt_fmtSymDSimpFieldPost(v_x_302_, v_a_303_, v_a_304_);
lean_dec_ref(v_a_303_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1(){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_312_ = l_Lean_Fmt_fmtAttribute;
v___x_313_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldPost___closed__1));
v___x_314_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___closed__1));
v___x_315_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDSimpFieldPost___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_312_, v___x_313_, v___x_314_, v___x_315_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___boxed(lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1();
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps(lean_object* v_x_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1));
lean_inc(v_x_329_);
v___x_333_ = l_Lean_Syntax_isOfKind(v_x_329_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; 
lean_dec(v_x_329_);
v___x_334_ = l_Lean_Fmt_Error_partialFormatter;
v___x_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v_a_331_);
return v___x_335_;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_336_ = lean_unsigned_to_nat(2u);
v___x_337_ = l_Lean_Syntax_getArg(v_x_329_, v___x_336_);
v___x_338_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__3));
lean_inc(v___x_337_);
v___x_339_ = l_Lean_Syntax_isOfKind(v___x_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v___x_337_);
lean_dec(v_x_329_);
v___x_340_ = l_Lean_Fmt_Error_partialFormatter;
v___x_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v_a_331_);
return v___x_341_;
}
else
{
lean_object* v___x_342_; lean_object* v_maxStepsTk_343_; lean_object* v___x_344_; 
v___x_342_ = lean_unsigned_to_nat(0u);
v_maxStepsTk_343_ = l_Lean_Syntax_getArg(v_x_329_, v___x_342_);
v___x_344_ = l_Lean_Fmt_fmt(v_maxStepsTk_343_, v_a_330_, v_a_331_);
if (lean_ptr_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_347_; lean_object* v_colonEqTk_348_; lean_object* v___x_349_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_345_);
v_a_346_ = lean_ctor_get(v___x_344_, 1);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_344_, 2);
v___x_347_ = lean_unsigned_to_nat(1u);
v_colonEqTk_348_ = l_Lean_Syntax_getArg(v_x_329_, v___x_347_);
lean_dec(v_x_329_);
v___x_349_ = l_Lean_Fmt_fmt(v_colonEqTk_348_, v_a_330_, v_a_346_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v_a_351_; lean_object* v___x_352_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_350_);
v_a_351_ = lean_ctor_get(v___x_349_, 1);
lean_inc(v_a_351_);
lean_dec_ref_known(v___x_349_, 2);
v___x_352_ = l_Lean_Fmt_fmt(v___x_337_, v_a_330_, v_a_351_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v_a_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_363_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
v_a_354_ = lean_ctor_get(v___x_352_, 1);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_363_ == 0)
{
v___x_356_ = v___x_352_;
v_isShared_357_ = v_isSharedCheck_363_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_a_354_);
lean_inc(v_a_353_);
lean_dec(v___x_352_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_363_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_358_ = 0;
v___x_359_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_345_, v_a_350_, v_a_353_, v___x_358_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_359_);
v___x_361_ = v___x_356_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_a_354_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
else
{
lean_dec(v_a_350_);
lean_dec(v_a_345_);
return v___x_352_;
}
}
else
{
lean_dec(v_a_345_);
lean_dec(v___x_337_);
return v___x_349_;
}
}
else
{
lean_dec(v___x_337_);
lean_dec(v_x_329_);
return v___x_344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___boxed(lean_object* v_x_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_Fmt_fmtSymDSimpFieldMaxSteps(v_x_364_, v_a_365_, v_a_366_);
lean_dec_ref(v_a_365_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1(){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = l_Lean_Fmt_fmtAttribute;
v___x_375_ = ((lean_object*)(l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___closed__1));
v___x_376_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___closed__1));
v___x_377_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymDSimpFieldMaxSteps___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_374_, v___x_375_, v___x_376_, v___x_377_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___boxed(lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1();
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymDSimp(lean_object* v_x_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterSymDSimp___closed__1));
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
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; uint8_t v___x_401_; 
v___x_398_ = lean_unsigned_to_nat(1u);
v___x_399_ = l_Lean_Syntax_getArg(v_x_391_, v___x_398_);
v___x_400_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterSymDSimp___closed__3));
lean_inc(v___x_399_);
v___x_401_ = l_Lean_Syntax_isOfKind(v___x_399_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; lean_object* v___x_403_; 
lean_dec(v___x_399_);
lean_dec(v_x_391_);
v___x_402_ = l_Lean_Fmt_Error_partialFormatter;
v___x_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
lean_ctor_set(v___x_403_, 1, v_a_393_);
return v___x_403_;
}
else
{
lean_object* v___x_404_; lean_object* v_registerSymDSimpTk_405_; lean_object* v___x_406_; 
v___x_404_ = lean_unsigned_to_nat(0u);
v_registerSymDSimpTk_405_ = l_Lean_Syntax_getArg(v_x_391_, v___x_404_);
v___x_406_ = l_Lean_Fmt_fmt(v_registerSymDSimpTk_405_, v_a_392_, v_a_393_);
if (lean_ptr_tag(v___x_406_) == 0)
{
lean_object* v_a_407_; lean_object* v_a_408_; lean_object* v___x_409_; 
v_a_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc(v_a_407_);
v_a_408_ = lean_ctor_get(v___x_406_, 1);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_406_, 2);
v___x_409_ = l_Lean_Fmt_fmt(v___x_399_, v_a_392_, v_a_408_);
if (lean_ptr_tag(v___x_409_) == 0)
{
lean_object* v_a_410_; lean_object* v_a_411_; lean_object* v___x_412_; lean_object* v_whereTk_413_; lean_object* v___x_414_; 
v_a_410_ = lean_ctor_get(v___x_409_, 0);
lean_inc(v_a_410_);
v_a_411_ = lean_ctor_get(v___x_409_, 1);
lean_inc(v_a_411_);
lean_dec_ref_known(v___x_409_, 2);
v___x_412_ = lean_unsigned_to_nat(2u);
v_whereTk_413_ = l_Lean_Syntax_getArg(v_x_391_, v___x_412_);
v___x_414_ = l_Lean_Fmt_fmt(v_whereTk_413_, v_a_392_, v_a_411_);
if (lean_ptr_tag(v___x_414_) == 0)
{
lean_object* v_a_415_; lean_object* v_a_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v_fields_419_; lean_object* v___x_420_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc(v_a_415_);
v_a_416_ = lean_ctor_get(v___x_414_, 1);
lean_inc(v_a_416_);
lean_dec_ref_known(v___x_414_, 2);
v___x_417_ = lean_unsigned_to_nat(3u);
v___x_418_ = l_Lean_Syntax_getArg(v_x_391_, v___x_417_);
lean_dec(v_x_391_);
v_fields_419_ = l_Lean_Syntax_getArgs(v___x_418_);
lean_dec(v___x_418_);
v___x_420_ = l_Lean_Fmt_fmtArray___redArg(v_fields_419_, v_a_392_, v_a_416_);
if (lean_ptr_tag(v___x_420_) == 0)
{
lean_object* v_a_421_; lean_object* v_a_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_438_; 
v_a_421_ = lean_ctor_get(v___x_420_, 0);
v_a_422_ = lean_ctor_get(v___x_420_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_420_);
if (v_isSharedCheck_438_ == 0)
{
v___x_424_ = v___x_420_;
v_isShared_425_ = v_isSharedCheck_438_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_a_422_);
lean_inc(v_a_421_);
lean_dec(v___x_420_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_438_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_436_; 
v___x_426_ = lean_mk_empty_array_with_capacity(v___x_412_);
v___x_427_ = lean_array_push(v___x_426_, v_a_407_);
v___x_428_ = lean_array_push(v___x_427_, v_a_410_);
v___x_429_ = 0;
v___x_430_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_430_, 0, v___x_401_);
lean_ctor_set_uint8(v___x_430_, 1, v___x_429_);
lean_ctor_set_uint8(v___x_430_, 2, v___x_429_);
lean_ctor_set_uint8(v___x_430_, 3, v___x_429_);
v___x_431_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_428_, v___x_430_);
v___x_432_ = l_Lean_Fmt_Layouts_lines(v_a_421_);
lean_dec(v_a_421_);
v___x_433_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_433_, 0, v___x_429_);
lean_ctor_set_uint8(v___x_433_, 1, v___x_401_);
v___x_434_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_431_, v_a_415_, v___x_432_, v___x_433_);
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 0, v___x_434_);
v___x_436_ = v___x_424_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_a_422_);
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
lean_object* v_a_439_; lean_object* v_a_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_447_; 
lean_dec(v_a_415_);
lean_dec(v_a_410_);
lean_dec(v_a_407_);
v_a_439_ = lean_ctor_get(v___x_420_, 0);
v_a_440_ = lean_ctor_get(v___x_420_, 1);
v_isSharedCheck_447_ = !lean_is_exclusive(v___x_420_);
if (v_isSharedCheck_447_ == 0)
{
v___x_442_ = v___x_420_;
v_isShared_443_ = v_isSharedCheck_447_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_a_440_);
lean_inc(v_a_439_);
lean_dec(v___x_420_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_447_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_445_; 
if (v_isShared_443_ == 0)
{
v___x_445_ = v___x_442_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_a_439_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_a_440_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
else
{
lean_dec(v_a_410_);
lean_dec(v_a_407_);
lean_dec(v_x_391_);
return v___x_414_;
}
}
else
{
lean_dec(v_a_407_);
lean_dec(v_x_391_);
return v___x_409_;
}
}
else
{
lean_dec(v___x_399_);
lean_dec(v_x_391_);
return v___x_406_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterSymDSimp___boxed(lean_object* v_x_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_Lean_Fmt_fmtRegisterSymDSimp(v_x_448_, v_a_449_, v_a_450_);
lean_dec_ref(v_a_449_);
return v_res_451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1(){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_458_ = l_Lean_Fmt_fmtAttribute;
v___x_459_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterSymDSimp___closed__1));
v___x_460_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___closed__1));
v___x_461_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRegisterSymDSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_458_, v___x_459_, v___x_460_, v___x_461_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___boxed(lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1();
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
return v_res_465_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(uint8_t builtin) {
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
l_Lean_Fmt_fmtSymDSimprocAndThen = _init_l_Lean_Fmt_fmtSymDSimprocAndThen();
lean_mark_persistent(l_Lean_Fmt_fmtSymDSimprocAndThen);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocAndThen___regBuiltin_Lean_Fmt_fmtSymDSimprocAndThen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSymDSimprocOrElse = _init_l_Lean_Fmt_fmtSymDSimprocOrElse();
lean_mark_persistent(l_Lean_Fmt_fmtSymDSimprocOrElse);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocOrElse___regBuiltin_Lean_Fmt_fmtSymDSimprocOrElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpRewriteInline___regBuiltin_Lean_Fmt_fmtSymDSimpRewriteInline__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimprocParen___regBuiltin_Lean_Fmt_fmtSymDSimprocParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPre___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPre__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldPost___regBuiltin_Lean_Fmt_fmtSymDSimpFieldPost__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtSymDSimpFieldMaxSteps___regBuiltin_Lean_Fmt_fmtSymDSimpFieldMaxSteps__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL_0__Lean_Fmt_fmtRegisterSymDSimp___regBuiltin_Lean_Fmt_fmtRegisterSymDSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Sym_DSimp_DSimprocDSL(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Sym_DSimp_DSimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Sym_DSimp_DSimprocDSL(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_DSimp_DSimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Sym_DSimp_DSimprocDSL(builtin);
}
#ifdef __cplusplus
}
#endif
