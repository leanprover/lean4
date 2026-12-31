// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Simproc
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Simproc meta import Lean.Parser.Command import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimprocLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtSimprocLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimprocLike___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimprocLike___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtSimprocLike___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimprocLike___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimprocLike___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtSimprocLike___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimprocLike___closed__2_value;
static const lean_array_object l_Lean_Fmt_fmtSimprocLike___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtSimprocLike___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSimprocLike___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPatternLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPatternLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttrLike(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttrLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "command__Simproc__[_]_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__4_value),LEAN_SCALAR_PTR_LITERAL(247, 10, 201, 188, 148, 134, 66, 9)}};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__7_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__9_value;
static const lean_string_object l_Lean_Fmt_fmtSimproc___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__10_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__11_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__11_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimproc___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__11_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__10_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtSimproc___closed__11 = (const lean_object*)&l_Lean_Fmt_fmtSimproc___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 169, 123, 48, 92, 219, 86, 181)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "command__Dsimproc__[_]_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtDSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimproc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimproc___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimproc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimproc___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 16, 232, 139, 82, 11, 60, 99)}};
static const lean_object* l_Lean_Fmt_fmtDSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimproc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 149, 63, 38, 27, 85, 230, 144)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___boxed(lean_object*);
static const lean_array_object l_Lean_Fmt_fmtSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "command_Simproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimprocDecl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocDecl___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 139, 147, 138, 247, 237, 61, 250)}};
static const lean_object* l_Lean_Fmt_fmtSimprocDecl___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimprocDecl___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 181, 242, 173, 159, 205, 225, 247)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "command_Dsimproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtDSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimprocDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimprocDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimprocDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimprocDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimprocDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDSimprocDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 5, 118, 89, 162, 130, 40, 80)}};
static const lean_object* l_Lean_Fmt_fmtDSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimprocDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtDSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 144, 194, 212, 213, 214, 98, 60)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "command__Builtin_simproc__[_]_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 226, 216, 188, 254, 131, 81, 168)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimproc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtBuiltinSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 180, 89, 134, 78, 140, 114, 144)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinDSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "command__Builtin_dsimproc__[_]_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinDSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinDSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 5, 95, 80, 27, 210, 221, 36)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinDSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinDSimproc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtBuiltinDSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 82, 98, 67, 64, 2, 128, 246)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "command_Builtin_simproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 244, 85, 86, 69, 85, 20, 202)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtBuiltinSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 26, 111, 247, 40, 0, 18, 166)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "command_Builtin_dsimproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 226, 173, 154, 110, 51, 239, 123)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtBuiltinDSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 85, 91, 82, 150, 41, 6, 161)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimprocPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simprocPattern"};
static const lean_object* l_Lean_Fmt_fmtSimprocPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimprocPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimprocPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 202, 22, 200, 44, 153, 152, 252)}};
static const lean_object* l_Lean_Fmt_fmtSimprocPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimprocPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtSimprocPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 34, 162, 9, 232, 205, 182, 105)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "simprocPatternBuiltin"};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 222, 179, 10, 105, 49, 55, 147)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtBuiltinSimprocPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 150, 97, 64, 18, 218, 206, 194)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtSimprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSimprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "simprocAttr"};
static const lean_object* l_Lean_Fmt_fmtSimprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimprocAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 18, 96, 241, 98, 31, 116, 164)}};
static const lean_object* l_Lean_Fmt_fmtSimprocAttr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSimprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 169, 241, 246, 182, 150, 64, 130)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSevalprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "sevalprocAttr"};
static const lean_object* l_Lean_Fmt_fmtSevalprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtSevalprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(132, 11, 137, 55, 180, 134, 243, 204)}};
static const lean_object* l_Lean_Fmt_fmtSevalprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSevalprocAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSevalprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSevalprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtSevalprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 179, 110, 98, 189, 113, 83, 204)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "simprocBuiltinAttr"};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 10, 79, 178, 22, 57, 41, 253)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtBuiltinSimprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 121, 216, 162, 138, 157, 88, 169)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "sevalprocBuiltinAttr"};
static const lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 215, 225, 250, 188, 171, 99, 207)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtBuiltinSevalprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 178, 219, 243, 193, 198, 19, 129)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocLike(lean_object* v_docComment_x3f_10_, lean_object* v_mods_11_, lean_object* v_simprocTk_12_, lean_object* v_phase_x3f_13_, lean_object* v_lbTk_x3f_14_, lean_object* v_ids_x3f_15_, lean_object* v_rbTk_x3f_16_, lean_object* v_declId_17_, lean_object* v_lparenTk_18_, lean_object* v_trigger_19_, lean_object* v_rparenTk_20_, lean_object* v_colonEqTk_21_, lean_object* v_body_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_Fmt_fmt(v_simprocTk_12_, v_a_23_, v_a_24_);
if (lean_ptr_tag(v___x_25_) == 0)
{
lean_object* v_a_26_; lean_object* v_a_27_; lean_object* v___x_28_; 
v_a_26_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_a_26_);
v_a_27_ = lean_ctor_get(v___x_25_, 1);
lean_inc(v_a_27_);
lean_dec_ref_known(v___x_25_, 2);
v___x_28_ = l_Lean_Fmt_fmt_x3f(v_phase_x3f_13_, v_a_23_, v_a_27_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v_a_30_; lean_object* v___x_31_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_29_);
v_a_30_ = lean_ctor_get(v___x_28_, 1);
lean_inc(v_a_30_);
lean_dec_ref_known(v___x_28_, 2);
v___x_31_ = l_Lean_Fmt_fmt_x3f(v_lbTk_x3f_14_, v_a_23_, v_a_30_);
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v_a_33_; lean_object* v___x_34_; lean_object* v___y_36_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
lean_inc(v_a_32_);
v_a_33_ = lean_ctor_get(v___x_31_, 1);
lean_inc(v_a_33_);
lean_dec_ref_known(v___x_31_, 2);
v___x_34_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocLike___closed__0));
if (!lean_is_scalar(v_ids_x3f_15_))
{
lean_object* v_val_97_; 
v_val_97_ = lean_ctor_get(v_ids_x3f_15_, 0);
lean_inc(v_val_97_);
lean_dec_ref_known(v_ids_x3f_15_, 1);
v___y_36_ = v_val_97_;
goto v___jp_35_;
}
else
{
lean_object* v___x_96_; 
v___x_96_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocLike___closed__3));
v___y_36_ = v___x_96_;
goto v___jp_35_;
}
v___jp_35_:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_36_, v_a_23_, v_a_33_);
if (lean_ptr_tag(v___x_37_) == 0)
{
lean_object* v_a_38_; lean_object* v_a_39_; lean_object* v___x_40_; 
v_a_38_ = lean_ctor_get(v___x_37_, 0);
lean_inc(v_a_38_);
v_a_39_ = lean_ctor_get(v___x_37_, 1);
lean_inc(v_a_39_);
lean_dec_ref_known(v___x_37_, 2);
v___x_40_ = l_Lean_Fmt_fmt_x3f(v_rbTk_x3f_16_, v_a_23_, v_a_39_);
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_object* v_a_41_; lean_object* v_a_42_; lean_object* v___x_43_; 
v_a_41_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_41_);
v_a_42_ = lean_ctor_get(v___x_40_, 1);
lean_inc(v_a_42_);
lean_dec_ref_known(v___x_40_, 2);
v___x_43_ = l_Lean_Fmt_fmt(v_declId_17_, v_a_23_, v_a_42_);
if (lean_ptr_tag(v___x_43_) == 0)
{
lean_object* v_a_44_; lean_object* v_a_45_; lean_object* v___x_46_; 
v_a_44_ = lean_ctor_get(v___x_43_, 0);
lean_inc(v_a_44_);
v_a_45_ = lean_ctor_get(v___x_43_, 1);
lean_inc(v_a_45_);
lean_dec_ref_known(v___x_43_, 2);
v___x_46_ = l_Lean_Fmt_fmt(v_lparenTk_18_, v_a_23_, v_a_45_);
if (lean_ptr_tag(v___x_46_) == 0)
{
lean_object* v_a_47_; lean_object* v_a_48_; lean_object* v___x_49_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_47_);
v_a_48_ = lean_ctor_get(v___x_46_, 1);
lean_inc(v_a_48_);
lean_dec_ref_known(v___x_46_, 2);
v___x_49_ = l_Lean_Fmt_fmt(v_trigger_19_, v_a_23_, v_a_48_);
if (lean_ptr_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v_a_51_; lean_object* v___x_52_; 
v_a_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_50_);
v_a_51_ = lean_ctor_get(v___x_49_, 1);
lean_inc(v_a_51_);
lean_dec_ref_known(v___x_49_, 2);
v___x_52_ = l_Lean_Fmt_fmt(v_rparenTk_20_, v_a_23_, v_a_51_);
if (lean_ptr_tag(v___x_52_) == 0)
{
lean_object* v_a_53_; lean_object* v_a_54_; lean_object* v___x_55_; 
v_a_53_ = lean_ctor_get(v___x_52_, 0);
lean_inc(v_a_53_);
v_a_54_ = lean_ctor_get(v___x_52_, 1);
lean_inc(v_a_54_);
lean_dec_ref_known(v___x_52_, 2);
v___x_55_ = l_Lean_Fmt_fmt(v_colonEqTk_21_, v_a_23_, v_a_54_);
if (lean_ptr_tag(v___x_55_) == 0)
{
lean_object* v_a_56_; lean_object* v_a_57_; lean_object* v___x_58_; 
v_a_56_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_a_56_);
v_a_57_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_a_57_);
lean_dec_ref_known(v___x_55_, 2);
v___x_58_ = l_Lean_Fmt_fmt(v_body_22_, v_a_23_, v_a_57_);
if (lean_ptr_tag(v___x_58_) == 0)
{
lean_object* v_a_59_; lean_object* v_a_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; uint8_t v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v_a_59_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_a_59_);
v_a_60_ = lean_ctor_get(v___x_58_, 1);
lean_inc(v_a_60_);
lean_dec_ref_known(v___x_58_, 2);
v___x_61_ = lean_unsigned_to_nat(2u);
v___x_62_ = lean_mk_empty_array_with_capacity(v___x_61_);
lean_inc_ref(v___x_62_);
v___x_63_ = lean_array_push(v___x_62_, v_a_26_);
v___x_64_ = lean_array_push(v___x_63_, v_a_29_);
v___x_65_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_64_);
lean_dec_ref(v___x_64_);
v___x_66_ = 0;
v___x_67_ = 1;
v___x_68_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocLike___closed__1));
v___x_69_ = l_Lean_Fmt_Layouts_collection(v___x_34_, v_a_32_, v_a_38_, v_a_41_, v___x_68_);
lean_dec(v_a_38_);
v___x_70_ = l_Lean_Fmt_Layouts_parens(v_a_47_, v_a_50_, v_a_53_);
v___x_71_ = lean_array_push(v___x_62_, v_a_44_);
v___x_72_ = lean_array_push(v___x_71_, v___x_70_);
v___x_73_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocLike___closed__2));
v___x_74_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_72_, v___x_73_);
v___x_75_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_75_, 0, v___x_65_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___x_67_);
v___x_76_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_76_, 0, v___x_69_);
lean_ctor_set_uint8(v___x_76_, sizeof(void*)*1, v___x_67_);
v___x_77_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_77_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*1, v___x_67_);
v___x_78_ = lean_unsigned_to_nat(3u);
v___x_79_ = lean_mk_empty_array_with_capacity(v___x_78_);
v___x_80_ = lean_array_push(v___x_79_, v___x_75_);
v___x_81_ = lean_array_push(v___x_80_, v___x_76_);
v___x_82_ = lean_array_push(v___x_81_, v___x_77_);
v___x_83_ = l_Lean_Fmt_Layouts_blocks(v___x_82_, v___x_67_);
lean_dec_ref(v___x_82_);
v___x_84_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_83_, v_a_56_, v_a_59_, v___x_66_);
v___x_85_ = lean_box(0);
v___x_86_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_10_, v___x_85_, v_mods_11_, v___x_84_, v_a_23_, v_a_60_);
return v___x_86_;
}
else
{
lean_dec(v_a_56_);
lean_dec(v_a_53_);
lean_dec(v_a_50_);
lean_dec(v_a_47_);
lean_dec(v_a_44_);
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_docComment_x3f_10_);
return v___x_58_;
}
}
else
{
lean_dec(v_a_53_);
lean_dec(v_a_50_);
lean_dec(v_a_47_);
lean_dec(v_a_44_);
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_docComment_x3f_10_);
return v___x_55_;
}
}
else
{
lean_dec(v_a_50_);
lean_dec(v_a_47_);
lean_dec(v_a_44_);
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_docComment_x3f_10_);
return v___x_52_;
}
}
else
{
lean_dec(v_a_47_);
lean_dec(v_a_44_);
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_docComment_x3f_10_);
return v___x_49_;
}
}
else
{
lean_dec(v_a_44_);
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_docComment_x3f_10_);
return v___x_46_;
}
}
else
{
lean_dec(v_a_41_);
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_docComment_x3f_10_);
return v___x_43_;
}
}
else
{
lean_dec(v_a_38_);
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_declId_17_);
lean_dec(v_docComment_x3f_10_);
return v___x_40_;
}
}
else
{
lean_object* v_a_87_; lean_object* v_a_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_95_; 
lean_dec(v_a_32_);
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_declId_17_);
lean_dec(v_rbTk_x3f_16_);
lean_dec(v_docComment_x3f_10_);
v_a_87_ = lean_ctor_get(v___x_37_, 0);
v_a_88_ = lean_ctor_get(v___x_37_, 1);
v_isSharedCheck_95_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_95_ == 0)
{
v___x_90_ = v___x_37_;
v_isShared_91_ = v_isSharedCheck_95_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_a_88_);
lean_inc(v_a_87_);
lean_dec(v___x_37_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_95_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_93_; 
if (v_isShared_91_ == 0)
{
v___x_93_ = v___x_90_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_a_87_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v_a_88_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
}
}
}
else
{
lean_dec(v_a_29_);
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_declId_17_);
lean_dec(v_rbTk_x3f_16_);
lean_dec(v_ids_x3f_15_);
lean_dec(v_docComment_x3f_10_);
return v___x_31_;
}
}
else
{
lean_dec(v_a_26_);
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_declId_17_);
lean_dec(v_rbTk_x3f_16_);
lean_dec(v_ids_x3f_15_);
lean_dec(v_lbTk_x3f_14_);
lean_dec(v_docComment_x3f_10_);
return v___x_28_;
}
}
else
{
lean_dec(v_body_22_);
lean_dec(v_colonEqTk_21_);
lean_dec(v_rparenTk_20_);
lean_dec(v_trigger_19_);
lean_dec(v_lparenTk_18_);
lean_dec(v_declId_17_);
lean_dec(v_rbTk_x3f_16_);
lean_dec(v_ids_x3f_15_);
lean_dec(v_lbTk_x3f_14_);
lean_dec(v_phase_x3f_13_);
lean_dec(v_docComment_x3f_10_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocLike___boxed(lean_object* v_docComment_x3f_98_, lean_object* v_mods_99_, lean_object* v_simprocTk_100_, lean_object* v_phase_x3f_101_, lean_object* v_lbTk_x3f_102_, lean_object* v_ids_x3f_103_, lean_object* v_rbTk_x3f_104_, lean_object* v_declId_105_, lean_object* v_lparenTk_106_, lean_object* v_trigger_107_, lean_object* v_rparenTk_108_, lean_object* v_colonEqTk_109_, lean_object* v_body_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_98_, v_mods_99_, v_simprocTk_100_, v_phase_x3f_101_, v_lbTk_x3f_102_, v_ids_x3f_103_, v_rbTk_x3f_104_, v_declId_105_, v_lparenTk_106_, v_trigger_107_, v_rparenTk_108_, v_colonEqTk_109_, v_body_110_, v_a_111_, v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec_ref(v_mods_99_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPatternLike(lean_object* v_simprocPatternTk_114_, lean_object* v_pattern_115_, lean_object* v_arrowTk_116_, lean_object* v_declId_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_Fmt_fmt(v_simprocPatternTk_114_, v_a_118_, v_a_119_);
if (lean_ptr_tag(v___x_120_) == 0)
{
lean_object* v_a_121_; lean_object* v_a_122_; lean_object* v___x_123_; 
v_a_121_ = lean_ctor_get(v___x_120_, 0);
lean_inc(v_a_121_);
v_a_122_ = lean_ctor_get(v___x_120_, 1);
lean_inc(v_a_122_);
lean_dec_ref_known(v___x_120_, 2);
v___x_123_ = l_Lean_Fmt_fmt(v_pattern_115_, v_a_118_, v_a_122_);
if (lean_ptr_tag(v___x_123_) == 0)
{
lean_object* v_a_124_; lean_object* v_a_125_; lean_object* v___x_126_; 
v_a_124_ = lean_ctor_get(v___x_123_, 0);
lean_inc(v_a_124_);
v_a_125_ = lean_ctor_get(v___x_123_, 1);
lean_inc(v_a_125_);
lean_dec_ref_known(v___x_123_, 2);
v___x_126_ = l_Lean_Fmt_fmt(v_arrowTk_116_, v_a_118_, v_a_125_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
v_a_128_ = lean_ctor_get(v___x_126_, 1);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_126_, 2);
v___x_129_ = l_Lean_Fmt_fmt(v_declId_117_, v_a_118_, v_a_128_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v_a_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_146_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
v_a_131_ = lean_ctor_get(v___x_129_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_146_ == 0)
{
v___x_133_ = v___x_129_;
v_isShared_134_ = v_isSharedCheck_146_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_a_131_);
lean_inc(v_a_130_);
lean_dec(v___x_129_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_146_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
uint8_t v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_135_ = 0;
v___x_136_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_124_, v_a_127_, v_a_130_, v___x_135_);
v___x_137_ = lean_unsigned_to_nat(2u);
v___x_138_ = lean_mk_empty_array_with_capacity(v___x_137_);
v___x_139_ = lean_array_push(v___x_138_, v_a_121_);
v___x_140_ = lean_array_push(v___x_139_, v___x_136_);
v___x_141_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocLike___closed__2));
v___x_142_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_140_, v___x_141_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_142_);
v___x_144_ = v___x_133_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_a_131_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
else
{
lean_dec(v_a_127_);
lean_dec(v_a_124_);
lean_dec(v_a_121_);
return v___x_129_;
}
}
else
{
lean_dec(v_a_124_);
lean_dec(v_a_121_);
lean_dec(v_declId_117_);
return v___x_126_;
}
}
else
{
lean_dec(v_a_121_);
lean_dec(v_declId_117_);
lean_dec(v_arrowTk_116_);
return v___x_123_;
}
}
else
{
lean_dec(v_declId_117_);
lean_dec(v_arrowTk_116_);
lean_dec(v_pattern_115_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPatternLike___boxed(lean_object* v_simprocPatternTk_147_, lean_object* v_pattern_148_, lean_object* v_arrowTk_149_, lean_object* v_declId_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l_Lean_Fmt_fmtSimprocPatternLike(v_simprocPatternTk_147_, v_pattern_148_, v_arrowTk_149_, v_declId_150_, v_a_151_, v_a_152_);
lean_dec_ref(v_a_151_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttrLike(lean_object* v_simprocTk_154_, lean_object* v_phase_x3f_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_Fmt_fmt(v_simprocTk_154_, v_a_156_, v_a_157_);
if (lean_ptr_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v_a_160_; lean_object* v___x_161_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_a_159_);
v_a_160_ = lean_ctor_get(v___x_158_, 1);
lean_inc(v_a_160_);
lean_dec_ref_known(v___x_158_, 2);
v___x_161_ = l_Lean_Fmt_fmt_x3f(v_phase_x3f_155_, v_a_156_, v_a_160_);
if (lean_ptr_tag(v___x_161_) == 0)
{
lean_object* v_a_162_; lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_175_; 
v_a_162_ = lean_ctor_get(v___x_161_, 0);
v_a_163_ = lean_ctor_get(v___x_161_, 1);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_161_);
if (v_isSharedCheck_175_ == 0)
{
v___x_165_ = v___x_161_;
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_inc(v_a_162_);
lean_dec(v___x_161_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_167_ = lean_unsigned_to_nat(2u);
v___x_168_ = lean_mk_empty_array_with_capacity(v___x_167_);
v___x_169_ = lean_array_push(v___x_168_, v_a_159_);
v___x_170_ = lean_array_push(v___x_169_, v_a_162_);
v___x_171_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_170_);
lean_dec_ref(v___x_170_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_171_);
v___x_173_ = v___x_165_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_a_163_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
else
{
lean_dec(v_a_159_);
return v___x_161_;
}
}
else
{
lean_dec(v_phase_x3f_155_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttrLike___boxed(lean_object* v_simprocTk_176_, lean_object* v_phase_x3f_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_Fmt_fmtSimprocAttrLike(v_simprocTk_176_, v_phase_x3f_177_, v_a_178_, v_a_179_);
lean_dec_ref(v_a_178_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimproc(lean_object* v_x_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v___y_209_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v_lbTk_x3f_214_; lean_object* v_ids_x3f_215_; lean_object* v_rbTk_x3f_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_249_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__5));
lean_inc(v_x_205_);
v___x_250_ = l_Lean_Syntax_isOfKind(v_x_205_, v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; 
lean_dec(v_x_205_);
v___x_251_ = l_Lean_Fmt_Error_partialFormatter;
v___x_252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v_a_207_);
return v___x_252_;
}
else
{
lean_object* v___x_253_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v___y_260_; lean_object* v_phase_x3f_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v_docComment_x3f_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_253_ = lean_unsigned_to_nat(0u);
v___x_299_ = l_Lean_Syntax_getArg(v_x_205_, v___x_253_);
v___x_300_ = l_Lean_Syntax_isNone(v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_299_);
v___x_302_ = l_Lean_Syntax_matchesNull(v___x_299_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; 
lean_dec(v___x_299_);
lean_dec(v_x_205_);
v___x_303_ = l_Lean_Fmt_Error_partialFormatter;
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
lean_ctor_set(v___x_304_, 1, v_a_207_);
return v___x_304_;
}
else
{
lean_object* v_docComment_x3f_305_; lean_object* v___x_306_; uint8_t v___x_307_; 
v_docComment_x3f_305_ = l_Lean_Syntax_getArg(v___x_299_, v___x_253_);
lean_dec(v___x_299_);
v___x_306_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_305_);
v___x_307_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_305_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_309_; 
lean_dec(v_docComment_x3f_305_);
lean_dec(v_x_205_);
v___x_308_ = l_Lean_Fmt_Error_partialFormatter;
v___x_309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v_a_207_);
return v___x_309_;
}
else
{
lean_object* v___x_310_; 
v___x_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_310_, 0, v_docComment_x3f_305_);
v_docComment_x3f_279_ = v___x_310_;
v___y_280_ = v_a_206_;
v___y_281_ = v_a_207_;
goto v___jp_278_;
}
}
}
else
{
lean_object* v___x_311_; 
lean_dec(v___x_299_);
v___x_311_ = lean_box(0);
v_docComment_x3f_279_ = v___x_311_;
v___y_280_ = v_a_206_;
v___y_281_ = v_a_207_;
goto v___jp_278_;
}
v___jp_254_:
{
lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_264_ = lean_unsigned_to_nat(4u);
v___x_265_ = l_Lean_Syntax_getArg(v_x_205_, v___x_264_);
v___x_266_ = l_Lean_Syntax_isNone(v___x_265_);
if (v___x_266_ == 0)
{
uint8_t v___x_267_; 
lean_inc(v___x_265_);
v___x_267_ = l_Lean_Syntax_matchesNull(v___x_265_, v___y_258_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec(v___x_265_);
lean_dec(v_phase_x3f_261_);
lean_dec(v___y_260_);
lean_dec(v___y_259_);
lean_dec(v___y_257_);
lean_dec(v_x_205_);
v___x_268_ = l_Lean_Fmt_Error_partialFormatter;
v___x_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___y_263_);
return v___x_269_;
}
else
{
lean_object* v_lbTk_x3f_270_; lean_object* v___x_271_; lean_object* v_rbTk_x3f_272_; lean_object* v_ids_x3f_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v_lbTk_x3f_270_ = l_Lean_Syntax_getArg(v___x_265_, v___x_253_);
v___x_271_ = l_Lean_Syntax_getArg(v___x_265_, v___y_256_);
v_rbTk_x3f_272_ = l_Lean_Syntax_getArg(v___x_265_, v___y_255_);
lean_dec(v___x_265_);
v_ids_x3f_273_ = l_Lean_Syntax_getArgs(v___x_271_);
lean_dec(v___x_271_);
v___x_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_274_, 0, v_lbTk_x3f_270_);
v___x_275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_275_, 0, v_ids_x3f_273_);
v___x_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_276_, 0, v_rbTk_x3f_272_);
v___y_209_ = v___y_257_;
v___y_210_ = v___y_256_;
v___y_211_ = v___y_259_;
v___y_212_ = v___y_260_;
v___y_213_ = v_phase_x3f_261_;
v_lbTk_x3f_214_ = v___x_274_;
v_ids_x3f_215_ = v___x_275_;
v_rbTk_x3f_216_ = v___x_276_;
v___y_217_ = v___y_262_;
v___y_218_ = v___y_263_;
goto v___jp_208_;
}
}
else
{
lean_object* v___x_277_; 
lean_dec(v___x_265_);
v___x_277_ = lean_box(0);
v___y_209_ = v___y_257_;
v___y_210_ = v___y_256_;
v___y_211_ = v___y_259_;
v___y_212_ = v___y_260_;
v___y_213_ = v_phase_x3f_261_;
v_lbTk_x3f_214_ = v___x_277_;
v_ids_x3f_215_ = v___x_277_;
v_rbTk_x3f_216_ = v___x_277_;
v___y_217_ = v___y_262_;
v___y_218_ = v___y_263_;
goto v___jp_208_;
}
}
v___jp_278_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = l_Lean_Syntax_getArg(v_x_205_, v___x_282_);
v___x_284_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__8));
lean_inc(v___x_283_);
v___x_285_ = l_Lean_Syntax_isOfKind(v___x_283_, v___x_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; lean_object* v___x_287_; 
lean_dec(v___x_283_);
lean_dec(v_docComment_x3f_279_);
lean_dec(v_x_205_);
v___x_286_ = l_Lean_Fmt_Error_partialFormatter;
v___x_287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v___y_281_);
return v___x_287_;
}
else
{
lean_object* v___x_288_; lean_object* v_simprocTk_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_288_ = lean_unsigned_to_nat(2u);
v_simprocTk_289_ = l_Lean_Syntax_getArg(v_x_205_, v___x_288_);
v___x_290_ = lean_unsigned_to_nat(3u);
v___x_291_ = l_Lean_Syntax_getArg(v_x_205_, v___x_290_);
v___x_292_ = l_Lean_Syntax_isNone(v___x_291_);
if (v___x_292_ == 0)
{
uint8_t v___x_293_; 
lean_inc(v___x_291_);
v___x_293_ = l_Lean_Syntax_matchesNull(v___x_291_, v___x_282_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_dec(v___x_291_);
lean_dec(v_simprocTk_289_);
lean_dec(v___x_283_);
lean_dec(v_docComment_x3f_279_);
lean_dec(v_x_205_);
v___x_294_ = l_Lean_Fmt_Error_partialFormatter;
v___x_295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___y_281_);
return v___x_295_;
}
else
{
lean_object* v_phase_x3f_296_; lean_object* v___x_297_; 
v_phase_x3f_296_ = l_Lean_Syntax_getArg(v___x_291_, v___x_253_);
lean_dec(v___x_291_);
v___x_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_297_, 0, v_phase_x3f_296_);
v___y_255_ = v___x_288_;
v___y_256_ = v___x_282_;
v___y_257_ = v_docComment_x3f_279_;
v___y_258_ = v___x_290_;
v___y_259_ = v_simprocTk_289_;
v___y_260_ = v___x_283_;
v_phase_x3f_261_ = v___x_297_;
v___y_262_ = v___y_280_;
v___y_263_ = v___y_281_;
goto v___jp_254_;
}
}
else
{
lean_object* v___x_298_; 
lean_dec(v___x_291_);
v___x_298_ = lean_box(0);
v___y_255_ = v___x_288_;
v___y_256_ = v___x_282_;
v___y_257_ = v_docComment_x3f_279_;
v___y_258_ = v___x_290_;
v___y_259_ = v_simprocTk_289_;
v___y_260_ = v___x_283_;
v_phase_x3f_261_ = v___x_298_;
v___y_262_ = v___y_280_;
v___y_263_ = v___y_281_;
goto v___jp_254_;
}
}
}
}
v___jp_208_:
{
lean_object* v___x_219_; lean_object* v_declId_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_219_ = lean_unsigned_to_nat(5u);
v_declId_220_ = l_Lean_Syntax_getArg(v_x_205_, v___x_219_);
v___x_221_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_220_);
v___x_222_ = l_Lean_Syntax_isOfKind(v_declId_220_, v___x_221_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v_declId_220_);
lean_dec(v_rbTk_x3f_216_);
lean_dec(v_ids_x3f_215_);
lean_dec(v_lbTk_x3f_214_);
lean_dec(v___y_213_);
lean_dec(v___y_212_);
lean_dec(v___y_211_);
lean_dec(v___y_209_);
lean_dec(v_x_205_);
v___x_223_ = l_Lean_Fmt_Error_partialFormatter;
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
lean_ctor_set(v___x_224_, 1, v___y_218_);
return v___x_224_;
}
else
{
lean_object* v___x_225_; lean_object* v_lparenTk_226_; lean_object* v___x_227_; lean_object* v_trigger_228_; lean_object* v___x_229_; lean_object* v_rparenTk_230_; lean_object* v___x_231_; lean_object* v_colonEqTk_232_; lean_object* v___x_233_; lean_object* v_body_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_225_ = lean_unsigned_to_nat(6u);
v_lparenTk_226_ = l_Lean_Syntax_getArg(v_x_205_, v___x_225_);
v___x_227_ = lean_unsigned_to_nat(7u);
v_trigger_228_ = l_Lean_Syntax_getArg(v_x_205_, v___x_227_);
v___x_229_ = lean_unsigned_to_nat(8u);
v_rparenTk_230_ = l_Lean_Syntax_getArg(v_x_205_, v___x_229_);
v___x_231_ = lean_unsigned_to_nat(9u);
v_colonEqTk_232_ = l_Lean_Syntax_getArg(v_x_205_, v___x_231_);
v___x_233_ = lean_unsigned_to_nat(10u);
v_body_234_ = l_Lean_Syntax_getArg(v_x_205_, v___x_233_);
lean_dec(v_x_205_);
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v___y_212_);
v___x_236_ = lean_mk_empty_array_with_capacity(v___y_210_);
v___x_237_ = lean_array_push(v___x_236_, v___x_235_);
if (!lean_is_scalar(v___y_213_))
{
lean_object* v_val_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_248_; 
v_val_240_ = lean_ctor_get(v___y_213_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___y_213_);
if (v_isSharedCheck_248_ == 0)
{
v___x_242_ = v___y_213_;
v_isShared_243_ = v_isSharedCheck_248_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_val_240_);
lean_dec(v___y_213_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_248_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_245_; 
if (v_isShared_243_ == 0)
{
v___x_245_ = v___x_242_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_val_240_);
v___x_245_ = v_reuseFailAlloc_247_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_Fmt_fmtSimprocLike(v___y_209_, v___x_237_, v___y_211_, v___x_245_, v_lbTk_x3f_214_, v_ids_x3f_215_, v_rbTk_x3f_216_, v_declId_220_, v_lparenTk_226_, v_trigger_228_, v_rparenTk_230_, v_colonEqTk_232_, v_body_234_, v___y_217_, v___y_218_);
lean_dec_ref(v___x_237_);
return v___x_246_;
}
}
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_box(0);
v___x_239_ = l_Lean_Fmt_fmtSimprocLike(v___y_209_, v___x_237_, v___y_211_, v___x_238_, v_lbTk_x3f_214_, v_ids_x3f_215_, v_rbTk_x3f_216_, v_declId_220_, v_lparenTk_226_, v_trigger_228_, v_rparenTk_230_, v_colonEqTk_232_, v_body_234_, v___y_217_, v___y_218_);
lean_dec_ref(v___x_237_);
return v___x_239_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimproc___boxed(lean_object* v_x_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Lean_Fmt_fmtSimproc(v_x_312_, v_a_313_, v_a_314_);
lean_dec_ref(v_a_313_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1(){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_323_ = l_Lean_Fmt_fmtAttribute;
v___x_324_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__5));
v___x_325_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___closed__2));
v___x_326_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_323_, v___x_324_, v___x_325_, v___x_326_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___boxed(lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1();
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimproc(lean_object* v_x_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v_lbTk_x3f_345_; lean_object* v_ids_x3f_346_; lean_object* v_rbTk_x3f_347_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_380_ = ((lean_object*)(l_Lean_Fmt_fmtDSimproc___closed__1));
lean_inc(v_x_336_);
v___x_381_ = l_Lean_Syntax_isOfKind(v_x_336_, v___x_380_);
if (v___x_381_ == 0)
{
lean_object* v___x_382_; lean_object* v___x_383_; 
lean_dec(v_x_336_);
v___x_382_ = l_Lean_Fmt_Error_partialFormatter;
v___x_383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v_a_338_);
return v___x_383_;
}
else
{
lean_object* v___x_384_; lean_object* v___y_386_; lean_object* v___y_387_; lean_object* v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v_phase_x3f_392_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v_docComment_x3f_410_; lean_object* v___y_411_; lean_object* v___y_412_; lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_430_ = l_Lean_Syntax_getArg(v_x_336_, v___x_384_);
v___x_431_ = l_Lean_Syntax_isNone(v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_430_);
v___x_433_ = l_Lean_Syntax_matchesNull(v___x_430_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; 
lean_dec(v___x_430_);
lean_dec(v_x_336_);
v___x_434_ = l_Lean_Fmt_Error_partialFormatter;
v___x_435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v_a_338_);
return v___x_435_;
}
else
{
lean_object* v_docComment_x3f_436_; lean_object* v___x_437_; uint8_t v___x_438_; 
v_docComment_x3f_436_ = l_Lean_Syntax_getArg(v___x_430_, v___x_384_);
lean_dec(v___x_430_);
v___x_437_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_436_);
v___x_438_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_436_, v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_dec(v_docComment_x3f_436_);
lean_dec(v_x_336_);
v___x_439_ = l_Lean_Fmt_Error_partialFormatter;
v___x_440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v_a_338_);
return v___x_440_;
}
else
{
lean_object* v___x_441_; 
v___x_441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_441_, 0, v_docComment_x3f_436_);
v_docComment_x3f_410_ = v___x_441_;
v___y_411_ = v_a_337_;
v___y_412_ = v_a_338_;
goto v___jp_409_;
}
}
}
else
{
lean_object* v___x_442_; 
lean_dec(v___x_430_);
v___x_442_ = lean_box(0);
v_docComment_x3f_410_ = v___x_442_;
v___y_411_ = v_a_337_;
v___y_412_ = v_a_338_;
goto v___jp_409_;
}
v___jp_385_:
{
lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_395_ = lean_unsigned_to_nat(4u);
v___x_396_ = l_Lean_Syntax_getArg(v_x_336_, v___x_395_);
v___x_397_ = l_Lean_Syntax_isNone(v___x_396_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; 
lean_inc(v___x_396_);
v___x_398_ = l_Lean_Syntax_matchesNull(v___x_396_, v___y_386_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; lean_object* v___x_400_; 
lean_dec(v___x_396_);
lean_dec(v_phase_x3f_392_);
lean_dec(v___y_391_);
lean_dec(v___y_389_);
lean_dec(v___y_388_);
lean_dec(v_x_336_);
v___x_399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v___y_394_);
return v___x_400_;
}
else
{
lean_object* v_lbTk_x3f_401_; lean_object* v___x_402_; lean_object* v_rbTk_x3f_403_; lean_object* v_ids_x3f_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_lbTk_x3f_401_ = l_Lean_Syntax_getArg(v___x_396_, v___x_384_);
v___x_402_ = l_Lean_Syntax_getArg(v___x_396_, v___y_390_);
v_rbTk_x3f_403_ = l_Lean_Syntax_getArg(v___x_396_, v___y_387_);
lean_dec(v___x_396_);
v_ids_x3f_404_ = l_Lean_Syntax_getArgs(v___x_402_);
lean_dec(v___x_402_);
v___x_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_405_, 0, v_lbTk_x3f_401_);
v___x_406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_406_, 0, v_ids_x3f_404_);
v___x_407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_407_, 0, v_rbTk_x3f_403_);
v___y_340_ = v_phase_x3f_392_;
v___y_341_ = v___y_388_;
v___y_342_ = v___y_389_;
v___y_343_ = v___y_390_;
v___y_344_ = v___y_391_;
v_lbTk_x3f_345_ = v___x_405_;
v_ids_x3f_346_ = v___x_406_;
v_rbTk_x3f_347_ = v___x_407_;
v___y_348_ = v___y_393_;
v___y_349_ = v___y_394_;
goto v___jp_339_;
}
}
else
{
lean_object* v___x_408_; 
lean_dec(v___x_396_);
v___x_408_ = lean_box(0);
v___y_340_ = v_phase_x3f_392_;
v___y_341_ = v___y_388_;
v___y_342_ = v___y_389_;
v___y_343_ = v___y_390_;
v___y_344_ = v___y_391_;
v_lbTk_x3f_345_ = v___x_408_;
v_ids_x3f_346_ = v___x_408_;
v_rbTk_x3f_347_ = v___x_408_;
v___y_348_ = v___y_393_;
v___y_349_ = v___y_394_;
goto v___jp_339_;
}
}
v___jp_409_:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; uint8_t v___x_416_; 
v___x_413_ = lean_unsigned_to_nat(1u);
v___x_414_ = l_Lean_Syntax_getArg(v_x_336_, v___x_413_);
v___x_415_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__8));
lean_inc(v___x_414_);
v___x_416_ = l_Lean_Syntax_isOfKind(v___x_414_, v___x_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_418_; 
lean_dec(v___x_414_);
lean_dec(v_docComment_x3f_410_);
lean_dec(v_x_336_);
v___x_417_ = l_Lean_Fmt_Error_partialFormatter;
v___x_418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
lean_ctor_set(v___x_418_, 1, v___y_412_);
return v___x_418_;
}
else
{
lean_object* v___x_419_; lean_object* v_dsimprocTk_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_419_ = lean_unsigned_to_nat(2u);
v_dsimprocTk_420_ = l_Lean_Syntax_getArg(v_x_336_, v___x_419_);
v___x_421_ = lean_unsigned_to_nat(3u);
v___x_422_ = l_Lean_Syntax_getArg(v_x_336_, v___x_421_);
v___x_423_ = l_Lean_Syntax_isNone(v___x_422_);
if (v___x_423_ == 0)
{
uint8_t v___x_424_; 
lean_inc(v___x_422_);
v___x_424_ = l_Lean_Syntax_matchesNull(v___x_422_, v___x_413_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___x_426_; 
lean_dec(v___x_422_);
lean_dec(v_dsimprocTk_420_);
lean_dec(v___x_414_);
lean_dec(v_docComment_x3f_410_);
lean_dec(v_x_336_);
v___x_425_ = l_Lean_Fmt_Error_partialFormatter;
v___x_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_ctor_set(v___x_426_, 1, v___y_412_);
return v___x_426_;
}
else
{
lean_object* v_phase_x3f_427_; lean_object* v___x_428_; 
v_phase_x3f_427_ = l_Lean_Syntax_getArg(v___x_422_, v___x_384_);
lean_dec(v___x_422_);
v___x_428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_428_, 0, v_phase_x3f_427_);
v___y_386_ = v___x_421_;
v___y_387_ = v___x_419_;
v___y_388_ = v___x_414_;
v___y_389_ = v_dsimprocTk_420_;
v___y_390_ = v___x_413_;
v___y_391_ = v_docComment_x3f_410_;
v_phase_x3f_392_ = v___x_428_;
v___y_393_ = v___y_411_;
v___y_394_ = v___y_412_;
goto v___jp_385_;
}
}
else
{
lean_object* v___x_429_; 
lean_dec(v___x_422_);
v___x_429_ = lean_box(0);
v___y_386_ = v___x_421_;
v___y_387_ = v___x_419_;
v___y_388_ = v___x_414_;
v___y_389_ = v_dsimprocTk_420_;
v___y_390_ = v___x_413_;
v___y_391_ = v_docComment_x3f_410_;
v_phase_x3f_392_ = v___x_429_;
v___y_393_ = v___y_411_;
v___y_394_ = v___y_412_;
goto v___jp_385_;
}
}
}
}
v___jp_339_:
{
lean_object* v___x_350_; lean_object* v_declId_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_350_ = lean_unsigned_to_nat(5u);
v_declId_351_ = l_Lean_Syntax_getArg(v_x_336_, v___x_350_);
v___x_352_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_351_);
v___x_353_ = l_Lean_Syntax_isOfKind(v_declId_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; 
lean_dec(v_declId_351_);
lean_dec(v_rbTk_x3f_347_);
lean_dec(v_ids_x3f_346_);
lean_dec(v_lbTk_x3f_345_);
lean_dec(v___y_344_);
lean_dec(v___y_342_);
lean_dec(v___y_341_);
lean_dec(v___y_340_);
lean_dec(v_x_336_);
v___x_354_ = l_Lean_Fmt_Error_partialFormatter;
v___x_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___y_349_);
return v___x_355_;
}
else
{
lean_object* v___x_356_; lean_object* v_lparenTk_357_; lean_object* v___x_358_; lean_object* v_trigger_359_; lean_object* v___x_360_; lean_object* v_rparenTk_361_; lean_object* v___x_362_; lean_object* v_colonEqTk_363_; lean_object* v___x_364_; lean_object* v_body_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_356_ = lean_unsigned_to_nat(6u);
v_lparenTk_357_ = l_Lean_Syntax_getArg(v_x_336_, v___x_356_);
v___x_358_ = lean_unsigned_to_nat(7u);
v_trigger_359_ = l_Lean_Syntax_getArg(v_x_336_, v___x_358_);
v___x_360_ = lean_unsigned_to_nat(8u);
v_rparenTk_361_ = l_Lean_Syntax_getArg(v_x_336_, v___x_360_);
v___x_362_ = lean_unsigned_to_nat(9u);
v_colonEqTk_363_ = l_Lean_Syntax_getArg(v_x_336_, v___x_362_);
v___x_364_ = lean_unsigned_to_nat(10u);
v_body_365_ = l_Lean_Syntax_getArg(v_x_336_, v___x_364_);
lean_dec(v_x_336_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v___y_341_);
v___x_367_ = lean_mk_empty_array_with_capacity(v___y_343_);
v___x_368_ = lean_array_push(v___x_367_, v___x_366_);
if (!lean_is_scalar(v___y_340_))
{
lean_object* v_val_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_379_; 
v_val_371_ = lean_ctor_get(v___y_340_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___y_340_);
if (v_isSharedCheck_379_ == 0)
{
v___x_373_ = v___y_340_;
v_isShared_374_ = v_isSharedCheck_379_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_val_371_);
lean_dec(v___y_340_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_379_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_376_; 
if (v_isShared_374_ == 0)
{
v___x_376_ = v___x_373_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_val_371_);
v___x_376_ = v_reuseFailAlloc_378_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v___x_377_; 
v___x_377_ = l_Lean_Fmt_fmtSimprocLike(v___y_344_, v___x_368_, v___y_342_, v___x_376_, v_lbTk_x3f_345_, v_ids_x3f_346_, v_rbTk_x3f_347_, v_declId_351_, v_lparenTk_357_, v_trigger_359_, v_rparenTk_361_, v_colonEqTk_363_, v_body_365_, v___y_348_, v___y_349_);
lean_dec_ref(v___x_368_);
return v___x_377_;
}
}
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_369_ = lean_box(0);
v___x_370_ = l_Lean_Fmt_fmtSimprocLike(v___y_344_, v___x_368_, v___y_342_, v___x_369_, v_lbTk_x3f_345_, v_ids_x3f_346_, v_rbTk_x3f_347_, v_declId_351_, v_lparenTk_357_, v_trigger_359_, v_rparenTk_361_, v_colonEqTk_363_, v_body_365_, v___y_348_, v___y_349_);
lean_dec_ref(v___x_368_);
return v___x_370_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimproc___boxed(lean_object* v_x_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Lean_Fmt_fmtDSimproc(v_x_443_, v_a_444_, v_a_445_);
lean_dec_ref(v_a_444_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1(){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_453_ = l_Lean_Fmt_fmtAttribute;
v___x_454_ = ((lean_object*)(l_Lean_Fmt_fmtDSimproc___closed__1));
v___x_455_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___closed__1));
v___x_456_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_453_, v___x_454_, v___x_455_, v___x_456_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___boxed(lean_object* v_a_459_){
_start:
{
lean_object* v_res_460_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1();
v_res_460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_460_, 0, _res.v0);
}
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocDecl(lean_object* v_x_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_docComment_x3f_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_496_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__2));
lean_inc(v_x_468_);
v___x_497_ = l_Lean_Syntax_isOfKind(v_x_468_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; lean_object* v___x_499_; 
lean_dec(v_x_468_);
v___x_498_ = l_Lean_Fmt_Error_partialFormatter;
v___x_499_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_498_);
lean_ctor_set(v___x_499_, 1, v_a_470_);
return v___x_499_;
}
else
{
lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_500_ = lean_unsigned_to_nat(0u);
v___x_501_ = l_Lean_Syntax_getArg(v_x_468_, v___x_500_);
v___x_502_ = l_Lean_Syntax_isNone(v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_501_);
v___x_504_ = l_Lean_Syntax_matchesNull(v___x_501_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
lean_dec(v___x_501_);
lean_dec(v_x_468_);
v___x_505_ = l_Lean_Fmt_Error_partialFormatter;
v___x_506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
lean_ctor_set(v___x_506_, 1, v_a_470_);
return v___x_506_;
}
else
{
lean_object* v_docComment_x3f_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v_docComment_x3f_507_ = l_Lean_Syntax_getArg(v___x_501_, v___x_500_);
lean_dec(v___x_501_);
v___x_508_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_507_);
v___x_509_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; lean_object* v___x_511_; 
lean_dec(v_docComment_x3f_507_);
lean_dec(v_x_468_);
v___x_510_ = l_Lean_Fmt_Error_partialFormatter;
v___x_511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
lean_ctor_set(v___x_511_, 1, v_a_470_);
return v___x_511_;
}
else
{
lean_object* v___x_512_; 
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v_docComment_x3f_507_);
v_docComment_x3f_472_ = v___x_512_;
v___y_473_ = v_a_469_;
v___y_474_ = v_a_470_;
goto v___jp_471_;
}
}
}
else
{
lean_object* v___x_513_; 
lean_dec(v___x_501_);
v___x_513_ = lean_box(0);
v_docComment_x3f_472_ = v___x_513_;
v___y_473_ = v_a_469_;
v___y_474_ = v_a_470_;
goto v___jp_471_;
}
}
v___jp_471_:
{
lean_object* v___x_475_; lean_object* v_declId_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_475_ = lean_unsigned_to_nat(2u);
v_declId_476_ = l_Lean_Syntax_getArg(v_x_468_, v___x_475_);
v___x_477_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_476_);
v___x_478_ = l_Lean_Syntax_isOfKind(v_declId_476_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; lean_object* v___x_480_; 
lean_dec(v_declId_476_);
lean_dec(v_docComment_x3f_472_);
lean_dec(v_x_468_);
v___x_479_ = l_Lean_Fmt_Error_partialFormatter;
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v___y_474_);
return v___x_480_;
}
else
{
lean_object* v___x_481_; lean_object* v_simprocDeclTk_482_; lean_object* v___x_483_; lean_object* v_lparenTk_484_; lean_object* v___x_485_; lean_object* v_trigger_486_; lean_object* v___x_487_; lean_object* v_rparenTk_488_; lean_object* v___x_489_; lean_object* v_colonEqTk_490_; lean_object* v___x_491_; lean_object* v_body_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_481_ = lean_unsigned_to_nat(1u);
v_simprocDeclTk_482_ = l_Lean_Syntax_getArg(v_x_468_, v___x_481_);
v___x_483_ = lean_unsigned_to_nat(3u);
v_lparenTk_484_ = l_Lean_Syntax_getArg(v_x_468_, v___x_483_);
v___x_485_ = lean_unsigned_to_nat(4u);
v_trigger_486_ = l_Lean_Syntax_getArg(v_x_468_, v___x_485_);
v___x_487_ = lean_unsigned_to_nat(5u);
v_rparenTk_488_ = l_Lean_Syntax_getArg(v_x_468_, v___x_487_);
v___x_489_ = lean_unsigned_to_nat(6u);
v_colonEqTk_490_ = l_Lean_Syntax_getArg(v_x_468_, v___x_489_);
v___x_491_ = lean_unsigned_to_nat(7u);
v_body_492_ = l_Lean_Syntax_getArg(v_x_468_, v___x_491_);
lean_dec(v_x_468_);
v___x_493_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__0));
v___x_494_ = lean_box(0);
v___x_495_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_472_, v___x_493_, v_simprocDeclTk_482_, v___x_494_, v___x_494_, v___x_494_, v___x_494_, v_declId_476_, v_lparenTk_484_, v_trigger_486_, v_rparenTk_488_, v_colonEqTk_490_, v_body_492_, v___y_473_, v___y_474_);
return v___x_495_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocDecl___boxed(lean_object* v_x_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Lean_Fmt_fmtSimprocDecl(v_x_514_, v_a_515_, v_a_516_);
lean_dec_ref(v_a_515_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1(){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_524_ = l_Lean_Fmt_fmtAttribute;
v___x_525_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__2));
v___x_526_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___closed__1));
v___x_527_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_524_, v___x_525_, v___x_526_, v___x_527_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___boxed(lean_object* v_a_530_){
_start:
{
lean_object* v_res_531_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1();
v_res_531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_531_, 0, _res.v0);
}
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimprocDecl(lean_object* v_x_537_, lean_object* v_a_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_docComment_x3f_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_565_ = ((lean_object*)(l_Lean_Fmt_fmtDSimprocDecl___closed__1));
lean_inc(v_x_537_);
v___x_566_ = l_Lean_Syntax_isOfKind(v_x_537_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_dec(v_x_537_);
v___x_567_ = l_Lean_Fmt_Error_partialFormatter;
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v_a_539_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_569_ = lean_unsigned_to_nat(0u);
v___x_570_ = l_Lean_Syntax_getArg(v_x_537_, v___x_569_);
v___x_571_ = l_Lean_Syntax_isNone(v___x_570_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; uint8_t v___x_573_; 
v___x_572_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_570_);
v___x_573_ = l_Lean_Syntax_matchesNull(v___x_570_, v___x_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_dec(v___x_570_);
lean_dec(v_x_537_);
v___x_574_ = l_Lean_Fmt_Error_partialFormatter;
v___x_575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_574_);
lean_ctor_set(v___x_575_, 1, v_a_539_);
return v___x_575_;
}
else
{
lean_object* v_docComment_x3f_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v_docComment_x3f_576_ = l_Lean_Syntax_getArg(v___x_570_, v___x_569_);
lean_dec(v___x_570_);
v___x_577_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_576_);
v___x_578_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_576_, v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec(v_docComment_x3f_576_);
lean_dec(v_x_537_);
v___x_579_ = l_Lean_Fmt_Error_partialFormatter;
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v_a_539_);
return v___x_580_;
}
else
{
lean_object* v___x_581_; 
v___x_581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_581_, 0, v_docComment_x3f_576_);
v_docComment_x3f_541_ = v___x_581_;
v___y_542_ = v_a_538_;
v___y_543_ = v_a_539_;
goto v___jp_540_;
}
}
}
else
{
lean_object* v___x_582_; 
lean_dec(v___x_570_);
v___x_582_ = lean_box(0);
v_docComment_x3f_541_ = v___x_582_;
v___y_542_ = v_a_538_;
v___y_543_ = v_a_539_;
goto v___jp_540_;
}
}
v___jp_540_:
{
lean_object* v___x_544_; lean_object* v_declId_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_544_ = lean_unsigned_to_nat(2u);
v_declId_545_ = l_Lean_Syntax_getArg(v_x_537_, v___x_544_);
v___x_546_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_545_);
v___x_547_ = l_Lean_Syntax_isOfKind(v_declId_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; lean_object* v___x_549_; 
lean_dec(v_declId_545_);
lean_dec(v_docComment_x3f_541_);
lean_dec(v_x_537_);
v___x_548_ = l_Lean_Fmt_Error_partialFormatter;
v___x_549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
lean_ctor_set(v___x_549_, 1, v___y_543_);
return v___x_549_;
}
else
{
lean_object* v___x_550_; lean_object* v_dsimprocDeclTk_551_; lean_object* v___x_552_; lean_object* v_lparenTk_553_; lean_object* v___x_554_; lean_object* v_trigger_555_; lean_object* v___x_556_; lean_object* v_rparenTk_557_; lean_object* v___x_558_; lean_object* v_colonEqTk_559_; lean_object* v___x_560_; lean_object* v_body_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_550_ = lean_unsigned_to_nat(1u);
v_dsimprocDeclTk_551_ = l_Lean_Syntax_getArg(v_x_537_, v___x_550_);
v___x_552_ = lean_unsigned_to_nat(3u);
v_lparenTk_553_ = l_Lean_Syntax_getArg(v_x_537_, v___x_552_);
v___x_554_ = lean_unsigned_to_nat(4u);
v_trigger_555_ = l_Lean_Syntax_getArg(v_x_537_, v___x_554_);
v___x_556_ = lean_unsigned_to_nat(5u);
v_rparenTk_557_ = l_Lean_Syntax_getArg(v_x_537_, v___x_556_);
v___x_558_ = lean_unsigned_to_nat(6u);
v_colonEqTk_559_ = l_Lean_Syntax_getArg(v_x_537_, v___x_558_);
v___x_560_ = lean_unsigned_to_nat(7u);
v_body_561_ = l_Lean_Syntax_getArg(v_x_537_, v___x_560_);
lean_dec(v_x_537_);
v___x_562_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__0));
v___x_563_ = lean_box(0);
v___x_564_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_541_, v___x_562_, v_dsimprocDeclTk_551_, v___x_563_, v___x_563_, v___x_563_, v___x_563_, v_declId_545_, v_lparenTk_553_, v_trigger_555_, v_rparenTk_557_, v_colonEqTk_559_, v_body_561_, v___y_542_, v___y_543_);
return v___x_564_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimprocDecl___boxed(lean_object* v_x_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Lean_Fmt_fmtDSimprocDecl(v_x_583_, v_a_584_, v_a_585_);
lean_dec_ref(v_a_584_);
return v_res_586_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1(){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_593_ = l_Lean_Fmt_fmtAttribute;
v___x_594_ = ((lean_object*)(l_Lean_Fmt_fmtDSimprocDecl___closed__1));
v___x_595_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___closed__1));
v___x_596_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_593_, v___x_594_, v___x_595_, v___x_596_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___boxed(lean_object* v_a_599_){
_start:
{
lean_object* v_res_600_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1();
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimproc(lean_object* v_x_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v_lbTk_x3f_615_; lean_object* v_ids_x3f_616_; lean_object* v_rbTk_x3f_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimproc___closed__1));
lean_inc(v_x_606_);
v___x_651_ = l_Lean_Syntax_isOfKind(v_x_606_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; 
lean_dec(v_x_606_);
v___x_652_ = l_Lean_Fmt_Error_partialFormatter;
v___x_653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
lean_ctor_set(v___x_653_, 1, v_a_608_);
return v___x_653_;
}
else
{
lean_object* v___x_654_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v_phase_x3f_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v_docComment_x3f_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_700_ = l_Lean_Syntax_getArg(v_x_606_, v___x_654_);
v___x_701_ = l_Lean_Syntax_isNone(v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_702_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_700_);
v___x_703_ = l_Lean_Syntax_matchesNull(v___x_700_, v___x_702_);
if (v___x_703_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_705_; 
lean_dec(v___x_700_);
lean_dec(v_x_606_);
v___x_704_ = l_Lean_Fmt_Error_partialFormatter;
v___x_705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_704_);
lean_ctor_set(v___x_705_, 1, v_a_608_);
return v___x_705_;
}
else
{
lean_object* v_docComment_x3f_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v_docComment_x3f_706_ = l_Lean_Syntax_getArg(v___x_700_, v___x_654_);
lean_dec(v___x_700_);
v___x_707_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_706_);
v___x_708_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_706_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; 
lean_dec(v_docComment_x3f_706_);
lean_dec(v_x_606_);
v___x_709_ = l_Lean_Fmt_Error_partialFormatter;
v___x_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
lean_ctor_set(v___x_710_, 1, v_a_608_);
return v___x_710_;
}
else
{
lean_object* v___x_711_; 
v___x_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_711_, 0, v_docComment_x3f_706_);
v_docComment_x3f_680_ = v___x_711_;
v___y_681_ = v_a_607_;
v___y_682_ = v_a_608_;
goto v___jp_679_;
}
}
}
else
{
lean_object* v___x_712_; 
lean_dec(v___x_700_);
v___x_712_ = lean_box(0);
v_docComment_x3f_680_ = v___x_712_;
v___y_681_ = v_a_607_;
v___y_682_ = v_a_608_;
goto v___jp_679_;
}
v___jp_655_:
{
lean_object* v___x_665_; lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_665_ = lean_unsigned_to_nat(4u);
v___x_666_ = l_Lean_Syntax_getArg(v_x_606_, v___x_665_);
v___x_667_ = l_Lean_Syntax_isNone(v___x_666_);
if (v___x_667_ == 0)
{
uint8_t v___x_668_; 
lean_inc(v___x_666_);
v___x_668_ = l_Lean_Syntax_matchesNull(v___x_666_, v___y_659_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_670_; 
lean_dec(v___x_666_);
lean_dec(v_phase_x3f_662_);
lean_dec(v___y_661_);
lean_dec(v___y_660_);
lean_dec(v___y_658_);
lean_dec(v_x_606_);
v___x_669_ = l_Lean_Fmt_Error_partialFormatter;
v___x_670_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
lean_ctor_set(v___x_670_, 1, v___y_664_);
return v___x_670_;
}
else
{
lean_object* v_lbTk_x3f_671_; lean_object* v___x_672_; lean_object* v_rbTk_x3f_673_; lean_object* v_ids_x3f_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_lbTk_x3f_671_ = l_Lean_Syntax_getArg(v___x_666_, v___x_654_);
v___x_672_ = l_Lean_Syntax_getArg(v___x_666_, v___y_656_);
v_rbTk_x3f_673_ = l_Lean_Syntax_getArg(v___x_666_, v___y_657_);
lean_dec(v___x_666_);
v_ids_x3f_674_ = l_Lean_Syntax_getArgs(v___x_672_);
lean_dec(v___x_672_);
v___x_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_675_, 0, v_lbTk_x3f_671_);
v___x_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_676_, 0, v_ids_x3f_674_);
v___x_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_677_, 0, v_rbTk_x3f_673_);
v___y_610_ = v___y_656_;
v___y_611_ = v_phase_x3f_662_;
v___y_612_ = v___y_658_;
v___y_613_ = v___y_660_;
v___y_614_ = v___y_661_;
v_lbTk_x3f_615_ = v___x_675_;
v_ids_x3f_616_ = v___x_676_;
v_rbTk_x3f_617_ = v___x_677_;
v___y_618_ = v___y_663_;
v___y_619_ = v___y_664_;
goto v___jp_609_;
}
}
else
{
lean_object* v___x_678_; 
lean_dec(v___x_666_);
v___x_678_ = lean_box(0);
v___y_610_ = v___y_656_;
v___y_611_ = v_phase_x3f_662_;
v___y_612_ = v___y_658_;
v___y_613_ = v___y_660_;
v___y_614_ = v___y_661_;
v_lbTk_x3f_615_ = v___x_678_;
v_ids_x3f_616_ = v___x_678_;
v_rbTk_x3f_617_ = v___x_678_;
v___y_618_ = v___y_663_;
v___y_619_ = v___y_664_;
goto v___jp_609_;
}
}
v___jp_679_:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_683_ = lean_unsigned_to_nat(1u);
v___x_684_ = l_Lean_Syntax_getArg(v_x_606_, v___x_683_);
v___x_685_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__8));
lean_inc(v___x_684_);
v___x_686_ = l_Lean_Syntax_isOfKind(v___x_684_, v___x_685_);
if (v___x_686_ == 0)
{
lean_object* v___x_687_; lean_object* v___x_688_; 
lean_dec(v___x_684_);
lean_dec(v_docComment_x3f_680_);
lean_dec(v_x_606_);
v___x_687_ = l_Lean_Fmt_Error_partialFormatter;
v___x_688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_688_, 0, v___x_687_);
lean_ctor_set(v___x_688_, 1, v___y_682_);
return v___x_688_;
}
else
{
lean_object* v___x_689_; lean_object* v_builtinSimprocTk_690_; lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_689_ = lean_unsigned_to_nat(2u);
v_builtinSimprocTk_690_ = l_Lean_Syntax_getArg(v_x_606_, v___x_689_);
v___x_691_ = lean_unsigned_to_nat(3u);
v___x_692_ = l_Lean_Syntax_getArg(v_x_606_, v___x_691_);
v___x_693_ = l_Lean_Syntax_isNone(v___x_692_);
if (v___x_693_ == 0)
{
uint8_t v___x_694_; 
lean_inc(v___x_692_);
v___x_694_ = l_Lean_Syntax_matchesNull(v___x_692_, v___x_683_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; 
lean_dec(v___x_692_);
lean_dec(v_builtinSimprocTk_690_);
lean_dec(v___x_684_);
lean_dec(v_docComment_x3f_680_);
lean_dec(v_x_606_);
v___x_695_ = l_Lean_Fmt_Error_partialFormatter;
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___y_682_);
return v___x_696_;
}
else
{
lean_object* v_phase_x3f_697_; lean_object* v___x_698_; 
v_phase_x3f_697_ = l_Lean_Syntax_getArg(v___x_692_, v___x_654_);
lean_dec(v___x_692_);
v___x_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_698_, 0, v_phase_x3f_697_);
v___y_656_ = v___x_683_;
v___y_657_ = v___x_689_;
v___y_658_ = v_builtinSimprocTk_690_;
v___y_659_ = v___x_691_;
v___y_660_ = v_docComment_x3f_680_;
v___y_661_ = v___x_684_;
v_phase_x3f_662_ = v___x_698_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_682_;
goto v___jp_655_;
}
}
else
{
lean_object* v___x_699_; 
lean_dec(v___x_692_);
v___x_699_ = lean_box(0);
v___y_656_ = v___x_683_;
v___y_657_ = v___x_689_;
v___y_658_ = v_builtinSimprocTk_690_;
v___y_659_ = v___x_691_;
v___y_660_ = v_docComment_x3f_680_;
v___y_661_ = v___x_684_;
v_phase_x3f_662_ = v___x_699_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_682_;
goto v___jp_655_;
}
}
}
}
v___jp_609_:
{
lean_object* v___x_620_; lean_object* v_declId_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_620_ = lean_unsigned_to_nat(5u);
v_declId_621_ = l_Lean_Syntax_getArg(v_x_606_, v___x_620_);
v___x_622_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_621_);
v___x_623_ = l_Lean_Syntax_isOfKind(v_declId_621_, v___x_622_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_625_; 
lean_dec(v_declId_621_);
lean_dec(v_rbTk_x3f_617_);
lean_dec(v_ids_x3f_616_);
lean_dec(v_lbTk_x3f_615_);
lean_dec(v___y_614_);
lean_dec(v___y_613_);
lean_dec(v___y_612_);
lean_dec(v___y_611_);
lean_dec(v_x_606_);
v___x_624_ = l_Lean_Fmt_Error_partialFormatter;
v___x_625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v___y_619_);
return v___x_625_;
}
else
{
lean_object* v___x_626_; lean_object* v_lparenTk_627_; lean_object* v___x_628_; lean_object* v_trigger_629_; lean_object* v___x_630_; lean_object* v_rparenTk_631_; lean_object* v___x_632_; lean_object* v_colonEqTk_633_; lean_object* v___x_634_; lean_object* v_body_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_626_ = lean_unsigned_to_nat(6u);
v_lparenTk_627_ = l_Lean_Syntax_getArg(v_x_606_, v___x_626_);
v___x_628_ = lean_unsigned_to_nat(7u);
v_trigger_629_ = l_Lean_Syntax_getArg(v_x_606_, v___x_628_);
v___x_630_ = lean_unsigned_to_nat(8u);
v_rparenTk_631_ = l_Lean_Syntax_getArg(v_x_606_, v___x_630_);
v___x_632_ = lean_unsigned_to_nat(9u);
v_colonEqTk_633_ = l_Lean_Syntax_getArg(v_x_606_, v___x_632_);
v___x_634_ = lean_unsigned_to_nat(10u);
v_body_635_ = l_Lean_Syntax_getArg(v_x_606_, v___x_634_);
lean_dec(v_x_606_);
v___x_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_636_, 0, v___y_614_);
v___x_637_ = lean_mk_empty_array_with_capacity(v___y_610_);
v___x_638_ = lean_array_push(v___x_637_, v___x_636_);
if (!lean_is_scalar(v___y_611_))
{
lean_object* v_val_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_649_; 
v_val_641_ = lean_ctor_get(v___y_611_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___y_611_);
if (v_isSharedCheck_649_ == 0)
{
v___x_643_ = v___y_611_;
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_val_641_);
lean_dec(v___y_611_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_646_; 
if (v_isShared_644_ == 0)
{
v___x_646_ = v___x_643_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_val_641_);
v___x_646_ = v_reuseFailAlloc_648_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_647_; 
v___x_647_ = l_Lean_Fmt_fmtSimprocLike(v___y_613_, v___x_638_, v___y_612_, v___x_646_, v_lbTk_x3f_615_, v_ids_x3f_616_, v_rbTk_x3f_617_, v_declId_621_, v_lparenTk_627_, v_trigger_629_, v_rparenTk_631_, v_colonEqTk_633_, v_body_635_, v___y_618_, v___y_619_);
lean_dec_ref(v___x_638_);
return v___x_647_;
}
}
}
else
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = lean_box(0);
v___x_640_ = l_Lean_Fmt_fmtSimprocLike(v___y_613_, v___x_638_, v___y_612_, v___x_639_, v_lbTk_x3f_615_, v_ids_x3f_616_, v_rbTk_x3f_617_, v_declId_621_, v_lparenTk_627_, v_trigger_629_, v_rparenTk_631_, v_colonEqTk_633_, v_body_635_, v___y_618_, v___y_619_);
lean_dec_ref(v___x_638_);
return v___x_640_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimproc___boxed(lean_object* v_x_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_Fmt_fmtBuiltinSimproc(v_x_713_, v_a_714_, v_a_715_);
lean_dec_ref(v_a_714_);
return v_res_716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1(){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_723_ = l_Lean_Fmt_fmtAttribute;
v___x_724_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimproc___closed__1));
v___x_725_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___closed__1));
v___x_726_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_723_, v___x_724_, v___x_725_, v___x_726_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___boxed(lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1();
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimproc(lean_object* v_x_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v_lbTk_x3f_745_; lean_object* v_ids_x3f_746_; lean_object* v_rbTk_x3f_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinDSimproc___closed__1));
lean_inc(v_x_736_);
v___x_781_ = l_Lean_Syntax_isOfKind(v_x_736_, v___x_780_);
if (v___x_781_ == 0)
{
lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec(v_x_736_);
v___x_782_ = l_Lean_Fmt_Error_partialFormatter;
v___x_783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v_a_738_);
return v___x_783_;
}
else
{
lean_object* v___x_784_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v_phase_x3f_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v_docComment_x3f_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_830_ = l_Lean_Syntax_getArg(v_x_736_, v___x_784_);
v___x_831_ = l_Lean_Syntax_isNone(v___x_830_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_830_);
v___x_833_ = l_Lean_Syntax_matchesNull(v___x_830_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_dec(v___x_830_);
lean_dec(v_x_736_);
v___x_834_ = l_Lean_Fmt_Error_partialFormatter;
v___x_835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
lean_ctor_set(v___x_835_, 1, v_a_738_);
return v___x_835_;
}
else
{
lean_object* v_docComment_x3f_836_; lean_object* v___x_837_; uint8_t v___x_838_; 
v_docComment_x3f_836_ = l_Lean_Syntax_getArg(v___x_830_, v___x_784_);
lean_dec(v___x_830_);
v___x_837_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_836_);
v___x_838_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_836_, v___x_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; 
lean_dec(v_docComment_x3f_836_);
lean_dec(v_x_736_);
v___x_839_ = l_Lean_Fmt_Error_partialFormatter;
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
lean_ctor_set(v___x_840_, 1, v_a_738_);
return v___x_840_;
}
else
{
lean_object* v___x_841_; 
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v_docComment_x3f_836_);
v_docComment_x3f_810_ = v___x_841_;
v___y_811_ = v_a_737_;
v___y_812_ = v_a_738_;
goto v___jp_809_;
}
}
}
else
{
lean_object* v___x_842_; 
lean_dec(v___x_830_);
v___x_842_ = lean_box(0);
v_docComment_x3f_810_ = v___x_842_;
v___y_811_ = v_a_737_;
v___y_812_ = v_a_738_;
goto v___jp_809_;
}
v___jp_785_:
{
lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_795_ = lean_unsigned_to_nat(4u);
v___x_796_ = l_Lean_Syntax_getArg(v_x_736_, v___x_795_);
v___x_797_ = l_Lean_Syntax_isNone(v___x_796_);
if (v___x_797_ == 0)
{
uint8_t v___x_798_; 
lean_inc(v___x_796_);
v___x_798_ = l_Lean_Syntax_matchesNull(v___x_796_, v___y_788_);
if (v___x_798_ == 0)
{
lean_object* v___x_799_; lean_object* v___x_800_; 
lean_dec(v___x_796_);
lean_dec(v_phase_x3f_792_);
lean_dec(v___y_790_);
lean_dec(v___y_789_);
lean_dec(v___y_787_);
lean_dec(v_x_736_);
v___x_799_ = l_Lean_Fmt_Error_partialFormatter;
v___x_800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_799_);
lean_ctor_set(v___x_800_, 1, v___y_794_);
return v___x_800_;
}
else
{
lean_object* v_lbTk_x3f_801_; lean_object* v___x_802_; lean_object* v_rbTk_x3f_803_; lean_object* v_ids_x3f_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v_lbTk_x3f_801_ = l_Lean_Syntax_getArg(v___x_796_, v___x_784_);
v___x_802_ = l_Lean_Syntax_getArg(v___x_796_, v___y_786_);
v_rbTk_x3f_803_ = l_Lean_Syntax_getArg(v___x_796_, v___y_791_);
lean_dec(v___x_796_);
v_ids_x3f_804_ = l_Lean_Syntax_getArgs(v___x_802_);
lean_dec(v___x_802_);
v___x_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_805_, 0, v_lbTk_x3f_801_);
v___x_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_806_, 0, v_ids_x3f_804_);
v___x_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_807_, 0, v_rbTk_x3f_803_);
v___y_740_ = v___y_786_;
v___y_741_ = v___y_787_;
v___y_742_ = v_phase_x3f_792_;
v___y_743_ = v___y_789_;
v___y_744_ = v___y_790_;
v_lbTk_x3f_745_ = v___x_805_;
v_ids_x3f_746_ = v___x_806_;
v_rbTk_x3f_747_ = v___x_807_;
v___y_748_ = v___y_793_;
v___y_749_ = v___y_794_;
goto v___jp_739_;
}
}
else
{
lean_object* v___x_808_; 
lean_dec(v___x_796_);
v___x_808_ = lean_box(0);
v___y_740_ = v___y_786_;
v___y_741_ = v___y_787_;
v___y_742_ = v_phase_x3f_792_;
v___y_743_ = v___y_789_;
v___y_744_ = v___y_790_;
v_lbTk_x3f_745_ = v___x_808_;
v_ids_x3f_746_ = v___x_808_;
v_rbTk_x3f_747_ = v___x_808_;
v___y_748_ = v___y_793_;
v___y_749_ = v___y_794_;
goto v___jp_739_;
}
}
v___jp_809_:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_813_ = lean_unsigned_to_nat(1u);
v___x_814_ = l_Lean_Syntax_getArg(v_x_736_, v___x_813_);
v___x_815_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__8));
lean_inc(v___x_814_);
v___x_816_ = l_Lean_Syntax_isOfKind(v___x_814_, v___x_815_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; lean_object* v___x_818_; 
lean_dec(v___x_814_);
lean_dec(v_docComment_x3f_810_);
lean_dec(v_x_736_);
v___x_817_ = l_Lean_Fmt_Error_partialFormatter;
v___x_818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v___y_812_);
return v___x_818_;
}
else
{
lean_object* v___x_819_; lean_object* v_builtinDSimprocTk_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_819_ = lean_unsigned_to_nat(2u);
v_builtinDSimprocTk_820_ = l_Lean_Syntax_getArg(v_x_736_, v___x_819_);
v___x_821_ = lean_unsigned_to_nat(3u);
v___x_822_ = l_Lean_Syntax_getArg(v_x_736_, v___x_821_);
v___x_823_ = l_Lean_Syntax_isNone(v___x_822_);
if (v___x_823_ == 0)
{
uint8_t v___x_824_; 
lean_inc(v___x_822_);
v___x_824_ = l_Lean_Syntax_matchesNull(v___x_822_, v___x_813_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; lean_object* v___x_826_; 
lean_dec(v___x_822_);
lean_dec(v_builtinDSimprocTk_820_);
lean_dec(v___x_814_);
lean_dec(v_docComment_x3f_810_);
lean_dec(v_x_736_);
v___x_825_ = l_Lean_Fmt_Error_partialFormatter;
v___x_826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
lean_ctor_set(v___x_826_, 1, v___y_812_);
return v___x_826_;
}
else
{
lean_object* v_phase_x3f_827_; lean_object* v___x_828_; 
v_phase_x3f_827_ = l_Lean_Syntax_getArg(v___x_822_, v___x_784_);
lean_dec(v___x_822_);
v___x_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_828_, 0, v_phase_x3f_827_);
v___y_786_ = v___x_813_;
v___y_787_ = v_docComment_x3f_810_;
v___y_788_ = v___x_821_;
v___y_789_ = v_builtinDSimprocTk_820_;
v___y_790_ = v___x_814_;
v___y_791_ = v___x_819_;
v_phase_x3f_792_ = v___x_828_;
v___y_793_ = v___y_811_;
v___y_794_ = v___y_812_;
goto v___jp_785_;
}
}
else
{
lean_object* v___x_829_; 
lean_dec(v___x_822_);
v___x_829_ = lean_box(0);
v___y_786_ = v___x_813_;
v___y_787_ = v_docComment_x3f_810_;
v___y_788_ = v___x_821_;
v___y_789_ = v_builtinDSimprocTk_820_;
v___y_790_ = v___x_814_;
v___y_791_ = v___x_819_;
v_phase_x3f_792_ = v___x_829_;
v___y_793_ = v___y_811_;
v___y_794_ = v___y_812_;
goto v___jp_785_;
}
}
}
}
v___jp_739_:
{
lean_object* v___x_750_; lean_object* v_declId_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_750_ = lean_unsigned_to_nat(5u);
v_declId_751_ = l_Lean_Syntax_getArg(v_x_736_, v___x_750_);
v___x_752_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_751_);
v___x_753_ = l_Lean_Syntax_isOfKind(v_declId_751_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; lean_object* v___x_755_; 
lean_dec(v_declId_751_);
lean_dec(v_rbTk_x3f_747_);
lean_dec(v_ids_x3f_746_);
lean_dec(v_lbTk_x3f_745_);
lean_dec(v___y_744_);
lean_dec(v___y_743_);
lean_dec(v___y_742_);
lean_dec(v___y_741_);
lean_dec(v_x_736_);
v___x_754_ = l_Lean_Fmt_Error_partialFormatter;
v___x_755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
lean_ctor_set(v___x_755_, 1, v___y_749_);
return v___x_755_;
}
else
{
lean_object* v___x_756_; lean_object* v_lparenTk_757_; lean_object* v___x_758_; lean_object* v_trigger_759_; lean_object* v___x_760_; lean_object* v_rparenTk_761_; lean_object* v___x_762_; lean_object* v_colonEqTk_763_; lean_object* v___x_764_; lean_object* v_body_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_756_ = lean_unsigned_to_nat(6u);
v_lparenTk_757_ = l_Lean_Syntax_getArg(v_x_736_, v___x_756_);
v___x_758_ = lean_unsigned_to_nat(7u);
v_trigger_759_ = l_Lean_Syntax_getArg(v_x_736_, v___x_758_);
v___x_760_ = lean_unsigned_to_nat(8u);
v_rparenTk_761_ = l_Lean_Syntax_getArg(v_x_736_, v___x_760_);
v___x_762_ = lean_unsigned_to_nat(9u);
v_colonEqTk_763_ = l_Lean_Syntax_getArg(v_x_736_, v___x_762_);
v___x_764_ = lean_unsigned_to_nat(10u);
v_body_765_ = l_Lean_Syntax_getArg(v_x_736_, v___x_764_);
lean_dec(v_x_736_);
v___x_766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_766_, 0, v___y_744_);
v___x_767_ = lean_mk_empty_array_with_capacity(v___y_740_);
v___x_768_ = lean_array_push(v___x_767_, v___x_766_);
if (!lean_is_scalar(v___y_742_))
{
lean_object* v_val_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_779_; 
v_val_771_ = lean_ctor_get(v___y_742_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___y_742_);
if (v_isSharedCheck_779_ == 0)
{
v___x_773_ = v___y_742_;
v_isShared_774_ = v_isSharedCheck_779_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_val_771_);
lean_dec(v___y_742_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_779_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
if (v_isShared_774_ == 0)
{
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_val_771_);
v___x_776_ = v_reuseFailAlloc_778_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_Fmt_fmtSimprocLike(v___y_741_, v___x_768_, v___y_743_, v___x_776_, v_lbTk_x3f_745_, v_ids_x3f_746_, v_rbTk_x3f_747_, v_declId_751_, v_lparenTk_757_, v_trigger_759_, v_rparenTk_761_, v_colonEqTk_763_, v_body_765_, v___y_748_, v___y_749_);
lean_dec_ref(v___x_768_);
return v___x_777_;
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = lean_box(0);
v___x_770_ = l_Lean_Fmt_fmtSimprocLike(v___y_741_, v___x_768_, v___y_743_, v___x_769_, v_lbTk_x3f_745_, v_ids_x3f_746_, v_rbTk_x3f_747_, v_declId_751_, v_lparenTk_757_, v_trigger_759_, v_rparenTk_761_, v_colonEqTk_763_, v_body_765_, v___y_748_, v___y_749_);
lean_dec_ref(v___x_768_);
return v___x_770_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimproc___boxed(lean_object* v_x_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Lean_Fmt_fmtBuiltinDSimproc(v_x_843_, v_a_844_, v_a_845_);
lean_dec_ref(v_a_844_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1(){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_853_ = l_Lean_Fmt_fmtAttribute;
v___x_854_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinDSimproc___closed__1));
v___x_855_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___closed__1));
v___x_856_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinDSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_853_, v___x_854_, v___x_855_, v___x_856_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___boxed(lean_object* v_a_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1();
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl(lean_object* v_x_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_docComment_x3f_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___x_894_; uint8_t v___x_895_; 
v___x_894_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1));
lean_inc(v_x_866_);
v___x_895_ = l_Lean_Syntax_isOfKind(v_x_866_, v___x_894_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; lean_object* v___x_897_; 
lean_dec(v_x_866_);
v___x_896_ = l_Lean_Fmt_Error_partialFormatter;
v___x_897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
lean_ctor_set(v___x_897_, 1, v_a_868_);
return v___x_897_;
}
else
{
lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v___x_898_ = lean_unsigned_to_nat(0u);
v___x_899_ = l_Lean_Syntax_getArg(v_x_866_, v___x_898_);
v___x_900_ = l_Lean_Syntax_isNone(v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; uint8_t v___x_902_; 
v___x_901_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_899_);
v___x_902_ = l_Lean_Syntax_matchesNull(v___x_899_, v___x_901_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; lean_object* v___x_904_; 
lean_dec(v___x_899_);
lean_dec(v_x_866_);
v___x_903_ = l_Lean_Fmt_Error_partialFormatter;
v___x_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_ctor_set(v___x_904_, 1, v_a_868_);
return v___x_904_;
}
else
{
lean_object* v_docComment_x3f_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_docComment_x3f_905_ = l_Lean_Syntax_getArg(v___x_899_, v___x_898_);
lean_dec(v___x_899_);
v___x_906_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_905_);
v___x_907_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_905_, v___x_906_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; 
lean_dec(v_docComment_x3f_905_);
lean_dec(v_x_866_);
v___x_908_ = l_Lean_Fmt_Error_partialFormatter;
v___x_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_ctor_set(v___x_909_, 1, v_a_868_);
return v___x_909_;
}
else
{
lean_object* v___x_910_; 
v___x_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_910_, 0, v_docComment_x3f_905_);
v_docComment_x3f_870_ = v___x_910_;
v___y_871_ = v_a_867_;
v___y_872_ = v_a_868_;
goto v___jp_869_;
}
}
}
else
{
lean_object* v___x_911_; 
lean_dec(v___x_899_);
v___x_911_ = lean_box(0);
v_docComment_x3f_870_ = v___x_911_;
v___y_871_ = v_a_867_;
v___y_872_ = v_a_868_;
goto v___jp_869_;
}
}
v___jp_869_:
{
lean_object* v___x_873_; lean_object* v_declId_874_; lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_873_ = lean_unsigned_to_nat(2u);
v_declId_874_ = l_Lean_Syntax_getArg(v_x_866_, v___x_873_);
v___x_875_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_874_);
v___x_876_ = l_Lean_Syntax_isOfKind(v_declId_874_, v___x_875_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___x_878_; 
lean_dec(v_declId_874_);
lean_dec(v_docComment_x3f_870_);
lean_dec(v_x_866_);
v___x_877_ = l_Lean_Fmt_Error_partialFormatter;
v___x_878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v___y_872_);
return v___x_878_;
}
else
{
lean_object* v___x_879_; lean_object* v_builtinSimprocDeclTk_880_; lean_object* v___x_881_; lean_object* v_lparenTk_882_; lean_object* v___x_883_; lean_object* v_trigger_884_; lean_object* v___x_885_; lean_object* v_rparenTk_886_; lean_object* v___x_887_; lean_object* v_colonEqTk_888_; lean_object* v___x_889_; lean_object* v_body_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_879_ = lean_unsigned_to_nat(1u);
v_builtinSimprocDeclTk_880_ = l_Lean_Syntax_getArg(v_x_866_, v___x_879_);
v___x_881_ = lean_unsigned_to_nat(3u);
v_lparenTk_882_ = l_Lean_Syntax_getArg(v_x_866_, v___x_881_);
v___x_883_ = lean_unsigned_to_nat(4u);
v_trigger_884_ = l_Lean_Syntax_getArg(v_x_866_, v___x_883_);
v___x_885_ = lean_unsigned_to_nat(5u);
v_rparenTk_886_ = l_Lean_Syntax_getArg(v_x_866_, v___x_885_);
v___x_887_ = lean_unsigned_to_nat(6u);
v_colonEqTk_888_ = l_Lean_Syntax_getArg(v_x_866_, v___x_887_);
v___x_889_ = lean_unsigned_to_nat(7u);
v_body_890_ = l_Lean_Syntax_getArg(v_x_866_, v___x_889_);
lean_dec(v_x_866_);
v___x_891_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__0));
v___x_892_ = lean_box(0);
v___x_893_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_870_, v___x_891_, v_builtinSimprocDeclTk_880_, v___x_892_, v___x_892_, v___x_892_, v___x_892_, v_declId_874_, v_lparenTk_882_, v_trigger_884_, v_rparenTk_886_, v_colonEqTk_888_, v_body_890_, v___y_871_, v___y_872_);
return v___x_893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocDecl___boxed(lean_object* v_x_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
v_res_915_ = l_Lean_Fmt_fmtBuiltinSimprocDecl(v_x_912_, v_a_913_, v_a_914_);
lean_dec_ref(v_a_913_);
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1(){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_922_ = l_Lean_Fmt_fmtAttribute;
v___x_923_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocDecl___closed__1));
v___x_924_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___closed__1));
v___x_925_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_922_, v___x_923_, v___x_924_, v___x_925_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___boxed(lean_object* v_a_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1();
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl(lean_object* v_x_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_docComment_x3f_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___x_963_; uint8_t v___x_964_; 
v___x_963_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1));
lean_inc(v_x_935_);
v___x_964_ = l_Lean_Syntax_isOfKind(v_x_935_, v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; 
lean_dec(v_x_935_);
v___x_965_ = l_Lean_Fmt_Error_partialFormatter;
v___x_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
lean_ctor_set(v___x_966_, 1, v_a_937_);
return v___x_966_;
}
else
{
lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_967_ = lean_unsigned_to_nat(0u);
v___x_968_ = l_Lean_Syntax_getArg(v_x_935_, v___x_967_);
v___x_969_ = l_Lean_Syntax_isNone(v___x_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_968_);
v___x_971_ = l_Lean_Syntax_matchesNull(v___x_968_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_dec(v___x_968_);
lean_dec(v_x_935_);
v___x_972_ = l_Lean_Fmt_Error_partialFormatter;
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
lean_ctor_set(v___x_973_, 1, v_a_937_);
return v___x_973_;
}
else
{
lean_object* v_docComment_x3f_974_; lean_object* v___x_975_; uint8_t v___x_976_; 
v_docComment_x3f_974_ = l_Lean_Syntax_getArg(v___x_968_, v___x_967_);
lean_dec(v___x_968_);
v___x_975_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__11));
lean_inc(v_docComment_x3f_974_);
v___x_976_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_974_, v___x_975_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; lean_object* v___x_978_; 
lean_dec(v_docComment_x3f_974_);
lean_dec(v_x_935_);
v___x_977_ = l_Lean_Fmt_Error_partialFormatter;
v___x_978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_977_);
lean_ctor_set(v___x_978_, 1, v_a_937_);
return v___x_978_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_979_, 0, v_docComment_x3f_974_);
v_docComment_x3f_939_ = v___x_979_;
v___y_940_ = v_a_936_;
v___y_941_ = v_a_937_;
goto v___jp_938_;
}
}
}
else
{
lean_object* v___x_980_; 
lean_dec(v___x_968_);
v___x_980_ = lean_box(0);
v_docComment_x3f_939_ = v___x_980_;
v___y_940_ = v_a_936_;
v___y_941_ = v_a_937_;
goto v___jp_938_;
}
}
v___jp_938_:
{
lean_object* v___x_942_; lean_object* v_declId_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v___x_942_ = lean_unsigned_to_nat(2u);
v_declId_943_ = l_Lean_Syntax_getArg(v_x_935_, v___x_942_);
v___x_944_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_943_);
v___x_945_ = l_Lean_Syntax_isOfKind(v_declId_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; 
lean_dec(v_declId_943_);
lean_dec(v_docComment_x3f_939_);
lean_dec(v_x_935_);
v___x_946_ = l_Lean_Fmt_Error_partialFormatter;
v___x_947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
lean_ctor_set(v___x_947_, 1, v___y_941_);
return v___x_947_;
}
else
{
lean_object* v___x_948_; lean_object* v_builtinDSimprocDeclTk_949_; lean_object* v___x_950_; lean_object* v_lparenTk_951_; lean_object* v___x_952_; lean_object* v_trigger_953_; lean_object* v___x_954_; lean_object* v_rparenTk_955_; lean_object* v___x_956_; lean_object* v_colonEqTk_957_; lean_object* v___x_958_; lean_object* v_body_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_948_ = lean_unsigned_to_nat(1u);
v_builtinDSimprocDeclTk_949_ = l_Lean_Syntax_getArg(v_x_935_, v___x_948_);
v___x_950_ = lean_unsigned_to_nat(3u);
v_lparenTk_951_ = l_Lean_Syntax_getArg(v_x_935_, v___x_950_);
v___x_952_ = lean_unsigned_to_nat(4u);
v_trigger_953_ = l_Lean_Syntax_getArg(v_x_935_, v___x_952_);
v___x_954_ = lean_unsigned_to_nat(5u);
v_rparenTk_955_ = l_Lean_Syntax_getArg(v_x_935_, v___x_954_);
v___x_956_ = lean_unsigned_to_nat(6u);
v_colonEqTk_957_ = l_Lean_Syntax_getArg(v_x_935_, v___x_956_);
v___x_958_ = lean_unsigned_to_nat(7u);
v_body_959_ = l_Lean_Syntax_getArg(v_x_935_, v___x_958_);
lean_dec(v_x_935_);
v___x_960_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocDecl___closed__0));
v___x_961_ = lean_box(0);
v___x_962_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_939_, v___x_960_, v_builtinDSimprocDeclTk_949_, v___x_961_, v___x_961_, v___x_961_, v___x_961_, v_declId_943_, v_lparenTk_951_, v_trigger_953_, v_rparenTk_955_, v_colonEqTk_957_, v_body_959_, v___y_940_, v___y_941_);
return v___x_962_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinDSimprocDecl___boxed(lean_object* v_x_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_Fmt_fmtBuiltinDSimprocDecl(v_x_981_, v_a_982_, v_a_983_);
lean_dec_ref(v_a_982_);
return v_res_984_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1(){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_991_ = l_Lean_Fmt_fmtAttribute;
v___x_992_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinDSimprocDecl___closed__1));
v___x_993_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___closed__1));
v___x_994_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinDSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_991_, v___x_992_, v___x_993_, v___x_994_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___boxed(lean_object* v_a_997_){
_start:
{
lean_object* v_res_998_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1();
v_res_998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_998_, 0, _res.v0);
}
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPattern(lean_object* v_x_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocPattern___closed__1));
lean_inc(v_x_1004_);
v___x_1008_ = l_Lean_Syntax_isOfKind(v_x_1004_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
lean_dec(v_x_1004_);
v___x_1009_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v_a_1006_);
return v___x_1010_;
}
else
{
lean_object* v___x_1011_; lean_object* v_declId_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1011_ = lean_unsigned_to_nat(3u);
v_declId_1012_ = l_Lean_Syntax_getArg(v_x_1004_, v___x_1011_);
v___x_1013_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_1012_);
v___x_1014_ = l_Lean_Syntax_isOfKind(v_declId_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
lean_dec(v_declId_1012_);
lean_dec(v_x_1004_);
v___x_1015_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v_a_1006_);
return v___x_1016_;
}
else
{
lean_object* v___x_1017_; lean_object* v_simprocPatternTk_1018_; lean_object* v___x_1019_; lean_object* v_pattern_1020_; lean_object* v___x_1021_; lean_object* v_arrowTk_1022_; lean_object* v___x_1023_; 
v___x_1017_ = lean_unsigned_to_nat(0u);
v_simprocPatternTk_1018_ = l_Lean_Syntax_getArg(v_x_1004_, v___x_1017_);
v___x_1019_ = lean_unsigned_to_nat(1u);
v_pattern_1020_ = l_Lean_Syntax_getArg(v_x_1004_, v___x_1019_);
v___x_1021_ = lean_unsigned_to_nat(2u);
v_arrowTk_1022_ = l_Lean_Syntax_getArg(v_x_1004_, v___x_1021_);
lean_dec(v_x_1004_);
v___x_1023_ = l_Lean_Fmt_fmtSimprocPatternLike(v_simprocPatternTk_1018_, v_pattern_1020_, v_arrowTk_1022_, v_declId_1012_, v_a_1005_, v_a_1006_);
return v___x_1023_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocPattern___boxed(lean_object* v_x_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_){
_start:
{
lean_object* v_res_1027_; 
v_res_1027_ = l_Lean_Fmt_fmtSimprocPattern(v_x_1024_, v_a_1025_, v_a_1026_);
lean_dec_ref(v_a_1025_);
return v_res_1027_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1(){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1034_ = l_Lean_Fmt_fmtAttribute;
v___x_1035_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocPattern___closed__1));
v___x_1036_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___closed__1));
v___x_1037_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimprocPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1034_, v___x_1035_, v___x_1036_, v___x_1037_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___boxed(lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1();
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern(lean_object* v_x_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1));
lean_inc(v_x_1047_);
v___x_1051_ = l_Lean_Syntax_isOfKind(v_x_1047_, v___x_1050_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
lean_dec(v_x_1047_);
v___x_1052_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1053_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v_a_1049_);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; lean_object* v_declId_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1054_ = lean_unsigned_to_nat(3u);
v_declId_1055_ = l_Lean_Syntax_getArg(v_x_1047_, v___x_1054_);
v___x_1056_ = ((lean_object*)(l_Lean_Fmt_fmtSimproc___closed__1));
lean_inc(v_declId_1055_);
v___x_1057_ = l_Lean_Syntax_isOfKind(v_declId_1055_, v___x_1056_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v___x_1059_; 
lean_dec(v_declId_1055_);
lean_dec(v_x_1047_);
v___x_1058_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
lean_ctor_set(v___x_1059_, 1, v_a_1049_);
return v___x_1059_;
}
else
{
lean_object* v___x_1060_; lean_object* v_simprocPatternTk_1061_; lean_object* v___x_1062_; lean_object* v_pattern_1063_; lean_object* v___x_1064_; lean_object* v_arrowTk_1065_; lean_object* v___x_1066_; 
v___x_1060_ = lean_unsigned_to_nat(0u);
v_simprocPatternTk_1061_ = l_Lean_Syntax_getArg(v_x_1047_, v___x_1060_);
v___x_1062_ = lean_unsigned_to_nat(1u);
v_pattern_1063_ = l_Lean_Syntax_getArg(v_x_1047_, v___x_1062_);
v___x_1064_ = lean_unsigned_to_nat(2u);
v_arrowTk_1065_ = l_Lean_Syntax_getArg(v_x_1047_, v___x_1064_);
lean_dec(v_x_1047_);
v___x_1066_ = l_Lean_Fmt_fmtSimprocPatternLike(v_simprocPatternTk_1061_, v_pattern_1063_, v_arrowTk_1065_, v_declId_1055_, v_a_1048_, v_a_1049_);
return v___x_1066_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocPattern___boxed(lean_object* v_x_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Lean_Fmt_fmtBuiltinSimprocPattern(v_x_1067_, v_a_1068_, v_a_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1(){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1077_ = l_Lean_Fmt_fmtAttribute;
v___x_1078_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocPattern___closed__1));
v___x_1079_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___closed__1));
v___x_1080_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinSimprocPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1077_, v___x_1078_, v___x_1079_, v___x_1080_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___boxed(lean_object* v_a_1083_){
_start:
{
lean_object* v_res_1084_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1();
v_res_1084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1084_, 0, _res.v0);
}
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttr(lean_object* v_x_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1095_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocAttr___closed__2));
lean_inc(v_x_1092_);
v___x_1096_ = l_Lean_Syntax_isOfKind(v_x_1092_, v___x_1095_);
if (v___x_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec(v_x_1092_);
v___x_1097_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
lean_ctor_set(v___x_1098_, 1, v_a_1094_);
return v___x_1098_;
}
else
{
lean_object* v___x_1099_; lean_object* v_simprocTk_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1099_ = lean_unsigned_to_nat(0u);
v_simprocTk_1100_ = l_Lean_Syntax_getArg(v_x_1092_, v___x_1099_);
v___x_1101_ = lean_unsigned_to_nat(1u);
v___x_1102_ = l_Lean_Syntax_getArg(v_x_1092_, v___x_1101_);
lean_dec(v_x_1092_);
v___x_1103_ = l_Lean_Syntax_isNone(v___x_1102_);
if (v___x_1103_ == 0)
{
uint8_t v___x_1104_; 
lean_inc(v___x_1102_);
v___x_1104_ = l_Lean_Syntax_matchesNull(v___x_1102_, v___x_1101_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec(v___x_1102_);
lean_dec(v_simprocTk_1100_);
v___x_1105_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v_a_1094_);
return v___x_1106_;
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = l_Lean_Syntax_getArg(v___x_1102_, v___x_1099_);
lean_dec(v___x_1102_);
v___x_1108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
v___x_1109_ = l_Lean_Fmt_fmtSimprocAttrLike(v_simprocTk_1100_, v___x_1108_, v_a_1093_, v_a_1094_);
return v___x_1109_;
}
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
lean_dec(v___x_1102_);
v___x_1110_ = lean_box(0);
v___x_1111_ = l_Lean_Fmt_fmtSimprocAttrLike(v_simprocTk_1100_, v___x_1110_, v_a_1093_, v_a_1094_);
return v___x_1111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimprocAttr___boxed(lean_object* v_x_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l_Lean_Fmt_fmtSimprocAttr(v_x_1112_, v_a_1113_, v_a_1114_);
lean_dec_ref(v_a_1113_);
return v_res_1115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1(){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1122_ = l_Lean_Fmt_fmtAttribute;
v___x_1123_ = ((lean_object*)(l_Lean_Fmt_fmtSimprocAttr___closed__2));
v___x_1124_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___closed__1));
v___x_1125_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1122_, v___x_1123_, v___x_1124_, v___x_1125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___boxed(lean_object* v_a_1128_){
_start:
{
lean_object* v_res_1129_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1();
v_res_1129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1129_, 0, _res.v0);
}
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSevalprocAttr(lean_object* v_x_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = ((lean_object*)(l_Lean_Fmt_fmtSevalprocAttr___closed__1));
lean_inc(v_x_1136_);
v___x_1140_ = l_Lean_Syntax_isOfKind(v_x_1136_, v___x_1139_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___x_1142_; 
lean_dec(v_x_1136_);
v___x_1141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
lean_ctor_set(v___x_1142_, 1, v_a_1138_);
return v___x_1142_;
}
else
{
lean_object* v___x_1143_; lean_object* v_sevalprocTk_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1143_ = lean_unsigned_to_nat(0u);
v_sevalprocTk_1144_ = l_Lean_Syntax_getArg(v_x_1136_, v___x_1143_);
v___x_1145_ = lean_unsigned_to_nat(1u);
v___x_1146_ = l_Lean_Syntax_getArg(v_x_1136_, v___x_1145_);
lean_dec(v_x_1136_);
v___x_1147_ = l_Lean_Syntax_isNone(v___x_1146_);
if (v___x_1147_ == 0)
{
uint8_t v___x_1148_; 
lean_inc(v___x_1146_);
v___x_1148_ = l_Lean_Syntax_matchesNull(v___x_1146_, v___x_1145_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
lean_dec(v___x_1146_);
lean_dec(v_sevalprocTk_1144_);
v___x_1149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
lean_ctor_set(v___x_1150_, 1, v_a_1138_);
return v___x_1150_;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1151_ = l_Lean_Syntax_getArg(v___x_1146_, v___x_1143_);
lean_dec(v___x_1146_);
v___x_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
v___x_1153_ = l_Lean_Fmt_fmtSimprocAttrLike(v_sevalprocTk_1144_, v___x_1152_, v_a_1137_, v_a_1138_);
return v___x_1153_;
}
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
lean_dec(v___x_1146_);
v___x_1154_ = lean_box(0);
v___x_1155_ = l_Lean_Fmt_fmtSimprocAttrLike(v_sevalprocTk_1144_, v___x_1154_, v_a_1137_, v_a_1138_);
return v___x_1155_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSevalprocAttr___boxed(lean_object* v_x_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_Fmt_fmtSevalprocAttr(v_x_1156_, v_a_1157_, v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1(){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1166_ = l_Lean_Fmt_fmtAttribute;
v___x_1167_ = ((lean_object*)(l_Lean_Fmt_fmtSevalprocAttr___closed__1));
v___x_1168_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___closed__1));
v___x_1169_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSevalprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1166_, v___x_1167_, v___x_1168_, v___x_1169_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___boxed(lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1();
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr(lean_object* v_x_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v___x_1183_; uint8_t v___x_1184_; 
v___x_1183_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1));
lean_inc(v_x_1180_);
v___x_1184_ = l_Lean_Syntax_isOfKind(v_x_1180_, v___x_1183_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
lean_dec(v_x_1180_);
v___x_1185_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v_a_1182_);
return v___x_1186_;
}
else
{
lean_object* v___x_1187_; lean_object* v_builtinSimprocTk_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1187_ = lean_unsigned_to_nat(0u);
v_builtinSimprocTk_1188_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1187_);
v___x_1189_ = lean_unsigned_to_nat(1u);
v___x_1190_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1189_);
lean_dec(v_x_1180_);
v___x_1191_ = l_Lean_Syntax_isNone(v___x_1190_);
if (v___x_1191_ == 0)
{
uint8_t v___x_1192_; 
lean_inc(v___x_1190_);
v___x_1192_ = l_Lean_Syntax_matchesNull(v___x_1190_, v___x_1189_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
lean_dec(v___x_1190_);
lean_dec(v_builtinSimprocTk_1188_);
v___x_1193_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
lean_ctor_set(v___x_1194_, 1, v_a_1182_);
return v___x_1194_;
}
else
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1195_ = l_Lean_Syntax_getArg(v___x_1190_, v___x_1187_);
lean_dec(v___x_1190_);
v___x_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
v___x_1197_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinSimprocTk_1188_, v___x_1196_, v_a_1181_, v_a_1182_);
return v___x_1197_;
}
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
lean_dec(v___x_1190_);
v___x_1198_ = lean_box(0);
v___x_1199_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinSimprocTk_1188_, v___x_1198_, v_a_1181_, v_a_1182_);
return v___x_1199_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSimprocAttr___boxed(lean_object* v_x_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_Fmt_fmtBuiltinSimprocAttr(v_x_1200_, v_a_1201_, v_a_1202_);
lean_dec_ref(v_a_1201_);
return v_res_1203_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1(){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1210_ = l_Lean_Fmt_fmtAttribute;
v___x_1211_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSimprocAttr___closed__1));
v___x_1212_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___closed__1));
v___x_1213_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinSimprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1210_, v___x_1211_, v___x_1212_, v___x_1213_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___boxed(lean_object* v_a_1216_){
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1();
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr(lean_object* v_x_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1));
lean_inc(v_x_1224_);
v___x_1228_ = l_Lean_Syntax_isOfKind(v_x_1224_, v___x_1227_);
if (v___x_1228_ == 0)
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
lean_dec(v_x_1224_);
v___x_1229_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
lean_ctor_set(v___x_1230_, 1, v_a_1226_);
return v___x_1230_;
}
else
{
lean_object* v___x_1231_; lean_object* v_builtinSevalprocTk_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v___x_1231_ = lean_unsigned_to_nat(0u);
v_builtinSevalprocTk_1232_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1231_);
v___x_1233_ = lean_unsigned_to_nat(1u);
v___x_1234_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1233_);
lean_dec(v_x_1224_);
v___x_1235_ = l_Lean_Syntax_isNone(v___x_1234_);
if (v___x_1235_ == 0)
{
uint8_t v___x_1236_; 
lean_inc(v___x_1234_);
v___x_1236_ = l_Lean_Syntax_matchesNull(v___x_1234_, v___x_1233_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
lean_dec(v___x_1234_);
lean_dec(v_builtinSevalprocTk_1232_);
v___x_1237_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1238_, 0, v___x_1237_);
lean_ctor_set(v___x_1238_, 1, v_a_1226_);
return v___x_1238_;
}
else
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1239_ = l_Lean_Syntax_getArg(v___x_1234_, v___x_1231_);
lean_dec(v___x_1234_);
v___x_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1239_);
v___x_1241_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinSevalprocTk_1232_, v___x_1240_, v_a_1225_, v_a_1226_);
return v___x_1241_;
}
}
else
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
lean_dec(v___x_1234_);
v___x_1242_ = lean_box(0);
v___x_1243_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinSevalprocTk_1232_, v___x_1242_, v_a_1225_, v_a_1226_);
return v___x_1243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinSevalprocAttr___boxed(lean_object* v_x_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l_Lean_Fmt_fmtBuiltinSevalprocAttr(v_x_1244_, v_a_1245_, v_a_1246_);
lean_dec_ref(v_a_1245_);
return v_res_1247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1(){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1254_ = l_Lean_Fmt_fmtAttribute;
v___x_1255_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinSevalprocAttr___closed__1));
v___x_1256_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___closed__1));
v___x_1257_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinSevalprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1254_, v___x_1255_, v___x_1256_, v___x_1257_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___boxed(lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1();
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
return v_res_1261_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimproc___regBuiltin_Lean_Fmt_fmtSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimproc___regBuiltin_Lean_Fmt_fmtDSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocDecl___regBuiltin_Lean_Fmt_fmtSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtDSimprocDecl___regBuiltin_Lean_Fmt_fmtDSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimproc___regBuiltin_Lean_Fmt_fmtBuiltinSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimproc___regBuiltin_Lean_Fmt_fmtBuiltinDSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinDSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinDSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocPattern___regBuiltin_Lean_Fmt_fmtSimprocPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinSimprocPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSimprocAttr___regBuiltin_Lean_Fmt_fmtSimprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtSevalprocAttr___regBuiltin_Lean_Fmt_fmtSevalprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSimprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Simproc_0__Lean_Fmt_fmtBuiltinSevalprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinSevalprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
}
#ifdef __cplusplus
}
#endif
