// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Attr
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lean.Parser.Attr import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSimpleAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSimpleAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSimpleAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtSimpleAttr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtSimpleAttr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtSimpleAttr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtSimpleAttr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtSimpleAttr___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpleAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpleAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtSimpleAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(178, 93, 130, 6, 221, 109, 109, 78)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMacroAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "macro"};
static const lean_object* l_Lean_Fmt_fmtMacroAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 202, 70, 6, 8, 133, 137, 74)}};
static const lean_object* l_Lean_Fmt_fmtMacroAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMacroAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtMacroAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 57, 175, 244, 214, 211, 175, 109)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExportAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "export"};
static const lean_object* l_Lean_Fmt_fmtExportAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExportAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 70, 85, 26, 88, 142, 178, 115)}};
static const lean_object* l_Lean_Fmt_fmtExportAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExportAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExportAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExportAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtExportAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 155, 210, 161, 18, 39, 155, 95)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRecursorAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "recursor"};
static const lean_object* l_Lean_Fmt_fmtRecursorAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtRecursorAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 29, 106, 40, 200, 118, 31, 85)}};
static const lean_object* l_Lean_Fmt_fmtRecursorAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRecursorAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtRecursorAttr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtRecursorAttr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtRecursorAttr___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRecursorAttr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRecursorAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRecursorAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRecursorAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 99, 116, 89, 3, 160, 11, 18)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "class"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 14, 146, 125, 144, 1, 65, 64)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtClassAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(71, 216, 216, 38, 138, 73, 200, 247)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInstanceAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instance"};
static const lean_object* l_Lean_Fmt_fmtInstanceAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstanceAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 1, 138, 227, 223, 112, 103, 179)}};
static const lean_object* l_Lean_Fmt_fmtInstanceAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInstanceAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstanceAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstanceAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtInstanceAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 216, 146, 154, 140, 3, 147, 125)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDefaultInstanceAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "default_instance"};
static const lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 215, 188, 14, 80, 67, 224, 116)}};
static const lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtDefaultInstanceAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 136, 59, 130, 61, 171, 0, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSpecializeAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "specialize"};
static const lean_object* l_Lean_Fmt_fmtSpecializeAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecializeAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 28, 50, 2, 100, 118, 84, 52)}};
static const lean_object* l_Lean_Fmt_fmtSpecializeAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSpecializeAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecializeAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecializeAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtSpecializeAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 105, 215, 125, 149, 20, 239, 124)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExternEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "externEntry"};
static const lean_object* l_Lean_Fmt_fmtExternEntry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternEntry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 120, 255, 6, 244, 195, 179, 180)}};
static const lean_object* l_Lean_Fmt_fmtExternEntry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtExternEntry___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtExternEntry___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtExternEntry___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtExternEntry___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtExternEntry___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternEntry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtExternEntry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 46, 247, 110, 188, 169, 174, 127)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExternAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "extern"};
static const lean_object* l_Lean_Fmt_fmtExternAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExternAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 126, 252, 124, 35, 62, 180, 112)}};
static const lean_object* l_Lean_Fmt_fmtExternAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExternAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtExternAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 5, 193, 23, 43, 156, 104, 121)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticAltAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "tactic_alt"};
static const lean_object* l_Lean_Fmt_fmtTacticAltAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticAltAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 168, 96, 206, 229, 58, 101)}};
static const lean_object* l_Lean_Fmt_fmtTacticAltAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticAltAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticAltAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticAltAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtTacticAltAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 166, 224, 161, 200, 119, 119, 40)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticTagAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "tactic_tag"};
static const lean_object* l_Lean_Fmt_fmtTacticTagAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticTagAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 70, 119, 85, 147, 120, 119, 38)}};
static const lean_object* l_Lean_Fmt_fmtTacticTagAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticTagAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticTagAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticTagAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtTacticTagAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 168, 43, 193, 141, 124, 60, 15)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticNameAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "tactic_name"};
static const lean_object* l_Lean_Fmt_fmtTacticNameAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticNameAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 253, 162, 55, 13, 176, 86, 10)}};
static const lean_object* l_Lean_Fmt_fmtTacticNameAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticNameAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticNameAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticNameAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtTacticNameAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSimpleAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 20, 118, 176, 16, 212, 138, 188)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpleAttr(lean_object* v_x_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__4));
lean_inc(v_x_13_);
v___x_17_ = l_Lean_Syntax_isOfKind(v_x_13_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_dec(v_x_13_);
v___x_18_ = l_Lean_Fmt_Error_partialFormatter;
v___x_19_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v_a_15_);
return v___x_19_;
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___y_27_; lean_object* v___y_28_; lean_object* v_arg_x3f_47_; lean_object* v___y_48_; lean_object* v___y_49_; 
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_13_, v___x_20_);
v___x_22_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__6));
lean_inc(v___x_21_);
v___x_23_ = l_Lean_Syntax_isOfKind(v___x_21_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; 
lean_dec(v___x_21_);
lean_dec(v_x_13_);
v___x_64_ = l_Lean_Fmt_Error_partialFormatter;
v___x_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v_a_15_);
return v___x_65_;
}
else
{
lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = l_Lean_Syntax_getArg(v_x_13_, v___x_66_);
lean_dec(v_x_13_);
v___x_68_ = l_Lean_Syntax_isNone(v___x_67_);
if (v___x_68_ == 0)
{
uint8_t v___x_69_; 
lean_inc(v___x_67_);
v___x_69_ = l_Lean_Syntax_matchesNull(v___x_67_, v___x_66_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___x_71_; 
lean_dec(v___x_67_);
lean_dec(v___x_21_);
v___x_70_ = l_Lean_Fmt_Error_partialFormatter;
v___x_71_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
lean_ctor_set(v___x_71_, 1, v_a_15_);
return v___x_71_;
}
else
{
lean_object* v_arg_x3f_72_; lean_object* v___x_73_; 
v_arg_x3f_72_ = l_Lean_Syntax_getArg(v___x_67_, v___x_20_);
lean_dec(v___x_67_);
v___x_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_73_, 0, v_arg_x3f_72_);
v_arg_x3f_47_ = v___x_73_;
v___y_48_ = v_a_14_;
v___y_49_ = v_a_15_;
goto v___jp_46_;
}
}
else
{
lean_object* v___x_74_; 
lean_dec(v___x_67_);
v___x_74_ = lean_box(0);
v_arg_x3f_47_ = v___x_74_;
v___y_48_ = v_a_14_;
v___y_49_ = v_a_15_;
goto v___jp_46_;
}
}
v___jp_24_:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_Fmt_fmt_x3f(v___y_28_, v___y_26_, v___y_27_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_45_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
v_a_31_ = lean_ctor_get(v___x_29_, 1);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_29_);
if (v_isSharedCheck_45_ == 0)
{
v___x_33_ = v___x_29_;
v_isShared_34_ = v_isSharedCheck_45_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_inc(v_a_30_);
lean_dec(v___x_29_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_45_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; uint8_t v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_35_ = lean_unsigned_to_nat(2u);
v___x_36_ = lean_mk_empty_array_with_capacity(v___x_35_);
v___x_37_ = lean_array_push(v___x_36_, v___y_25_);
v___x_38_ = lean_array_push(v___x_37_, v_a_30_);
v___x_39_ = 0;
v___x_40_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_40_, 0, v___x_23_);
lean_ctor_set_uint8(v___x_40_, 1, v___x_39_);
lean_ctor_set_uint8(v___x_40_, 2, v___x_39_);
lean_ctor_set_uint8(v___x_40_, 3, v___x_39_);
v___x_41_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_38_, v___x_40_);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 0, v___x_41_);
v___x_43_ = v___x_33_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_41_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_a_31_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_dec_ref(v___y_25_);
return v___x_29_;
}
}
v___jp_46_:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Fmt_fmt(v___x_21_, v___y_48_, v___y_49_);
if (lean_ptr_tag(v___x_50_) == 0)
{
if (!lean_is_scalar(v_arg_x3f_47_))
{
lean_object* v_a_54_; lean_object* v_a_55_; lean_object* v_val_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_63_; 
v_a_54_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_a_54_);
v_a_55_ = lean_ctor_get(v___x_50_, 1);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_50_, 2);
v_val_56_ = lean_ctor_get(v_arg_x3f_47_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v_arg_x3f_47_);
if (v_isSharedCheck_63_ == 0)
{
v___x_58_ = v_arg_x3f_47_;
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_val_56_);
lean_dec(v_arg_x3f_47_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_61_; 
if (v_isShared_59_ == 0)
{
v___x_61_ = v___x_58_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_val_56_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
v___y_25_ = v_a_54_;
v___y_26_ = v___y_48_;
v___y_27_ = v_a_55_;
v___y_28_ = v___x_61_;
goto v___jp_24_;
}
}
}
else
{
lean_object* v_a_51_; lean_object* v_a_52_; lean_object* v___x_53_; 
v_a_51_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_a_51_);
v_a_52_ = lean_ctor_get(v___x_50_, 1);
lean_inc(v_a_52_);
lean_dec_ref_known(v___x_50_, 2);
v___x_53_ = lean_box(0);
v___y_25_ = v_a_51_;
v___y_26_ = v___y_48_;
v___y_27_ = v_a_52_;
v___y_28_ = v___x_53_;
goto v___jp_24_;
}
}
else
{
lean_dec(v_arg_x3f_47_);
return v___x_50_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSimpleAttr___boxed(lean_object* v_x_75_, lean_object* v_a_76_, lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_Lean_Fmt_fmtSimpleAttr(v_x_75_, v_a_76_, v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1(){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_86_ = l_Lean_Fmt_fmtAttribute;
v___x_87_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__4));
v___x_88_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___closed__2));
v___x_89_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSimpleAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_86_, v___x_87_, v___x_88_, v___x_89_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___boxed(lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1();
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroAttr(lean_object* v_x_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = ((lean_object*)(l_Lean_Fmt_fmtMacroAttr___closed__1));
lean_inc(v_x_100_);
v___x_104_ = l_Lean_Syntax_isOfKind(v_x_100_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_dec(v_x_100_);
v___x_105_ = l_Lean_Fmt_Error_partialFormatter;
v___x_106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
lean_ctor_set(v___x_106_, 1, v_a_102_);
return v___x_106_;
}
else
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_107_ = lean_unsigned_to_nat(1u);
v___x_108_ = l_Lean_Syntax_getArg(v_x_100_, v___x_107_);
v___x_109_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__6));
lean_inc(v___x_108_);
v___x_110_ = l_Lean_Syntax_isOfKind(v___x_108_, v___x_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; lean_object* v___x_112_; 
lean_dec(v___x_108_);
lean_dec(v_x_100_);
v___x_111_ = l_Lean_Fmt_Error_partialFormatter;
v___x_112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
lean_ctor_set(v___x_112_, 1, v_a_102_);
return v___x_112_;
}
else
{
lean_object* v___x_113_; lean_object* v_macroTk_114_; lean_object* v___x_115_; 
v___x_113_ = lean_unsigned_to_nat(0u);
v_macroTk_114_ = l_Lean_Syntax_getArg(v_x_100_, v___x_113_);
lean_dec(v_x_100_);
v___x_115_ = l_Lean_Fmt_fmt(v_macroTk_114_, v_a_101_, v_a_102_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v_a_117_; lean_object* v___x_118_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
v_a_117_ = lean_ctor_get(v___x_115_, 1);
lean_inc(v_a_117_);
lean_dec_ref_known(v___x_115_, 2);
v___x_118_ = l_Lean_Fmt_fmt(v___x_108_, v_a_101_, v_a_117_);
if (lean_ptr_tag(v___x_118_) == 0)
{
lean_object* v_a_119_; lean_object* v_a_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_134_; 
v_a_119_ = lean_ctor_get(v___x_118_, 0);
v_a_120_ = lean_ctor_get(v___x_118_, 1);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_118_);
if (v_isSharedCheck_134_ == 0)
{
v___x_122_ = v___x_118_;
v_isShared_123_ = v_isSharedCheck_134_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_a_120_);
lean_inc(v_a_119_);
lean_dec(v___x_118_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_134_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_132_; 
v___x_124_ = lean_unsigned_to_nat(2u);
v___x_125_ = lean_mk_empty_array_with_capacity(v___x_124_);
v___x_126_ = lean_array_push(v___x_125_, v_a_116_);
v___x_127_ = lean_array_push(v___x_126_, v_a_119_);
v___x_128_ = 0;
v___x_129_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_129_, 0, v___x_110_);
lean_ctor_set_uint8(v___x_129_, 1, v___x_128_);
lean_ctor_set_uint8(v___x_129_, 2, v___x_128_);
lean_ctor_set_uint8(v___x_129_, 3, v___x_128_);
v___x_130_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_127_, v___x_129_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 0, v___x_130_);
v___x_132_ = v___x_122_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_a_120_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
else
{
lean_dec(v_a_116_);
return v___x_118_;
}
}
else
{
lean_dec(v___x_108_);
return v___x_115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroAttr___boxed(lean_object* v_x_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Lean_Fmt_fmtMacroAttr(v_x_135_, v_a_136_, v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1(){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_145_ = l_Lean_Fmt_fmtAttribute;
v___x_146_ = ((lean_object*)(l_Lean_Fmt_fmtMacroAttr___closed__1));
v___x_147_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___closed__1));
v___x_148_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_145_, v___x_146_, v___x_147_, v___x_148_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___boxed(lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1();
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExportAttr(lean_object* v_x_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_162_ = ((lean_object*)(l_Lean_Fmt_fmtExportAttr___closed__1));
lean_inc(v_x_159_);
v___x_163_ = l_Lean_Syntax_isOfKind(v_x_159_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; 
lean_dec(v_x_159_);
v___x_164_ = l_Lean_Fmt_Error_partialFormatter;
v___x_165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v_a_161_);
return v___x_165_;
}
else
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_166_ = lean_unsigned_to_nat(1u);
v___x_167_ = l_Lean_Syntax_getArg(v_x_159_, v___x_166_);
v___x_168_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__6));
lean_inc(v___x_167_);
v___x_169_ = l_Lean_Syntax_isOfKind(v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_171_; 
lean_dec(v___x_167_);
lean_dec(v_x_159_);
v___x_170_ = l_Lean_Fmt_Error_partialFormatter;
v___x_171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
lean_ctor_set(v___x_171_, 1, v_a_161_);
return v___x_171_;
}
else
{
lean_object* v___x_172_; lean_object* v_exportTk_173_; lean_object* v___x_174_; 
v___x_172_ = lean_unsigned_to_nat(0u);
v_exportTk_173_ = l_Lean_Syntax_getArg(v_x_159_, v___x_172_);
lean_dec(v_x_159_);
v___x_174_ = l_Lean_Fmt_fmt(v_exportTk_173_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_174_) == 0)
{
lean_object* v_a_175_; lean_object* v_a_176_; lean_object* v___x_177_; 
v_a_175_ = lean_ctor_get(v___x_174_, 0);
lean_inc(v_a_175_);
v_a_176_ = lean_ctor_get(v___x_174_, 1);
lean_inc(v_a_176_);
lean_dec_ref_known(v___x_174_, 2);
v___x_177_ = l_Lean_Fmt_fmt(v___x_167_, v_a_160_, v_a_176_);
if (lean_ptr_tag(v___x_177_) == 0)
{
lean_object* v_a_178_; lean_object* v_a_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_193_; 
v_a_178_ = lean_ctor_get(v___x_177_, 0);
v_a_179_ = lean_ctor_get(v___x_177_, 1);
v_isSharedCheck_193_ = !lean_is_exclusive(v___x_177_);
if (v_isSharedCheck_193_ == 0)
{
v___x_181_ = v___x_177_;
v_isShared_182_ = v_isSharedCheck_193_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_a_179_);
lean_inc(v_a_178_);
lean_dec(v___x_177_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_193_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_183_ = lean_unsigned_to_nat(2u);
v___x_184_ = lean_mk_empty_array_with_capacity(v___x_183_);
v___x_185_ = lean_array_push(v___x_184_, v_a_175_);
v___x_186_ = lean_array_push(v___x_185_, v_a_178_);
v___x_187_ = 0;
v___x_188_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_188_, 0, v___x_169_);
lean_ctor_set_uint8(v___x_188_, 1, v___x_187_);
lean_ctor_set_uint8(v___x_188_, 2, v___x_187_);
lean_ctor_set_uint8(v___x_188_, 3, v___x_187_);
v___x_189_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_186_, v___x_188_);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_189_);
v___x_191_ = v___x_181_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_a_179_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
else
{
lean_dec(v_a_175_);
return v___x_177_;
}
}
else
{
lean_dec(v___x_167_);
return v___x_174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExportAttr___boxed(lean_object* v_x_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Fmt_fmtExportAttr(v_x_194_, v_a_195_, v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1(){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_204_ = l_Lean_Fmt_fmtAttribute;
v___x_205_ = ((lean_object*)(l_Lean_Fmt_fmtExportAttr___closed__1));
v___x_206_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___closed__1));
v___x_207_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExportAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_204_, v___x_205_, v___x_206_, v___x_207_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___boxed(lean_object* v_a_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1();
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRecursorAttr(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lean_Fmt_fmtRecursorAttr___closed__1));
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
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_228_ = lean_unsigned_to_nat(1u);
v___x_229_ = l_Lean_Syntax_getArg(v_x_221_, v___x_228_);
v___x_230_ = ((lean_object*)(l_Lean_Fmt_fmtRecursorAttr___closed__3));
lean_inc(v___x_229_);
v___x_231_ = l_Lean_Syntax_isOfKind(v___x_229_, v___x_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; 
lean_dec(v___x_229_);
lean_dec(v_x_221_);
v___x_232_ = l_Lean_Fmt_Error_partialFormatter;
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v_a_223_);
return v___x_233_;
}
else
{
lean_object* v___x_234_; lean_object* v_recursorTk_235_; lean_object* v___x_236_; 
v___x_234_ = lean_unsigned_to_nat(0u);
v_recursorTk_235_ = l_Lean_Syntax_getArg(v_x_221_, v___x_234_);
lean_dec(v_x_221_);
v___x_236_ = l_Lean_Fmt_fmt(v_recursorTk_235_, v_a_222_, v_a_223_);
if (lean_ptr_tag(v___x_236_) == 0)
{
lean_object* v_a_237_; lean_object* v_a_238_; lean_object* v___x_239_; 
v_a_237_ = lean_ctor_get(v___x_236_, 0);
lean_inc(v_a_237_);
v_a_238_ = lean_ctor_get(v___x_236_, 1);
lean_inc(v_a_238_);
lean_dec_ref_known(v___x_236_, 2);
v___x_239_ = l_Lean_Fmt_fmt(v___x_229_, v_a_222_, v_a_238_);
if (lean_ptr_tag(v___x_239_) == 0)
{
lean_object* v_a_240_; lean_object* v_a_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_255_; 
v_a_240_ = lean_ctor_get(v___x_239_, 0);
v_a_241_ = lean_ctor_get(v___x_239_, 1);
v_isSharedCheck_255_ = !lean_is_exclusive(v___x_239_);
if (v_isSharedCheck_255_ == 0)
{
v___x_243_ = v___x_239_;
v_isShared_244_ = v_isSharedCheck_255_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_a_241_);
lean_inc(v_a_240_);
lean_dec(v___x_239_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_255_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_245_ = lean_unsigned_to_nat(2u);
v___x_246_ = lean_mk_empty_array_with_capacity(v___x_245_);
v___x_247_ = lean_array_push(v___x_246_, v_a_237_);
v___x_248_ = lean_array_push(v___x_247_, v_a_240_);
v___x_249_ = 0;
v___x_250_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_250_, 0, v___x_231_);
lean_ctor_set_uint8(v___x_250_, 1, v___x_249_);
lean_ctor_set_uint8(v___x_250_, 2, v___x_249_);
lean_ctor_set_uint8(v___x_250_, 3, v___x_249_);
v___x_251_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_248_, v___x_250_);
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 0, v___x_251_);
v___x_253_ = v___x_243_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_a_241_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
else
{
lean_dec(v_a_237_);
return v___x_239_;
}
}
else
{
lean_dec(v___x_229_);
return v___x_236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRecursorAttr___boxed(lean_object* v_x_256_, lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Fmt_fmtRecursorAttr(v_x_256_, v_a_257_, v_a_258_);
lean_dec_ref(v_a_257_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1(){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_266_ = l_Lean_Fmt_fmtAttribute;
v___x_267_ = ((lean_object*)(l_Lean_Fmt_fmtRecursorAttr___closed__1));
v___x_268_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___closed__1));
v___x_269_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRecursorAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_266_, v___x_267_, v___x_268_, v___x_269_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___boxed(lean_object* v_a_272_){
_start:
{
lean_object* v_res_273_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1();
v_res_273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_273_, 0, _res.v0);
}
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAttr(lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = l_Lean_Fmt_fmtAtomic(v_a_274_, v_a_275_, v_a_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAttr___boxed(lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Lean_Fmt_fmtClassAttr(v_a_278_, v_a_279_, v_a_280_);
lean_dec_ref(v_a_279_);
return v_res_281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1(){
_start:
{
lean_object* v___f_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___f_295_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__0));
v___x_296_ = l_Lean_Fmt_fmtAttribute;
v___x_297_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__2));
v___x_298_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_296_, v___x_297_, v___x_298_, v___f_295_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___boxed(lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1();
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstanceAttr(lean_object* v_x_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_312_; uint8_t v___x_313_; lean_object* v___y_315_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v___y_318_; 
v___x_312_ = ((lean_object*)(l_Lean_Fmt_fmtInstanceAttr___closed__1));
lean_inc(v_x_309_);
v___x_313_ = l_Lean_Syntax_isOfKind(v_x_309_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_336_; lean_object* v___x_337_; 
lean_dec(v_x_309_);
v___x_336_ = l_Lean_Fmt_Error_partialFormatter;
v___x_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v_a_311_);
return v___x_337_;
}
else
{
lean_object* v___x_338_; lean_object* v_instanceTk_339_; lean_object* v_prio_x3f_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_338_ = lean_unsigned_to_nat(0u);
v_instanceTk_339_ = l_Lean_Syntax_getArg(v_x_309_, v___x_338_);
v___x_358_ = lean_unsigned_to_nat(1u);
v___x_359_ = l_Lean_Syntax_getArg(v_x_309_, v___x_358_);
lean_dec(v_x_309_);
v___x_360_ = l_Lean_Syntax_isNone(v___x_359_);
if (v___x_360_ == 0)
{
uint8_t v___x_361_; 
lean_inc(v___x_359_);
v___x_361_ = l_Lean_Syntax_matchesNull(v___x_359_, v___x_358_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; lean_object* v___x_363_; 
lean_dec(v___x_359_);
lean_dec(v_instanceTk_339_);
v___x_362_ = l_Lean_Fmt_Error_partialFormatter;
v___x_363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_362_);
lean_ctor_set(v___x_363_, 1, v_a_311_);
return v___x_363_;
}
else
{
lean_object* v_prio_x3f_364_; lean_object* v___x_365_; 
v_prio_x3f_364_ = l_Lean_Syntax_getArg(v___x_359_, v___x_338_);
lean_dec(v___x_359_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v_prio_x3f_364_);
v_prio_x3f_341_ = v___x_365_;
v___y_342_ = v_a_310_;
v___y_343_ = v_a_311_;
goto v___jp_340_;
}
}
else
{
lean_object* v___x_366_; 
lean_dec(v___x_359_);
v___x_366_ = lean_box(0);
v_prio_x3f_341_ = v___x_366_;
v___y_342_ = v_a_310_;
v___y_343_ = v_a_311_;
goto v___jp_340_;
}
v___jp_340_:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_Fmt_fmt(v_instanceTk_339_, v___y_342_, v___y_343_);
if (lean_ptr_tag(v___x_344_) == 0)
{
if (!lean_is_scalar(v_prio_x3f_341_))
{
lean_object* v_a_348_; lean_object* v_a_349_; lean_object* v_val_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_357_; 
v_a_348_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_348_);
v_a_349_ = lean_ctor_get(v___x_344_, 1);
lean_inc(v_a_349_);
lean_dec_ref_known(v___x_344_, 2);
v_val_350_ = lean_ctor_get(v_prio_x3f_341_, 0);
v_isSharedCheck_357_ = !lean_is_exclusive(v_prio_x3f_341_);
if (v_isSharedCheck_357_ == 0)
{
v___x_352_ = v_prio_x3f_341_;
v_isShared_353_ = v_isSharedCheck_357_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_val_350_);
lean_dec(v_prio_x3f_341_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_357_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_355_; 
if (v_isShared_353_ == 0)
{
v___x_355_ = v___x_352_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v_val_350_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
v___y_315_ = v_a_348_;
v___y_316_ = v_a_349_;
v___y_317_ = v___y_342_;
v___y_318_ = v___x_355_;
goto v___jp_314_;
}
}
}
else
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_347_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_345_);
v_a_346_ = lean_ctor_get(v___x_344_, 1);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_344_, 2);
v___x_347_ = lean_box(0);
v___y_315_ = v_a_345_;
v___y_316_ = v_a_346_;
v___y_317_ = v___y_342_;
v___y_318_ = v___x_347_;
goto v___jp_314_;
}
}
else
{
lean_dec(v_prio_x3f_341_);
return v___x_344_;
}
}
}
v___jp_314_:
{
lean_object* v___x_319_; 
v___x_319_ = l_Lean_Fmt_fmt_x3f(v___y_318_, v___y_317_, v___y_316_);
if (lean_ptr_tag(v___x_319_) == 0)
{
lean_object* v_a_320_; lean_object* v_a_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_335_; 
v_a_320_ = lean_ctor_get(v___x_319_, 0);
v_a_321_ = lean_ctor_get(v___x_319_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_335_ == 0)
{
v___x_323_ = v___x_319_;
v_isShared_324_ = v_isSharedCheck_335_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_a_321_);
lean_inc(v_a_320_);
lean_dec(v___x_319_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_335_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; uint8_t v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_333_; 
v___x_325_ = lean_unsigned_to_nat(2u);
v___x_326_ = lean_mk_empty_array_with_capacity(v___x_325_);
v___x_327_ = lean_array_push(v___x_326_, v___y_315_);
v___x_328_ = lean_array_push(v___x_327_, v_a_320_);
v___x_329_ = 0;
v___x_330_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_330_, 0, v___x_313_);
lean_ctor_set_uint8(v___x_330_, 1, v___x_329_);
lean_ctor_set_uint8(v___x_330_, 2, v___x_329_);
lean_ctor_set_uint8(v___x_330_, 3, v___x_329_);
v___x_331_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_328_, v___x_330_);
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 0, v___x_331_);
v___x_333_ = v___x_323_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_a_321_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
else
{
lean_dec_ref(v___y_315_);
return v___x_319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstanceAttr___boxed(lean_object* v_x_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Lean_Fmt_fmtInstanceAttr(v_x_367_, v_a_368_, v_a_369_);
lean_dec_ref(v_a_368_);
return v_res_370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1(){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_377_ = l_Lean_Fmt_fmtAttribute;
v___x_378_ = ((lean_object*)(l_Lean_Fmt_fmtInstanceAttr___closed__1));
v___x_379_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___closed__1));
v___x_380_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInstanceAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_377_, v___x_378_, v___x_379_, v___x_380_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___boxed(lean_object* v_a_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1();
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr(lean_object* v_x_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_394_; uint8_t v___x_395_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; 
v___x_394_ = ((lean_object*)(l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1));
lean_inc(v_x_391_);
v___x_395_ = l_Lean_Syntax_isOfKind(v_x_391_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; 
lean_dec(v_x_391_);
v___x_418_ = l_Lean_Fmt_Error_partialFormatter;
v___x_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
lean_ctor_set(v___x_419_, 1, v_a_393_);
return v___x_419_;
}
else
{
lean_object* v___x_420_; lean_object* v_instanceTk_421_; lean_object* v_prio_x3f_423_; lean_object* v___y_424_; lean_object* v___y_425_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_420_ = lean_unsigned_to_nat(0u);
v_instanceTk_421_ = l_Lean_Syntax_getArg(v_x_391_, v___x_420_);
v___x_440_ = lean_unsigned_to_nat(1u);
v___x_441_ = l_Lean_Syntax_getArg(v_x_391_, v___x_440_);
lean_dec(v_x_391_);
v___x_442_ = l_Lean_Syntax_isNone(v___x_441_);
if (v___x_442_ == 0)
{
uint8_t v___x_443_; 
lean_inc(v___x_441_);
v___x_443_ = l_Lean_Syntax_matchesNull(v___x_441_, v___x_440_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v___x_441_);
lean_dec(v_instanceTk_421_);
v___x_444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v_a_393_);
return v___x_445_;
}
else
{
lean_object* v_prio_x3f_446_; lean_object* v___x_447_; 
v_prio_x3f_446_ = l_Lean_Syntax_getArg(v___x_441_, v___x_420_);
lean_dec(v___x_441_);
v___x_447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_447_, 0, v_prio_x3f_446_);
v_prio_x3f_423_ = v___x_447_;
v___y_424_ = v_a_392_;
v___y_425_ = v_a_393_;
goto v___jp_422_;
}
}
else
{
lean_object* v___x_448_; 
lean_dec(v___x_441_);
v___x_448_ = lean_box(0);
v_prio_x3f_423_ = v___x_448_;
v___y_424_ = v_a_392_;
v___y_425_ = v_a_393_;
goto v___jp_422_;
}
v___jp_422_:
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_Fmt_fmt(v_instanceTk_421_, v___y_424_, v___y_425_);
if (lean_ptr_tag(v___x_426_) == 0)
{
if (!lean_is_scalar(v_prio_x3f_423_))
{
lean_object* v_a_430_; lean_object* v_a_431_; lean_object* v_val_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_439_; 
v_a_430_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_430_);
v_a_431_ = lean_ctor_get(v___x_426_, 1);
lean_inc(v_a_431_);
lean_dec_ref_known(v___x_426_, 2);
v_val_432_ = lean_ctor_get(v_prio_x3f_423_, 0);
v_isSharedCheck_439_ = !lean_is_exclusive(v_prio_x3f_423_);
if (v_isSharedCheck_439_ == 0)
{
v___x_434_ = v_prio_x3f_423_;
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_val_432_);
lean_dec(v_prio_x3f_423_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v_val_432_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
v___y_397_ = v___y_424_;
v___y_398_ = v_a_430_;
v___y_399_ = v_a_431_;
v___y_400_ = v___x_437_;
goto v___jp_396_;
}
}
}
else
{
lean_object* v_a_427_; lean_object* v_a_428_; lean_object* v___x_429_; 
v_a_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_427_);
v_a_428_ = lean_ctor_get(v___x_426_, 1);
lean_inc(v_a_428_);
lean_dec_ref_known(v___x_426_, 2);
v___x_429_ = lean_box(0);
v___y_397_ = v___y_424_;
v___y_398_ = v_a_427_;
v___y_399_ = v_a_428_;
v___y_400_ = v___x_429_;
goto v___jp_396_;
}
}
else
{
lean_dec(v_prio_x3f_423_);
return v___x_426_;
}
}
}
v___jp_396_:
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_Fmt_fmt_x3f(v___y_400_, v___y_397_, v___y_399_);
if (lean_ptr_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_417_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
v_a_403_ = lean_ctor_get(v___x_401_, 1);
v_isSharedCheck_417_ = !lean_is_exclusive(v___x_401_);
if (v_isSharedCheck_417_ == 0)
{
v___x_405_ = v___x_401_;
v_isShared_406_ = v_isSharedCheck_417_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_inc(v_a_402_);
lean_dec(v___x_401_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_417_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_415_; 
v___x_407_ = lean_unsigned_to_nat(2u);
v___x_408_ = lean_mk_empty_array_with_capacity(v___x_407_);
v___x_409_ = lean_array_push(v___x_408_, v___y_398_);
v___x_410_ = lean_array_push(v___x_409_, v_a_402_);
v___x_411_ = 0;
v___x_412_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_412_, 0, v___x_395_);
lean_ctor_set_uint8(v___x_412_, 1, v___x_411_);
lean_ctor_set_uint8(v___x_412_, 2, v___x_411_);
lean_ctor_set_uint8(v___x_412_, 3, v___x_411_);
v___x_413_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_410_, v___x_412_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 0, v___x_413_);
v___x_415_ = v___x_405_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_a_403_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
return v___x_415_;
}
}
}
else
{
lean_dec_ref(v___y_398_);
return v___x_401_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefaultInstanceAttr___boxed(lean_object* v_x_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Lean_Fmt_fmtDefaultInstanceAttr(v_x_449_, v_a_450_, v_a_451_);
lean_dec_ref(v_a_450_);
return v_res_452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1(){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_459_ = l_Lean_Fmt_fmtAttribute;
v___x_460_ = ((lean_object*)(l_Lean_Fmt_fmtDefaultInstanceAttr___closed__1));
v___x_461_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___closed__1));
v___x_462_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDefaultInstanceAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_459_, v___x_460_, v___x_461_, v___x_462_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___boxed(lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1();
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecializeAttr(lean_object* v_x_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = ((lean_object*)(l_Lean_Fmt_fmtSpecializeAttr___closed__1));
lean_inc(v_x_473_);
v___x_477_ = l_Lean_Syntax_isOfKind(v_x_473_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
lean_dec(v_x_473_);
v___x_478_ = l_Lean_Fmt_Error_partialFormatter;
v___x_479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v_a_475_);
return v___x_479_;
}
else
{
lean_object* v___x_480_; lean_object* v_specializeTk_481_; lean_object* v___x_482_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v_specializeTk_481_ = l_Lean_Syntax_getArg(v_x_473_, v___x_480_);
v___x_482_ = l_Lean_Fmt_fmt(v_specializeTk_481_, v_a_474_, v_a_475_);
if (lean_ptr_tag(v___x_482_) == 0)
{
lean_object* v_a_483_; lean_object* v_a_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v_args_487_; lean_object* v___x_488_; 
v_a_483_ = lean_ctor_get(v___x_482_, 0);
lean_inc(v_a_483_);
v_a_484_ = lean_ctor_get(v___x_482_, 1);
lean_inc(v_a_484_);
lean_dec_ref_known(v___x_482_, 2);
v___x_485_ = lean_unsigned_to_nat(1u);
v___x_486_ = l_Lean_Syntax_getArg(v_x_473_, v___x_485_);
lean_dec(v_x_473_);
v_args_487_ = l_Lean_Syntax_getArgs(v___x_486_);
lean_dec(v___x_486_);
v___x_488_ = l_Lean_Fmt_fmtArray___redArg(v_args_487_, v_a_474_, v_a_484_);
if (lean_ptr_tag(v___x_488_) == 0)
{
lean_object* v_a_489_; lean_object* v_a_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_503_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
v_a_490_ = lean_ctor_get(v___x_488_, 1);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_488_);
if (v_isSharedCheck_503_ == 0)
{
v___x_492_ = v___x_488_;
v_isShared_493_ = v_isSharedCheck_503_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_a_490_);
lean_inc(v_a_489_);
lean_dec(v___x_488_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_503_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_501_; 
v___x_494_ = lean_mk_empty_array_with_capacity(v___x_485_);
v___x_495_ = lean_array_push(v___x_494_, v_a_483_);
v___x_496_ = l_Array_append___redArg(v___x_495_, v_a_489_);
lean_dec(v_a_489_);
v___x_497_ = 0;
v___x_498_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_498_, 0, v___x_477_);
lean_ctor_set_uint8(v___x_498_, 1, v___x_497_);
lean_ctor_set_uint8(v___x_498_, 2, v___x_497_);
lean_ctor_set_uint8(v___x_498_, 3, v___x_497_);
v___x_499_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_496_, v___x_498_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 0, v___x_499_);
v___x_501_ = v___x_492_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_499_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_a_490_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
else
{
lean_object* v_a_504_; lean_object* v_a_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_512_; 
lean_dec(v_a_483_);
v_a_504_ = lean_ctor_get(v___x_488_, 0);
v_a_505_ = lean_ctor_get(v___x_488_, 1);
v_isSharedCheck_512_ = !lean_is_exclusive(v___x_488_);
if (v_isSharedCheck_512_ == 0)
{
v___x_507_ = v___x_488_;
v_isShared_508_ = v_isSharedCheck_512_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_a_505_);
lean_inc(v_a_504_);
lean_dec(v___x_488_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_512_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_510_; 
if (v_isShared_508_ == 0)
{
v___x_510_ = v___x_507_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_a_504_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_a_505_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
}
else
{
lean_dec(v_x_473_);
return v___x_482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecializeAttr___boxed(lean_object* v_x_513_, lean_object* v_a_514_, lean_object* v_a_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_Fmt_fmtSpecializeAttr(v_x_513_, v_a_514_, v_a_515_);
lean_dec_ref(v_a_514_);
return v_res_516_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1(){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_523_ = l_Lean_Fmt_fmtAttribute;
v___x_524_ = ((lean_object*)(l_Lean_Fmt_fmtSpecializeAttr___closed__1));
v___x_525_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___closed__1));
v___x_526_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSpecializeAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_523_, v___x_524_, v___x_525_, v___x_526_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___boxed(lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1();
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternEntry(lean_object* v_x_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v___x_543_; uint8_t v___x_544_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_576_; lean_object* v_inlineTk_x3f_577_; lean_object* v___y_578_; lean_object* v___y_579_; 
v___x_543_ = ((lean_object*)(l_Lean_Fmt_fmtExternEntry___closed__1));
lean_inc(v_x_540_);
v___x_544_ = l_Lean_Syntax_isOfKind(v_x_540_, v___x_543_);
if (v___x_544_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; 
lean_dec(v_x_540_);
v___x_595_ = l_Lean_Fmt_Error_partialFormatter;
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v_a_542_);
return v___x_596_;
}
else
{
lean_object* v___x_597_; lean_object* v_id_x3f_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___x_611_; uint8_t v___x_612_; 
v___x_597_ = lean_unsigned_to_nat(0u);
v___x_611_ = l_Lean_Syntax_getArg(v_x_540_, v___x_597_);
v___x_612_ = l_Lean_Syntax_isNone(v___x_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_613_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_611_);
v___x_614_ = l_Lean_Syntax_matchesNull(v___x_611_, v___x_613_);
if (v___x_614_ == 0)
{
lean_object* v___x_615_; lean_object* v___x_616_; 
lean_dec(v___x_611_);
lean_dec(v_x_540_);
v___x_615_ = l_Lean_Fmt_Error_partialFormatter;
v___x_616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
lean_ctor_set(v___x_616_, 1, v_a_542_);
return v___x_616_;
}
else
{
lean_object* v_id_x3f_617_; lean_object* v___x_618_; 
v_id_x3f_617_ = l_Lean_Syntax_getArg(v___x_611_, v___x_597_);
lean_dec(v___x_611_);
v___x_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_618_, 0, v_id_x3f_617_);
v_id_x3f_599_ = v___x_618_;
v___y_600_ = v_a_541_;
v___y_601_ = v_a_542_;
goto v___jp_598_;
}
}
else
{
lean_object* v___x_619_; 
lean_dec(v___x_611_);
v___x_619_ = lean_box(0);
v_id_x3f_599_ = v___x_619_;
v___y_600_ = v_a_541_;
v___y_601_ = v_a_542_;
goto v___jp_598_;
}
v___jp_598_:
{
lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = lean_unsigned_to_nat(1u);
v___x_603_ = l_Lean_Syntax_getArg(v_x_540_, v___x_602_);
v___x_604_ = l_Lean_Syntax_isNone(v___x_603_);
if (v___x_604_ == 0)
{
uint8_t v___x_605_; 
lean_inc(v___x_603_);
v___x_605_ = l_Lean_Syntax_matchesNull(v___x_603_, v___x_602_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; lean_object* v___x_607_; 
lean_dec(v___x_603_);
lean_dec(v_id_x3f_599_);
lean_dec(v_x_540_);
v___x_606_ = l_Lean_Fmt_Error_partialFormatter;
v___x_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
lean_ctor_set(v___x_607_, 1, v___y_601_);
return v___x_607_;
}
else
{
lean_object* v_inlineTk_x3f_608_; lean_object* v___x_609_; 
v_inlineTk_x3f_608_ = l_Lean_Syntax_getArg(v___x_603_, v___x_597_);
lean_dec(v___x_603_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v_inlineTk_x3f_608_);
v___y_576_ = v_id_x3f_599_;
v_inlineTk_x3f_577_ = v___x_609_;
v___y_578_ = v___y_600_;
v___y_579_ = v___y_601_;
goto v___jp_575_;
}
}
else
{
lean_object* v___x_610_; 
lean_dec(v___x_603_);
v___x_610_ = lean_box(0);
v___y_576_ = v_id_x3f_599_;
v_inlineTk_x3f_577_ = v___x_610_;
v___y_578_ = v___y_600_;
v___y_579_ = v___y_601_;
goto v___jp_575_;
}
}
}
v___jp_545_:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_Fmt_fmt_x3f(v___y_550_, v___y_548_, v___y_549_);
if (lean_ptr_tag(v___x_551_) == 0)
{
lean_object* v_a_552_; lean_object* v_a_553_; lean_object* v___x_554_; 
v_a_552_ = lean_ctor_get(v___x_551_, 0);
lean_inc(v_a_552_);
v_a_553_ = lean_ctor_get(v___x_551_, 1);
lean_inc(v_a_553_);
lean_dec_ref_known(v___x_551_, 2);
v___x_554_ = l_Lean_Fmt_fmt_x3f(v___y_546_, v___y_548_, v_a_553_);
if (lean_ptr_tag(v___x_554_) == 0)
{
lean_object* v_a_555_; lean_object* v_a_556_; lean_object* v___x_557_; 
v_a_555_ = lean_ctor_get(v___x_554_, 0);
lean_inc(v_a_555_);
v_a_556_ = lean_ctor_get(v___x_554_, 1);
lean_inc(v_a_556_);
lean_dec_ref_known(v___x_554_, 2);
v___x_557_ = l_Lean_Fmt_fmt(v___y_547_, v___y_548_, v_a_556_);
if (lean_ptr_tag(v___x_557_) == 0)
{
lean_object* v_a_558_; lean_object* v_a_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_574_; 
v_a_558_ = lean_ctor_get(v___x_557_, 0);
v_a_559_ = lean_ctor_get(v___x_557_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_574_ == 0)
{
v___x_561_ = v___x_557_;
v_isShared_562_ = v_isSharedCheck_574_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_a_559_);
lean_inc(v_a_558_);
lean_dec(v___x_557_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_574_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_563_ = lean_unsigned_to_nat(3u);
v___x_564_ = lean_mk_empty_array_with_capacity(v___x_563_);
v___x_565_ = lean_array_push(v___x_564_, v_a_552_);
v___x_566_ = lean_array_push(v___x_565_, v_a_555_);
v___x_567_ = lean_array_push(v___x_566_, v_a_558_);
v___x_568_ = 0;
v___x_569_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_569_, 0, v___x_544_);
lean_ctor_set_uint8(v___x_569_, 1, v___x_568_);
lean_ctor_set_uint8(v___x_569_, 2, v___x_568_);
lean_ctor_set_uint8(v___x_569_, 3, v___x_568_);
v___x_570_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_567_, v___x_569_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v___x_570_);
v___x_572_ = v___x_561_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_570_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_a_559_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
else
{
lean_dec(v_a_555_);
lean_dec(v_a_552_);
return v___x_557_;
}
}
else
{
lean_dec(v_a_552_);
lean_dec(v___y_547_);
return v___x_554_;
}
}
else
{
lean_dec(v___y_547_);
lean_dec(v___y_546_);
return v___x_551_;
}
}
v___jp_575_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_580_ = lean_unsigned_to_nat(2u);
v___x_581_ = l_Lean_Syntax_getArg(v_x_540_, v___x_580_);
lean_dec(v_x_540_);
v___x_582_ = ((lean_object*)(l_Lean_Fmt_fmtExternEntry___closed__3));
lean_inc(v___x_581_);
v___x_583_ = l_Lean_Syntax_isOfKind(v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; 
lean_dec(v___x_581_);
lean_dec(v_inlineTk_x3f_577_);
lean_dec(v___y_576_);
v___x_584_ = l_Lean_Fmt_Error_partialFormatter;
v___x_585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v___y_579_);
return v___x_585_;
}
else
{
if (!lean_is_scalar(v___y_576_))
{
lean_object* v_val_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_594_; 
v_val_587_ = lean_ctor_get(v___y_576_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___y_576_);
if (v_isSharedCheck_594_ == 0)
{
v___x_589_ = v___y_576_;
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_val_587_);
lean_dec(v___y_576_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_val_587_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
v___y_546_ = v_inlineTk_x3f_577_;
v___y_547_ = v___x_581_;
v___y_548_ = v___y_578_;
v___y_549_ = v___y_579_;
v___y_550_ = v___x_592_;
goto v___jp_545_;
}
}
}
else
{
lean_object* v___x_586_; 
v___x_586_ = lean_box(0);
v___y_546_ = v_inlineTk_x3f_577_;
v___y_547_ = v___x_581_;
v___y_548_ = v___y_578_;
v___y_549_ = v___y_579_;
v___y_550_ = v___x_586_;
goto v___jp_545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternEntry___boxed(lean_object* v_x_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_Fmt_fmtExternEntry(v_x_620_, v_a_621_, v_a_622_);
lean_dec_ref(v_a_621_);
return v_res_623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1(){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_630_ = l_Lean_Fmt_fmtAttribute;
v___x_631_ = ((lean_object*)(l_Lean_Fmt_fmtExternEntry___closed__1));
v___x_632_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___closed__1));
v___x_633_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExternEntry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_630_, v___x_631_, v___x_632_, v___x_633_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___boxed(lean_object* v_a_636_){
_start:
{
lean_object* v_res_637_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1();
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternAttr(lean_object* v_x_644_, lean_object* v_a_645_, lean_object* v_a_646_){
_start:
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = ((lean_object*)(l_Lean_Fmt_fmtExternAttr___closed__1));
lean_inc(v_x_644_);
v___x_648_ = l_Lean_Syntax_isOfKind(v_x_644_, v___x_647_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_650_; 
lean_dec(v_x_644_);
v___x_649_ = l_Lean_Fmt_Error_partialFormatter;
v___x_650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v_a_646_);
return v___x_650_;
}
else
{
lean_object* v___x_651_; lean_object* v_externTk_652_; lean_object* v___x_653_; 
v___x_651_ = lean_unsigned_to_nat(0u);
v_externTk_652_ = l_Lean_Syntax_getArg(v_x_644_, v___x_651_);
v___x_653_ = l_Lean_Fmt_fmt(v_externTk_652_, v_a_645_, v_a_646_);
if (lean_ptr_tag(v___x_653_) == 0)
{
lean_object* v_a_654_; lean_object* v_a_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v_entries_658_; lean_object* v___x_659_; 
v_a_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc(v_a_654_);
v_a_655_ = lean_ctor_get(v___x_653_, 1);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_653_, 2);
v___x_656_ = lean_unsigned_to_nat(1u);
v___x_657_ = l_Lean_Syntax_getArg(v_x_644_, v___x_656_);
lean_dec(v_x_644_);
v_entries_658_ = l_Lean_Syntax_getArgs(v___x_657_);
lean_dec(v___x_657_);
v___x_659_ = l_Lean_Fmt_fmtArray___redArg(v_entries_658_, v_a_645_, v_a_655_);
if (lean_ptr_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v_a_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_674_; 
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_a_661_ = lean_ctor_get(v___x_659_, 1);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_674_ == 0)
{
v___x_663_ = v___x_659_;
v_isShared_664_ = v_isSharedCheck_674_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_a_661_);
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_674_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_665_ = lean_mk_empty_array_with_capacity(v___x_656_);
v___x_666_ = lean_array_push(v___x_665_, v_a_654_);
v___x_667_ = l_Array_append___redArg(v___x_666_, v_a_660_);
lean_dec(v_a_660_);
v___x_668_ = 0;
v___x_669_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_669_, 0, v___x_648_);
lean_ctor_set_uint8(v___x_669_, 1, v___x_668_);
lean_ctor_set_uint8(v___x_669_, 2, v___x_668_);
lean_ctor_set_uint8(v___x_669_, 3, v___x_668_);
v___x_670_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_667_, v___x_669_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 0, v___x_670_);
v___x_672_ = v___x_663_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_a_661_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
else
{
lean_object* v_a_675_; lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec(v_a_654_);
v_a_675_ = lean_ctor_get(v___x_659_, 0);
v_a_676_ = lean_ctor_get(v___x_659_, 1);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_659_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_inc(v_a_675_);
lean_dec(v___x_659_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_a_675_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_a_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
else
{
lean_dec(v_x_644_);
return v___x_653_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExternAttr___boxed(lean_object* v_x_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Fmt_fmtExternAttr(v_x_684_, v_a_685_, v_a_686_);
lean_dec_ref(v_a_685_);
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1(){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_694_ = l_Lean_Fmt_fmtAttribute;
v___x_695_ = ((lean_object*)(l_Lean_Fmt_fmtExternAttr___closed__1));
v___x_696_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___closed__1));
v___x_697_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExternAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_694_, v___x_695_, v___x_696_, v___x_697_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___boxed(lean_object* v_a_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1();
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticAltAttr(lean_object* v_x_708_, lean_object* v_a_709_, lean_object* v_a_710_){
_start:
{
lean_object* v___x_711_; uint8_t v___x_712_; 
v___x_711_ = ((lean_object*)(l_Lean_Fmt_fmtTacticAltAttr___closed__1));
lean_inc(v_x_708_);
v___x_712_ = l_Lean_Syntax_isOfKind(v_x_708_, v___x_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; lean_object* v___x_714_; 
lean_dec(v_x_708_);
v___x_713_ = l_Lean_Fmt_Error_partialFormatter;
v___x_714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
lean_ctor_set(v___x_714_, 1, v_a_710_);
return v___x_714_;
}
else
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_715_ = lean_unsigned_to_nat(1u);
v___x_716_ = l_Lean_Syntax_getArg(v_x_708_, v___x_715_);
v___x_717_ = ((lean_object*)(l_Lean_Fmt_fmtSimpleAttr___closed__6));
lean_inc(v___x_716_);
v___x_718_ = l_Lean_Syntax_isOfKind(v___x_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; 
lean_dec(v___x_716_);
lean_dec(v_x_708_);
v___x_719_ = l_Lean_Fmt_Error_partialFormatter;
v___x_720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v_a_710_);
return v___x_720_;
}
else
{
lean_object* v___x_721_; lean_object* v_tacticAltTk_722_; lean_object* v___x_723_; 
v___x_721_ = lean_unsigned_to_nat(0u);
v_tacticAltTk_722_ = l_Lean_Syntax_getArg(v_x_708_, v___x_721_);
lean_dec(v_x_708_);
v___x_723_ = l_Lean_Fmt_fmt(v_tacticAltTk_722_, v_a_709_, v_a_710_);
if (lean_ptr_tag(v___x_723_) == 0)
{
lean_object* v_a_724_; lean_object* v_a_725_; lean_object* v___x_726_; 
v_a_724_ = lean_ctor_get(v___x_723_, 0);
lean_inc(v_a_724_);
v_a_725_ = lean_ctor_get(v___x_723_, 1);
lean_inc(v_a_725_);
lean_dec_ref_known(v___x_723_, 2);
v___x_726_ = l_Lean_Fmt_fmt(v___x_716_, v_a_709_, v_a_725_);
if (lean_ptr_tag(v___x_726_) == 0)
{
lean_object* v_a_727_; lean_object* v_a_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_742_; 
v_a_727_ = lean_ctor_get(v___x_726_, 0);
v_a_728_ = lean_ctor_get(v___x_726_, 1);
v_isSharedCheck_742_ = !lean_is_exclusive(v___x_726_);
if (v_isSharedCheck_742_ == 0)
{
v___x_730_ = v___x_726_;
v_isShared_731_ = v_isSharedCheck_742_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_a_728_);
lean_inc(v_a_727_);
lean_dec(v___x_726_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_742_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; uint8_t v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_740_; 
v___x_732_ = lean_unsigned_to_nat(2u);
v___x_733_ = lean_mk_empty_array_with_capacity(v___x_732_);
v___x_734_ = lean_array_push(v___x_733_, v_a_724_);
v___x_735_ = lean_array_push(v___x_734_, v_a_727_);
v___x_736_ = 0;
v___x_737_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_737_, 0, v___x_718_);
lean_ctor_set_uint8(v___x_737_, 1, v___x_736_);
lean_ctor_set_uint8(v___x_737_, 2, v___x_736_);
lean_ctor_set_uint8(v___x_737_, 3, v___x_736_);
v___x_738_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_735_, v___x_737_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 0, v___x_738_);
v___x_740_ = v___x_730_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v_a_728_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
else
{
lean_dec(v_a_724_);
return v___x_726_;
}
}
else
{
lean_dec(v___x_716_);
return v___x_723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticAltAttr___boxed(lean_object* v_x_743_, lean_object* v_a_744_, lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Lean_Fmt_fmtTacticAltAttr(v_x_743_, v_a_744_, v_a_745_);
lean_dec_ref(v_a_744_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1(){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_753_ = l_Lean_Fmt_fmtAttribute;
v___x_754_ = ((lean_object*)(l_Lean_Fmt_fmtTacticAltAttr___closed__1));
v___x_755_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___closed__1));
v___x_756_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticAltAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_753_, v___x_754_, v___x_755_, v___x_756_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___boxed(lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1();
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticTagAttr(lean_object* v_x_767_, lean_object* v_a_768_, lean_object* v_a_769_){
_start:
{
lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = ((lean_object*)(l_Lean_Fmt_fmtTacticTagAttr___closed__1));
lean_inc(v_x_767_);
v___x_771_ = l_Lean_Syntax_isOfKind(v_x_767_, v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; 
lean_dec(v_x_767_);
v___x_772_ = l_Lean_Fmt_Error_partialFormatter;
v___x_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_773_, 0, v___x_772_);
lean_ctor_set(v___x_773_, 1, v_a_769_);
return v___x_773_;
}
else
{
lean_object* v___x_774_; lean_object* v_tacticTagTk_775_; lean_object* v___x_776_; 
v___x_774_ = lean_unsigned_to_nat(0u);
v_tacticTagTk_775_ = l_Lean_Syntax_getArg(v_x_767_, v___x_774_);
v___x_776_ = l_Lean_Fmt_fmt(v_tacticTagTk_775_, v_a_768_, v_a_769_);
if (lean_ptr_tag(v___x_776_) == 0)
{
lean_object* v_a_777_; lean_object* v_a_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v_ids_781_; lean_object* v___x_782_; 
v_a_777_ = lean_ctor_get(v___x_776_, 0);
lean_inc(v_a_777_);
v_a_778_ = lean_ctor_get(v___x_776_, 1);
lean_inc(v_a_778_);
lean_dec_ref_known(v___x_776_, 2);
v___x_779_ = lean_unsigned_to_nat(1u);
v___x_780_ = l_Lean_Syntax_getArg(v_x_767_, v___x_779_);
lean_dec(v_x_767_);
v_ids_781_ = l_Lean_Syntax_getArgs(v___x_780_);
lean_dec(v___x_780_);
v___x_782_ = l_Lean_Fmt_fmtArray___redArg(v_ids_781_, v_a_768_, v_a_778_);
if (lean_ptr_tag(v___x_782_) == 0)
{
lean_object* v_a_783_; lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_797_; 
v_a_783_ = lean_ctor_get(v___x_782_, 0);
v_a_784_ = lean_ctor_get(v___x_782_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_782_);
if (v_isSharedCheck_797_ == 0)
{
v___x_786_ = v___x_782_;
v_isShared_787_ = v_isSharedCheck_797_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_inc(v_a_783_);
lean_dec(v___x_782_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_797_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; uint8_t v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_788_ = lean_mk_empty_array_with_capacity(v___x_779_);
v___x_789_ = lean_array_push(v___x_788_, v_a_777_);
v___x_790_ = l_Array_append___redArg(v___x_789_, v_a_783_);
lean_dec(v_a_783_);
v___x_791_ = 0;
v___x_792_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_792_, 0, v___x_771_);
lean_ctor_set_uint8(v___x_792_, 1, v___x_791_);
lean_ctor_set_uint8(v___x_792_, 2, v___x_791_);
lean_ctor_set_uint8(v___x_792_, 3, v___x_791_);
v___x_793_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_790_, v___x_792_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_793_);
v___x_795_ = v___x_786_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_a_784_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
else
{
lean_object* v_a_798_; lean_object* v_a_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_806_; 
lean_dec(v_a_777_);
v_a_798_ = lean_ctor_get(v___x_782_, 0);
v_a_799_ = lean_ctor_get(v___x_782_, 1);
v_isSharedCheck_806_ = !lean_is_exclusive(v___x_782_);
if (v_isSharedCheck_806_ == 0)
{
v___x_801_ = v___x_782_;
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_a_799_);
lean_inc(v_a_798_);
lean_dec(v___x_782_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_804_; 
if (v_isShared_802_ == 0)
{
v___x_804_ = v___x_801_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_a_798_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_a_799_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
else
{
lean_dec(v_x_767_);
return v___x_776_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticTagAttr___boxed(lean_object* v_x_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_res_810_; 
v_res_810_ = l_Lean_Fmt_fmtTacticTagAttr(v_x_807_, v_a_808_, v_a_809_);
lean_dec_ref(v_a_808_);
return v_res_810_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1(){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_817_ = l_Lean_Fmt_fmtAttribute;
v___x_818_ = ((lean_object*)(l_Lean_Fmt_fmtTacticTagAttr___closed__1));
v___x_819_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___closed__1));
v___x_820_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticTagAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_817_, v___x_818_, v___x_819_, v___x_820_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___boxed(lean_object* v_a_823_){
_start:
{
lean_object* v_res_824_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1();
v_res_824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_824_, 0, _res.v0);
}
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticNameAttr(lean_object* v_x_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = ((lean_object*)(l_Lean_Fmt_fmtTacticNameAttr___closed__1));
lean_inc(v_x_831_);
v___x_835_ = l_Lean_Syntax_isOfKind(v_x_831_, v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; 
lean_dec(v_x_831_);
v___x_836_ = l_Lean_Fmt_Error_partialFormatter;
v___x_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v_a_833_);
return v___x_837_;
}
else
{
lean_object* v___x_838_; lean_object* v_tacticNameTk_839_; lean_object* v___x_840_; 
v___x_838_ = lean_unsigned_to_nat(0u);
v_tacticNameTk_839_ = l_Lean_Syntax_getArg(v_x_831_, v___x_838_);
v___x_840_ = l_Lean_Fmt_fmt(v_tacticNameTk_839_, v_a_832_, v_a_833_);
if (lean_ptr_tag(v___x_840_) == 0)
{
lean_object* v_a_841_; lean_object* v_a_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v_a_841_ = lean_ctor_get(v___x_840_, 0);
lean_inc(v_a_841_);
v_a_842_ = lean_ctor_get(v___x_840_, 1);
lean_inc(v_a_842_);
lean_dec_ref_known(v___x_840_, 2);
v___x_843_ = lean_unsigned_to_nat(1u);
v___x_844_ = l_Lean_Syntax_getArg(v_x_831_, v___x_843_);
lean_dec(v_x_831_);
v___x_845_ = l_Lean_Fmt_fmt(v___x_844_, v_a_832_, v_a_842_);
if (lean_ptr_tag(v___x_845_) == 0)
{
lean_object* v_a_846_; lean_object* v_a_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_861_; 
v_a_846_ = lean_ctor_get(v___x_845_, 0);
v_a_847_ = lean_ctor_get(v___x_845_, 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_861_ == 0)
{
v___x_849_ = v___x_845_;
v_isShared_850_ = v_isSharedCheck_861_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_a_847_);
lean_inc(v_a_846_);
lean_dec(v___x_845_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_861_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_851_ = lean_unsigned_to_nat(2u);
v___x_852_ = lean_mk_empty_array_with_capacity(v___x_851_);
v___x_853_ = lean_array_push(v___x_852_, v_a_841_);
v___x_854_ = lean_array_push(v___x_853_, v_a_846_);
v___x_855_ = 0;
v___x_856_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_856_, 0, v___x_835_);
lean_ctor_set_uint8(v___x_856_, 1, v___x_855_);
lean_ctor_set_uint8(v___x_856_, 2, v___x_855_);
lean_ctor_set_uint8(v___x_856_, 3, v___x_855_);
v___x_857_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_854_, v___x_856_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 0, v___x_857_);
v___x_859_ = v___x_849_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v_a_847_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
else
{
lean_dec(v_a_841_);
return v___x_845_;
}
}
else
{
lean_dec(v_x_831_);
return v___x_840_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticNameAttr___boxed(lean_object* v_x_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Fmt_fmtTacticNameAttr(v_x_862_, v_a_863_, v_a_864_);
lean_dec_ref(v_a_863_);
return v_res_865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1(){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_872_ = l_Lean_Fmt_fmtAttribute;
v___x_873_ = ((lean_object*)(l_Lean_Fmt_fmtTacticNameAttr___closed__1));
v___x_874_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___closed__1));
v___x_875_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticNameAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_872_, v___x_873_, v___x_874_, v___x_875_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___boxed(lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1();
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
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSimpleAttr___regBuiltin_Lean_Fmt_fmtSimpleAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtMacroAttr___regBuiltin_Lean_Fmt_fmtMacroAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExportAttr___regBuiltin_Lean_Fmt_fmtExportAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtRecursorAttr___regBuiltin_Lean_Fmt_fmtRecursorAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtClassAttr___regBuiltin_Lean_Fmt_fmtClassAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtInstanceAttr___regBuiltin_Lean_Fmt_fmtInstanceAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtDefaultInstanceAttr___regBuiltin_Lean_Fmt_fmtDefaultInstanceAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtSpecializeAttr___regBuiltin_Lean_Fmt_fmtSpecializeAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternEntry___regBuiltin_Lean_Fmt_fmtExternEntry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtExternAttr___regBuiltin_Lean_Fmt_fmtExternAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticAltAttr___regBuiltin_Lean_Fmt_fmtTacticAltAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticTagAttr___regBuiltin_Lean_Fmt_fmtTacticTagAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Attr_0__Lean_Fmt_fmtTacticNameAttr___regBuiltin_Lean_Fmt_fmtTacticNameAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Attr(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Attr(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Attr(builtin);
}
#ifdef __cplusplus
}
#endif
