// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Extra
// Imports: public import Lean.Parser.Extra public import Lean.Fmt.FmtM.Basic meta import Lean.Parser.Term meta import Lean.Parser.Extra import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtHygieneInfo"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(81, 189, 38, 78, 229, 17, 48, 25)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHexnum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHexnum___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtHexnum"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(94, 96, 113, 91, 33, 239, 127, 151)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRegisterParserAlias___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "termRegister_parser_alias(Kind:=_)______"};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterParserAlias___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterParserAlias___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 135, 36, 196, 99, 128, 246, 50)}};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterParserAlias___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterParserAlias___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterParserAlias___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterParserAlias___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterParserAlias___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterParserAlias___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__6_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtRegisterParserAlias___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtRegisterParserAlias___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterParserAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterParserAlias___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtRegisterParserAlias"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 227, 122, 147, 178, 224, 129, 58)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo___redArg(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_3_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v_a_1_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo(lean_object* v_x_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = l_Lean_Fmt_fmtHygieneInfo___redArg(v_a_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHygieneInfo___boxed(lean_object* v_x_8_, lean_object* v_a_9_, lean_object* v_a_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Fmt_fmtHygieneInfo(v_x_8_, v_a_9_, v_a_10_);
lean_dec_ref(v_a_9_);
lean_dec(v_x_8_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1(){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_23_ = l_Lean_Fmt_fmtAttribute;
v___x_24_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__1));
v___x_25_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___closed__5));
v___x_26_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtHygieneInfo___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_23_, v___x_24_, v___x_25_, v___x_26_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___boxed(lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1();
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHexnum(lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_Fmt_fmtAtomic(v_a_31_, v_a_32_, v_a_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHexnum___boxed(lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l_Lean_Fmt_fmtHexnum(v_a_35_, v_a_36_, v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1(){
_start:
{
lean_object* v___f_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___f_49_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__0));
v___x_50_ = l_Lean_Fmt_fmtAttribute;
v___x_51_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__2));
v___x_52_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_50_, v___x_51_, v___x_52_, v___f_49_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___boxed(lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1();
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterParserAlias(lean_object* v_x_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v___x_73_; uint8_t v___x_74_; lean_object* v___y_76_; lean_object* v___y_77_; lean_object* v___y_78_; lean_object* v___y_79_; lean_object* v___y_80_; lean_object* v___y_81_; lean_object* v___y_82_; lean_object* v___y_108_; lean_object* v___y_109_; lean_object* v___y_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v___y_113_; lean_object* v___y_114_; lean_object* v___y_133_; lean_object* v___y_134_; lean_object* v___y_135_; lean_object* v___y_136_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v___y_139_; lean_object* v___y_140_; lean_object* v___y_141_; lean_object* v___y_142_; lean_object* v___y_143_; 
v___x_73_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterParserAlias___closed__1));
lean_inc(v_x_70_);
v___x_74_ = l_Lean_Syntax_isOfKind(v_x_70_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; 
lean_dec(v_x_70_);
v___x_158_ = l_Lean_Fmt_Error_partialFormatter;
v___x_159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
lean_ctor_set(v___x_159_, 1, v_a_72_);
return v___x_159_;
}
else
{
lean_object* v___x_160_; lean_object* v_registerTk_161_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v___y_168_; lean_object* v___y_169_; lean_object* v_info_x3f_170_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___x_187_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v___y_193_; lean_object* v_aliasName_x3f_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v_lbTk_x3f_213_; lean_object* v_kindTk_x3f_214_; lean_object* v_colonEqTk_x3f_215_; lean_object* v_kind_x3f_216_; lean_object* v_rbTk_x3f_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_160_ = lean_unsigned_to_nat(0u);
v_registerTk_161_ = l_Lean_Syntax_getArg(v_x_70_, v___x_160_);
v___x_187_ = lean_unsigned_to_nat(1u);
v___x_233_ = l_Lean_Syntax_getArg(v_x_70_, v___x_187_);
v___x_234_ = l_Lean_Syntax_isNone(v___x_233_);
if (v___x_234_ == 0)
{
uint8_t v___x_235_; 
lean_inc(v___x_233_);
v___x_235_ = l_Lean_Syntax_matchesNull(v___x_233_, v___x_187_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_237_; 
lean_dec(v___x_233_);
lean_dec(v_registerTk_161_);
lean_dec(v_x_70_);
v___x_236_ = l_Lean_Fmt_Error_partialFormatter;
v___x_237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v_a_72_);
return v___x_237_;
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_238_ = l_Lean_Syntax_getArg(v___x_233_, v___x_160_);
lean_dec(v___x_233_);
v___x_239_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterParserAlias___closed__7));
lean_inc(v___x_238_);
v___x_240_ = l_Lean_Syntax_isOfKind(v___x_238_, v___x_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; lean_object* v___x_242_; 
lean_dec(v___x_238_);
lean_dec(v_registerTk_161_);
lean_dec(v_x_70_);
v___x_241_ = l_Lean_Fmt_Error_partialFormatter;
v___x_242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v_a_72_);
return v___x_242_;
}
else
{
lean_object* v_lbTk_x3f_243_; lean_object* v_kindTk_x3f_244_; lean_object* v___x_245_; lean_object* v_colonEqTk_x3f_246_; lean_object* v___x_247_; lean_object* v_kind_x3f_248_; lean_object* v___x_249_; lean_object* v_rbTk_x3f_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v_lbTk_x3f_243_ = l_Lean_Syntax_getArg(v___x_238_, v___x_160_);
v_kindTk_x3f_244_ = l_Lean_Syntax_getArg(v___x_238_, v___x_187_);
v___x_245_ = lean_unsigned_to_nat(2u);
v_colonEqTk_x3f_246_ = l_Lean_Syntax_getArg(v___x_238_, v___x_245_);
v___x_247_ = lean_unsigned_to_nat(3u);
v_kind_x3f_248_ = l_Lean_Syntax_getArg(v___x_238_, v___x_247_);
v___x_249_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_250_ = l_Lean_Syntax_getArg(v___x_238_, v___x_249_);
lean_dec(v___x_238_);
v___x_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_251_, 0, v_lbTk_x3f_243_);
v___x_252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_252_, 0, v_kindTk_x3f_244_);
v___x_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_253_, 0, v_colonEqTk_x3f_246_);
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v_kind_x3f_248_);
v___x_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_255_, 0, v_rbTk_x3f_250_);
v_lbTk_x3f_213_ = v___x_251_;
v_kindTk_x3f_214_ = v___x_252_;
v_colonEqTk_x3f_215_ = v___x_253_;
v_kind_x3f_216_ = v___x_254_;
v_rbTk_x3f_217_ = v___x_255_;
v___y_218_ = v_a_71_;
v___y_219_ = v_a_72_;
goto v___jp_212_;
}
}
}
else
{
lean_object* v___x_256_; 
lean_dec(v___x_233_);
v___x_256_ = lean_box(0);
v_lbTk_x3f_213_ = v___x_256_;
v_kindTk_x3f_214_ = v___x_256_;
v_colonEqTk_x3f_215_ = v___x_256_;
v_kind_x3f_216_ = v___x_256_;
v_rbTk_x3f_217_ = v___x_256_;
v___y_218_ = v_a_71_;
v___y_219_ = v_a_72_;
goto v___jp_212_;
}
v___jp_162_:
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Fmt_fmt(v_registerTk_161_, v___y_171_, v___y_172_);
if (lean_ptr_tag(v___x_173_) == 0)
{
if (!lean_is_scalar(v___y_163_))
{
lean_object* v_a_177_; lean_object* v_a_178_; lean_object* v_val_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_186_; 
v_a_177_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_177_);
v_a_178_ = lean_ctor_get(v___x_173_, 1);
lean_inc(v_a_178_);
lean_dec_ref_known(v___x_173_, 2);
v_val_179_ = lean_ctor_get(v___y_163_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___y_163_);
if (v_isSharedCheck_186_ == 0)
{
v___x_181_ = v___y_163_;
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_val_179_);
lean_dec(v___y_163_);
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
v___y_133_ = v_info_x3f_170_;
v___y_134_ = v___y_164_;
v___y_135_ = v___y_165_;
v___y_136_ = v___y_166_;
v___y_137_ = v_a_177_;
v___y_138_ = v___y_167_;
v___y_139_ = v_a_178_;
v___y_140_ = v___y_168_;
v___y_141_ = v___y_171_;
v___y_142_ = v___y_169_;
v___y_143_ = v___x_184_;
goto v___jp_132_;
}
}
}
else
{
lean_object* v_a_174_; lean_object* v_a_175_; lean_object* v___x_176_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_174_);
v_a_175_ = lean_ctor_get(v___x_173_, 1);
lean_inc(v_a_175_);
lean_dec_ref_known(v___x_173_, 2);
v___x_176_ = lean_box(0);
v___y_133_ = v_info_x3f_170_;
v___y_134_ = v___y_164_;
v___y_135_ = v___y_165_;
v___y_136_ = v___y_166_;
v___y_137_ = v_a_174_;
v___y_138_ = v___y_167_;
v___y_139_ = v_a_175_;
v___y_140_ = v___y_168_;
v___y_141_ = v___y_171_;
v___y_142_ = v___y_169_;
v___y_143_ = v___x_176_;
goto v___jp_132_;
}
}
else
{
lean_dec(v_info_x3f_170_);
lean_dec(v___y_169_);
lean_dec(v___y_168_);
lean_dec(v___y_167_);
lean_dec(v___y_166_);
lean_dec(v___y_165_);
lean_dec(v___y_164_);
lean_dec(v___y_163_);
return v___x_173_;
}
}
v___jp_188_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v___x_197_ = lean_unsigned_to_nat(3u);
v___x_198_ = l_Lean_Syntax_getArg(v_x_70_, v___x_197_);
v___x_199_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterParserAlias___closed__3));
lean_inc(v___x_198_);
v___x_200_ = l_Lean_Syntax_isOfKind(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; 
lean_dec(v___x_198_);
lean_dec(v_aliasName_x3f_194_);
lean_dec(v___y_193_);
lean_dec(v___y_192_);
lean_dec(v___y_191_);
lean_dec(v___y_190_);
lean_dec(v___y_189_);
lean_dec(v_registerTk_161_);
lean_dec(v_x_70_);
v___x_201_ = l_Lean_Fmt_Error_partialFormatter;
v___x_202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v___y_196_);
return v___x_202_;
}
else
{
lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_203_ = lean_unsigned_to_nat(4u);
v___x_204_ = l_Lean_Syntax_getArg(v_x_70_, v___x_203_);
lean_dec(v_x_70_);
v___x_205_ = l_Lean_Syntax_isNone(v___x_204_);
if (v___x_205_ == 0)
{
uint8_t v___x_206_; 
lean_inc(v___x_204_);
v___x_206_ = l_Lean_Syntax_matchesNull(v___x_204_, v___x_187_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; 
lean_dec(v___x_204_);
lean_dec(v___x_198_);
lean_dec(v_aliasName_x3f_194_);
lean_dec(v___y_193_);
lean_dec(v___y_192_);
lean_dec(v___y_191_);
lean_dec(v___y_190_);
lean_dec(v___y_189_);
lean_dec(v_registerTk_161_);
v___x_207_ = l_Lean_Fmt_Error_partialFormatter;
v___x_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_207_);
lean_ctor_set(v___x_208_, 1, v___y_196_);
return v___x_208_;
}
else
{
lean_object* v_info_x3f_209_; lean_object* v___x_210_; 
v_info_x3f_209_ = l_Lean_Syntax_getArg(v___x_204_, v___x_160_);
lean_dec(v___x_204_);
v___x_210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_210_, 0, v_info_x3f_209_);
v___y_163_ = v___y_189_;
v___y_164_ = v_aliasName_x3f_194_;
v___y_165_ = v___y_190_;
v___y_166_ = v___x_198_;
v___y_167_ = v___y_191_;
v___y_168_ = v___y_192_;
v___y_169_ = v___y_193_;
v_info_x3f_170_ = v___x_210_;
v___y_171_ = v___y_195_;
v___y_172_ = v___y_196_;
goto v___jp_162_;
}
}
else
{
lean_object* v___x_211_; 
lean_dec(v___x_204_);
v___x_211_ = lean_box(0);
v___y_163_ = v___y_189_;
v___y_164_ = v_aliasName_x3f_194_;
v___y_165_ = v___y_190_;
v___y_166_ = v___x_198_;
v___y_167_ = v___y_191_;
v___y_168_ = v___y_192_;
v___y_169_ = v___y_193_;
v_info_x3f_170_ = v___x_211_;
v___y_171_ = v___y_195_;
v___y_172_ = v___y_196_;
goto v___jp_162_;
}
}
}
v___jp_212_:
{
lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_220_ = lean_unsigned_to_nat(2u);
v___x_221_ = l_Lean_Syntax_getArg(v_x_70_, v___x_220_);
v___x_222_ = l_Lean_Syntax_isNone(v___x_221_);
if (v___x_222_ == 0)
{
uint8_t v___x_223_; 
lean_inc(v___x_221_);
v___x_223_ = l_Lean_Syntax_matchesNull(v___x_221_, v___x_187_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; lean_object* v___x_225_; 
lean_dec(v___x_221_);
lean_dec(v_rbTk_x3f_217_);
lean_dec(v_kind_x3f_216_);
lean_dec(v_colonEqTk_x3f_215_);
lean_dec(v_kindTk_x3f_214_);
lean_dec(v_lbTk_x3f_213_);
lean_dec(v_registerTk_161_);
lean_dec(v_x_70_);
v___x_224_ = l_Lean_Fmt_Error_partialFormatter;
v___x_225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___y_219_);
return v___x_225_;
}
else
{
lean_object* v_aliasName_x3f_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v_aliasName_x3f_226_ = l_Lean_Syntax_getArg(v___x_221_, v___x_160_);
lean_dec(v___x_221_);
v___x_227_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterParserAlias___closed__5));
lean_inc(v_aliasName_x3f_226_);
v___x_228_ = l_Lean_Syntax_isOfKind(v_aliasName_x3f_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; lean_object* v___x_230_; 
lean_dec(v_aliasName_x3f_226_);
lean_dec(v_rbTk_x3f_217_);
lean_dec(v_kind_x3f_216_);
lean_dec(v_colonEqTk_x3f_215_);
lean_dec(v_kindTk_x3f_214_);
lean_dec(v_lbTk_x3f_213_);
lean_dec(v_registerTk_161_);
lean_dec(v_x_70_);
v___x_229_ = l_Lean_Fmt_Error_partialFormatter;
v___x_230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
lean_ctor_set(v___x_230_, 1, v___y_219_);
return v___x_230_;
}
else
{
lean_object* v___x_231_; 
v___x_231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_231_, 0, v_aliasName_x3f_226_);
v___y_189_ = v_kind_x3f_216_;
v___y_190_ = v_lbTk_x3f_213_;
v___y_191_ = v_rbTk_x3f_217_;
v___y_192_ = v_kindTk_x3f_214_;
v___y_193_ = v_colonEqTk_x3f_215_;
v_aliasName_x3f_194_ = v___x_231_;
v___y_195_ = v___y_218_;
v___y_196_ = v___y_219_;
goto v___jp_188_;
}
}
}
else
{
lean_object* v___x_232_; 
lean_dec(v___x_221_);
v___x_232_ = lean_box(0);
v___y_189_ = v_kind_x3f_216_;
v___y_190_ = v_lbTk_x3f_213_;
v___y_191_ = v_rbTk_x3f_217_;
v___y_192_ = v_kindTk_x3f_214_;
v___y_193_ = v_colonEqTk_x3f_215_;
v_aliasName_x3f_194_ = v___x_232_;
v___y_195_ = v___y_218_;
v___y_196_ = v___y_219_;
goto v___jp_188_;
}
}
}
v___jp_75_:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Fmt_fmt_x3f(v___y_82_, v___y_79_, v___y_81_);
if (lean_ptr_tag(v___x_83_) == 0)
{
lean_object* v_a_84_; lean_object* v_a_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_106_; 
v_a_84_ = lean_ctor_get(v___x_83_, 0);
v_a_85_ = lean_ctor_get(v___x_83_, 1);
v_isSharedCheck_106_ = !lean_is_exclusive(v___x_83_);
if (v_isSharedCheck_106_ == 0)
{
v___x_87_ = v___x_83_;
v_isShared_88_ = v_isSharedCheck_106_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_a_85_);
lean_inc(v_a_84_);
lean_dec(v___x_83_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_106_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_89_ = lean_unsigned_to_nat(2u);
v___x_90_ = lean_mk_empty_array_with_capacity(v___x_89_);
v___x_91_ = lean_array_push(v___x_90_, v___y_77_);
v___x_92_ = lean_array_push(v___x_91_, v___y_78_);
v___x_93_ = 0;
v___x_94_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_94_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_94_, 1, v___x_93_);
lean_ctor_set_uint8(v___x_94_, 2, v___x_93_);
lean_ctor_set_uint8(v___x_94_, 3, v___x_93_);
lean_inc_ref(v___x_94_);
v___x_95_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_92_, v___x_94_);
v___x_96_ = lean_unsigned_to_nat(4u);
v___x_97_ = lean_mk_empty_array_with_capacity(v___x_96_);
v___x_98_ = lean_array_push(v___x_97_, v___x_95_);
v___x_99_ = lean_array_push(v___x_98_, v___y_80_);
v___x_100_ = lean_array_push(v___x_99_, v___y_76_);
v___x_101_ = lean_array_push(v___x_100_, v_a_84_);
v___x_102_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_101_, v___x_94_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_102_);
v___x_104_ = v___x_87_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_a_85_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
else
{
lean_dec_ref(v___y_80_);
lean_dec_ref(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec_ref(v___y_76_);
return v___x_83_;
}
}
v___jp_107_:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_Fmt_fmt_x3f(v___y_114_, v___y_113_, v___y_112_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v_a_117_; lean_object* v___x_118_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
v_a_117_ = lean_ctor_get(v___x_115_, 1);
lean_inc(v_a_117_);
lean_dec_ref_known(v___x_115_, 2);
v___x_118_ = l_Lean_Fmt_fmt(v___y_109_, v___y_113_, v_a_117_);
if (lean_ptr_tag(v___x_118_) == 0)
{
if (!lean_is_scalar(v___y_108_))
{
lean_object* v_a_122_; lean_object* v_a_123_; lean_object* v_val_124_; lean_object* v___x_126_; uint8_t v_isShared_127_; uint8_t v_isSharedCheck_131_; 
v_a_122_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_a_122_);
v_a_123_ = lean_ctor_get(v___x_118_, 1);
lean_inc(v_a_123_);
lean_dec_ref_known(v___x_118_, 2);
v_val_124_ = lean_ctor_get(v___y_108_, 0);
v_isSharedCheck_131_ = !lean_is_exclusive(v___y_108_);
if (v_isSharedCheck_131_ == 0)
{
v___x_126_ = v___y_108_;
v_isShared_127_ = v_isSharedCheck_131_;
goto v_resetjp_125_;
}
else
{
lean_inc(v_val_124_);
lean_dec(v___y_108_);
v___x_126_ = lean_box(0);
v_isShared_127_ = v_isSharedCheck_131_;
goto v_resetjp_125_;
}
v_resetjp_125_:
{
lean_object* v___x_129_; 
if (v_isShared_127_ == 0)
{
v___x_129_ = v___x_126_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_val_124_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
v___y_76_ = v_a_122_;
v___y_77_ = v___y_110_;
v___y_78_ = v___y_111_;
v___y_79_ = v___y_113_;
v___y_80_ = v_a_116_;
v___y_81_ = v_a_123_;
v___y_82_ = v___x_129_;
goto v___jp_75_;
}
}
}
else
{
lean_object* v_a_119_; lean_object* v_a_120_; lean_object* v___x_121_; 
v_a_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_a_119_);
v_a_120_ = lean_ctor_get(v___x_118_, 1);
lean_inc(v_a_120_);
lean_dec_ref_known(v___x_118_, 2);
v___x_121_ = lean_box(0);
v___y_76_ = v_a_119_;
v___y_77_ = v___y_110_;
v___y_78_ = v___y_111_;
v___y_79_ = v___y_113_;
v___y_80_ = v_a_116_;
v___y_81_ = v_a_120_;
v___y_82_ = v___x_121_;
goto v___jp_75_;
}
}
else
{
lean_dec(v_a_116_);
lean_dec_ref(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_108_);
return v___x_118_;
}
}
else
{
lean_dec_ref(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec(v___y_108_);
return v___x_115_;
}
}
v___jp_132_:
{
lean_object* v___x_144_; 
v___x_144_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_135_, v___y_140_, v___y_142_, v___y_143_, v___y_138_, v___y_141_, v___y_139_);
if (lean_ptr_tag(v___x_144_) == 0)
{
if (!lean_is_scalar(v___y_134_))
{
lean_object* v_a_148_; lean_object* v_a_149_; lean_object* v_val_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_157_; 
v_a_148_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_a_148_);
v_a_149_ = lean_ctor_get(v___x_144_, 1);
lean_inc(v_a_149_);
lean_dec_ref_known(v___x_144_, 2);
v_val_150_ = lean_ctor_get(v___y_134_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v___y_134_);
if (v_isSharedCheck_157_ == 0)
{
v___x_152_ = v___y_134_;
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_val_150_);
lean_dec(v___y_134_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_val_150_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
v___y_108_ = v___y_133_;
v___y_109_ = v___y_136_;
v___y_110_ = v___y_137_;
v___y_111_ = v_a_148_;
v___y_112_ = v_a_149_;
v___y_113_ = v___y_141_;
v___y_114_ = v___x_155_;
goto v___jp_107_;
}
}
}
else
{
lean_object* v_a_145_; lean_object* v_a_146_; lean_object* v___x_147_; 
v_a_145_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_a_145_);
v_a_146_ = lean_ctor_get(v___x_144_, 1);
lean_inc(v_a_146_);
lean_dec_ref_known(v___x_144_, 2);
v___x_147_ = lean_box(0);
v___y_108_ = v___y_133_;
v___y_109_ = v___y_136_;
v___y_110_ = v___y_137_;
v___y_111_ = v_a_145_;
v___y_112_ = v_a_146_;
v___y_113_ = v___y_141_;
v___y_114_ = v___x_147_;
goto v___jp_107_;
}
}
else
{
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec(v___y_134_);
lean_dec(v___y_133_);
return v___x_144_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterParserAlias___boxed(lean_object* v_x_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_Fmt_fmtRegisterParserAlias(v_x_257_, v_a_258_, v_a_259_);
lean_dec_ref(v_a_258_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1(){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_267_ = l_Lean_Fmt_fmtAttribute;
v___x_268_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterParserAlias___closed__1));
v___x_269_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___closed__1));
v___x_270_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRegisterParserAlias___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_267_, v___x_268_, v___x_269_, v___x_270_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___boxed(lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1();
v_res_274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_274_, 0, _res.v0);
}
return v_res_274_;
}
}
lean_object* runtime_initialize_Lean_Parser_Extra(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Extra(builtin);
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHygieneInfo___regBuiltin_Lean_Fmt_fmtHygieneInfo__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtHexnum___regBuiltin_Lean_Fmt_fmtHexnum__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Extra_0__Lean_Fmt_fmtRegisterParserAlias___regBuiltin_Lean_Fmt_fmtRegisterParserAlias__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Extra(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Extra(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Lean_Parser_Extra(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Extra(builtin);
}
#ifdef __cplusplus
}
#endif
