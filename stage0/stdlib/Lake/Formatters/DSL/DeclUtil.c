// Lean compiler output
// Module: Lake.Formatters.DSL.DeclUtil
// Imports: public import Lean.Fmt.FmtM.Basic public import Lake.DSL.DeclUtil import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepLines(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_retainedWhitespace(lean_object*);
lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Fmt_fmtBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Formatters_fmtIdentOrStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value;
static const lean_string_object l_Lake_Formatters_fmtIdentOrStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "DSL"};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtIdentOrStr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "identOrStr"};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtIdentOrStr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtIdentOrStr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtIdentOrStr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 188, 128, 7, 103, 245, 245, 49)}};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtIdentOrStr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtIdentOrStr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__4_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__5_value;
static const lean_string_object l_Lake_Formatters_fmtIdentOrStr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__6_value;
static const lean_ctor_object l_Lake_Formatters_fmtIdentOrStr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lake_Formatters_fmtIdentOrStr___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtIdentOrStr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtIdentOrStr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Formatters"};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value;
static const lean_string_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtIdentOrStr"};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__1_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 129, 86, 252, 188, 212, 130, 11)}};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtDeclField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "declField"};
static const lean_object* l_Lake_Formatters_fmtDeclField___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtDeclField___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtDeclField___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtDeclField___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDeclField___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtDeclField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDeclField___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtDeclField___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 4, 47, 196, 245, 170, 224, 183)}};
static const lean_object* l_Lake_Formatters_fmtDeclField___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtDeclField___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDeclField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDeclField___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDeclField"};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 142, 213, 164, 156, 25, 187, 207)}};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtBracketedSimpleBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "bracketedSimpleBinder"};
static const lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 236, 129, 27, 124, 223, 134, 77)}};
static const lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1_value;
static const lean_array_object l_Lake_Formatters_fmtBracketedSimpleBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtBracketedSimpleBinder___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtBracketedSimpleBinder"};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 114, 254, 64, 137, 147, 186, 159)}};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtSimpleBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "simpleBinder"};
static const lean_object* l_Lake_Formatters_fmtSimpleBinder___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtSimpleBinder___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtSimpleBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtSimpleBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtSimpleBinder___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtSimpleBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtSimpleBinder___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtSimpleBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 16, 244, 231, 102, 138, 237, 36)}};
static const lean_object* l_Lake_Formatters_fmtSimpleBinder___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtSimpleBinder___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtSimpleBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtSimpleBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSimpleBinder"};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 120, 211, 246, 192, 151, 126, 73)}};
static const lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 253, 70, 178, 90, 186, 195, 40)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValStruct"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 214, 189, 204, 150, 4, 239, 13)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "declValWhere"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__5_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__5_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__4_value),LEAN_SCALAR_PTR_LITERAL(151, 133, 86, 223, 245, 102, 246, 81)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__5_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__6_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__7_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__8 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__8_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__9 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__9_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__8_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__10_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__9_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__10 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__10_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__11 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__11_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__11_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__12 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__12_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__13 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__13_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "whereDecls"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__14 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__14_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__8_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__15_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__14_value),LEAN_SCALAR_PTR_LITERAL(51, 156, 180, 247, 37, 30, 126, 62)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__15 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__15_value;
static const lean_string_object l_Lake_Formatters_fmtWithOptConfig___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "structVal"};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__16 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__16_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__17_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtIdentOrStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithOptConfig___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__17_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__16_value),LEAN_SCALAR_PTR_LITERAL(111, 76, 221, 200, 37, 245, 130, 150)}};
static const lean_object* l_Lake_Formatters_fmtWithOptConfig___closed__17 = (const lean_object*)&l_Lake_Formatters_fmtWithOptConfig___closed__17_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithOptConfig(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithOptConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtIdentOrStr(lean_object* v_x_14_, lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___x_17_; uint8_t v___x_18_; 
v___x_17_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__3));
lean_inc(v_x_14_);
v___x_18_ = l_Lean_Syntax_isOfKind(v_x_14_, v___x_17_);
if (v___x_18_ == 0)
{
lean_object* v___x_19_; lean_object* v___x_20_; 
lean_dec(v_x_14_);
v___x_19_ = l_Lean_Fmt_Error_partialFormatter;
v___x_20_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_20_, 0, v___x_19_);
lean_ctor_set(v___x_20_, 1, v_a_16_);
return v___x_20_;
}
else
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_21_ = lean_unsigned_to_nat(0u);
v___x_22_ = l_Lean_Syntax_getArg(v_x_14_, v___x_21_);
lean_dec(v_x_14_);
v___x_23_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__5));
lean_inc(v___x_22_);
v___x_24_ = l_Lean_Syntax_isOfKind(v___x_22_, v___x_23_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_25_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__7));
lean_inc(v___x_22_);
v___x_26_ = l_Lean_Syntax_isOfKind(v___x_22_, v___x_25_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; 
lean_dec(v___x_22_);
v___x_27_ = l_Lean_Fmt_Error_partialFormatter;
v___x_28_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
lean_ctor_set(v___x_28_, 1, v_a_16_);
return v___x_28_;
}
else
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_Fmt_fmt(v___x_22_, v_a_15_, v_a_16_);
return v___x_29_;
}
}
else
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_Fmt_fmt(v___x_22_, v_a_15_, v_a_16_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtIdentOrStr___boxed(lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lake_Formatters_fmtIdentOrStr(v_x_31_, v_a_32_, v_a_33_);
lean_dec_ref(v_a_32_);
return v_res_34_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_42_ = l_Lean_Fmt_fmtAttribute;
v___x_43_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__3));
v___x_44_ = ((lean_object*)(l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___closed__2));
v___x_45_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtIdentOrStr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_42_, v___x_43_, v___x_44_, v___x_45_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___boxed(lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1();
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDeclField(lean_object* v_x_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v___x_58_; uint8_t v___x_59_; 
v___x_58_ = ((lean_object*)(l_Lake_Formatters_fmtDeclField___closed__1));
lean_inc(v_x_55_);
v___x_59_ = l_Lean_Syntax_isOfKind(v_x_55_, v___x_58_);
if (v___x_59_ == 0)
{
lean_object* v___x_60_; lean_object* v___x_61_; 
lean_dec(v_x_55_);
v___x_60_ = l_Lean_Fmt_Error_partialFormatter;
v___x_61_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v_a_57_);
return v___x_61_;
}
else
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = l_Lean_Syntax_getArg(v_x_55_, v___x_62_);
v___x_64_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__5));
lean_inc(v___x_63_);
v___x_65_ = l_Lean_Syntax_isOfKind(v___x_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; 
lean_dec(v___x_63_);
lean_dec(v_x_55_);
v___x_66_ = l_Lean_Fmt_Error_partialFormatter;
v___x_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v_a_57_);
return v___x_67_;
}
else
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Fmt_fmt(v___x_63_, v_a_56_, v_a_57_);
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_a_69_; lean_object* v_a_70_; lean_object* v___x_71_; lean_object* v_colonEqTk_72_; lean_object* v___x_73_; 
v_a_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_69_);
v_a_70_ = lean_ctor_get(v___x_68_, 1);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_68_, 2);
v___x_71_ = lean_unsigned_to_nat(1u);
v_colonEqTk_72_ = l_Lean_Syntax_getArg(v_x_55_, v___x_71_);
v___x_73_ = l_Lean_Fmt_fmt(v_colonEqTk_72_, v_a_56_, v_a_70_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v_a_74_; lean_object* v_a_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v_a_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_a_74_);
v_a_75_ = lean_ctor_get(v___x_73_, 1);
lean_inc(v_a_75_);
lean_dec_ref_known(v___x_73_, 2);
v___x_76_ = lean_unsigned_to_nat(2u);
v___x_77_ = l_Lean_Syntax_getArg(v_x_55_, v___x_76_);
lean_dec(v_x_55_);
v___x_78_ = l_Lean_Fmt_fmt(v___x_77_, v_a_56_, v_a_75_);
if (lean_ptr_tag(v___x_78_) == 0)
{
lean_object* v_a_79_; lean_object* v_a_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_89_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
v_a_80_ = lean_ctor_get(v___x_78_, 1);
v_isSharedCheck_89_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_89_ == 0)
{
v___x_82_ = v___x_78_;
v_isShared_83_ = v_isSharedCheck_89_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_a_80_);
lean_inc(v_a_79_);
lean_dec(v___x_78_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_89_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_87_; 
v___x_84_ = 0;
v___x_85_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_69_, v_a_74_, v_a_79_, v___x_84_);
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 0, v___x_85_);
v___x_87_ = v___x_82_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_a_80_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
return v___x_87_;
}
}
}
else
{
lean_dec(v_a_74_);
lean_dec(v_a_69_);
return v___x_78_;
}
}
else
{
lean_dec(v_a_69_);
lean_dec(v_x_55_);
return v___x_73_;
}
}
else
{
lean_dec(v_x_55_);
return v___x_68_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDeclField___boxed(lean_object* v_x_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Lake_Formatters_fmtDeclField(v_x_90_, v_a_91_, v_a_92_);
lean_dec_ref(v_a_91_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1(){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_100_ = l_Lean_Fmt_fmtAttribute;
v___x_101_ = ((lean_object*)(l_Lake_Formatters_fmtDeclField___closed__1));
v___x_102_ = ((lean_object*)(l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___closed__1));
v___x_103_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtDeclField___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_100_, v___x_101_, v___x_102_, v___x_103_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___boxed(lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1();
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder(lean_object* v_x_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = ((lean_object*)(l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1));
lean_inc(v_x_115_);
v___x_119_ = l_Lean_Syntax_isOfKind(v_x_115_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; 
lean_dec(v_x_115_);
v___x_120_ = l_Lean_Fmt_Error_partialFormatter;
v___x_121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
lean_ctor_set(v___x_121_, 1, v_a_117_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = l_Lean_Syntax_getArg(v_x_115_, v___x_122_);
v___x_124_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__5));
lean_inc(v___x_123_);
v___x_125_ = l_Lean_Syntax_isOfKind(v___x_123_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v___x_123_);
lean_dec(v_x_115_);
v___x_126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_117_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; lean_object* v_lbTk_129_; lean_object* v_typeAscriptionTk_x3f_131_; lean_object* v_type_x3f_132_; lean_object* v___y_133_; lean_object* v___y_134_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v_lbTk_129_ = l_Lean_Syntax_getArg(v_x_115_, v___x_128_);
v___x_145_ = lean_unsigned_to_nat(2u);
v___x_146_ = l_Lean_Syntax_getArg(v_x_115_, v___x_145_);
v___x_147_ = l_Lean_Syntax_isNone(v___x_146_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
lean_inc(v___x_146_);
v___x_148_ = l_Lean_Syntax_matchesNull(v___x_146_, v___x_145_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v___x_146_);
lean_dec(v_lbTk_129_);
lean_dec(v___x_123_);
lean_dec(v_x_115_);
v___x_149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v_a_117_);
return v___x_150_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_151_; lean_object* v_type_x3f_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v_typeAscriptionTk_x3f_151_ = l_Lean_Syntax_getArg(v___x_146_, v___x_128_);
v_type_x3f_152_ = l_Lean_Syntax_getArg(v___x_146_, v___x_122_);
lean_dec(v___x_146_);
v___x_153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_153_, 0, v_typeAscriptionTk_x3f_151_);
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v_type_x3f_152_);
v_typeAscriptionTk_x3f_131_ = v___x_153_;
v_type_x3f_132_ = v___x_154_;
v___y_133_ = v_a_116_;
v___y_134_ = v_a_117_;
goto v___jp_130_;
}
}
else
{
lean_object* v___x_155_; 
lean_dec(v___x_146_);
v___x_155_ = lean_box(0);
v_typeAscriptionTk_x3f_131_ = v___x_155_;
v_type_x3f_132_ = v___x_155_;
v___y_133_ = v_a_116_;
v___y_134_ = v_a_117_;
goto v___jp_130_;
}
v___jp_130_:
{
lean_object* v___x_135_; lean_object* v_rbTk_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_135_ = lean_unsigned_to_nat(3u);
v_rbTk_136_ = l_Lean_Syntax_getArg(v_x_115_, v___x_135_);
lean_dec(v_x_115_);
v___x_137_ = lean_mk_empty_array_with_capacity(v___x_122_);
lean_inc_ref_n(v___x_137_, 2);
v___x_138_ = lean_array_push(v___x_137_, v_lbTk_129_);
v___x_139_ = lean_array_push(v___x_137_, v___x_123_);
v___x_140_ = ((lean_object*)(l_Lake_Formatters_fmtBracketedSimpleBinder___closed__2));
v___x_141_ = lean_box(0);
v___x_142_ = lean_array_push(v___x_137_, v_rbTk_136_);
v___x_143_ = lean_box(1);
v___x_144_ = l_Lean_Fmt_fmtBinder(v___x_138_, v___x_139_, v___x_140_, v_typeAscriptionTk_x3f_131_, v_type_x3f_132_, v___x_141_, v___x_142_, v___x_143_, v___y_133_, v___y_134_);
return v___x_144_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBracketedSimpleBinder___boxed(lean_object* v_x_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l_Lake_Formatters_fmtBracketedSimpleBinder(v_x_156_, v_a_157_, v_a_158_);
lean_dec_ref(v_a_157_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1(){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_166_ = l_Lean_Fmt_fmtAttribute;
v___x_167_ = ((lean_object*)(l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1));
v___x_168_ = ((lean_object*)(l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___closed__1));
v___x_169_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtBracketedSimpleBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_166_, v___x_167_, v___x_168_, v___x_169_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___boxed(lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1();
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtSimpleBinder(lean_object* v_x_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_182_ = ((lean_object*)(l_Lake_Formatters_fmtSimpleBinder___closed__1));
lean_inc(v_x_179_);
v___x_183_ = l_Lean_Syntax_isOfKind(v_x_179_, v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; lean_object* v___x_185_; 
lean_dec(v_x_179_);
v___x_184_ = l_Lean_Fmt_Error_partialFormatter;
v___x_185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v_a_181_);
return v___x_185_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = l_Lean_Syntax_getArg(v_x_179_, v___x_186_);
lean_dec(v_x_179_);
v___x_188_ = ((lean_object*)(l_Lake_Formatters_fmtIdentOrStr___closed__5));
lean_inc(v___x_187_);
v___x_189_ = l_Lean_Syntax_isOfKind(v___x_187_, v___x_188_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_190_ = ((lean_object*)(l_Lake_Formatters_fmtBracketedSimpleBinder___closed__1));
lean_inc(v___x_187_);
v___x_191_ = l_Lean_Syntax_isOfKind(v___x_187_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v___x_187_);
v___x_192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v_a_181_);
return v___x_193_;
}
else
{
lean_object* v___x_194_; 
v___x_194_ = l_Lean_Fmt_fmt(v___x_187_, v_a_180_, v_a_181_);
return v___x_194_;
}
}
else
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_Fmt_fmt(v___x_187_, v_a_180_, v_a_181_);
return v___x_195_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtSimpleBinder___boxed(lean_object* v_x_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_Lake_Formatters_fmtSimpleBinder(v_x_196_, v_a_197_, v_a_198_);
lean_dec_ref(v_a_197_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1(){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_206_ = l_Lean_Fmt_fmtAttribute;
v___x_207_ = ((lean_object*)(l_Lake_Formatters_fmtSimpleBinder___closed__1));
v___x_208_ = ((lean_object*)(l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___closed__1));
v___x_209_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtSimpleBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_206_, v___x_207_, v___x_208_, v___x_209_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___boxed(lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1();
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithOptConfig(lean_object* v_signature_253_, lean_object* v_config_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__1));
lean_inc(v_config_254_);
v___x_258_ = l_Lean_Syntax_isOfKind(v_config_254_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec(v_config_254_);
lean_dec_ref(v_signature_253_);
v___x_259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v_a_256_);
return v___x_260_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = l_Lean_Syntax_getArg(v_config_254_, v___x_261_);
lean_dec(v_config_254_);
lean_inc(v___x_262_);
v___x_263_ = l_Lean_Syntax_matchesNull(v___x_262_, v___x_261_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; uint8_t v___x_265_; lean_object* v___y_267_; lean_object* v___y_268_; lean_object* v___y_269_; lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v___y_272_; lean_object* v___y_273_; lean_object* v___y_274_; 
v___x_264_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_262_);
v___x_265_ = l_Lean_Syntax_matchesNull(v___x_262_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_299_; lean_object* v___x_300_; 
lean_dec(v___x_262_);
lean_dec_ref(v_signature_253_);
v___x_299_ = l_Lean_Fmt_Error_partialFormatter;
v___x_300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_299_);
lean_ctor_set(v___x_300_, 1, v_a_256_);
return v___x_300_;
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; 
v___x_301_ = l_Lean_Syntax_getArg(v___x_262_, v___x_261_);
lean_dec(v___x_262_);
v___x_302_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__3));
lean_inc(v___x_301_);
v___x_303_ = l_Lean_Syntax_isOfKind(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_331_; uint8_t v___x_332_; 
v___x_331_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__5));
lean_inc(v___x_301_);
v___x_332_ = l_Lean_Syntax_isOfKind(v___x_301_, v___x_331_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec(v___x_301_);
lean_dec_ref(v_signature_253_);
v___x_333_ = l_Lean_Fmt_Error_partialFormatter;
v___x_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v_a_256_);
return v___x_334_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_335_ = l_Lean_Syntax_getArg(v___x_301_, v___x_264_);
v___x_336_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__10));
lean_inc(v___x_335_);
v___x_337_ = l_Lean_Syntax_isOfKind(v___x_335_, v___x_336_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; lean_object* v___x_339_; 
lean_dec(v___x_335_);
lean_dec(v___x_301_);
lean_dec_ref(v_signature_253_);
v___x_338_ = l_Lean_Fmt_Error_partialFormatter;
v___x_339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v_a_256_);
return v___x_339_;
}
else
{
lean_object* v_whereTk_340_; lean_object* v___x_341_; lean_object* v_whereDecls_x3f_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v_whereTk_340_ = l_Lean_Syntax_getArg(v___x_301_, v___x_261_);
v___x_341_ = l_Lean_Syntax_getArg(v___x_335_, v___x_261_);
lean_dec(v___x_335_);
v___x_382_ = lean_unsigned_to_nat(2u);
v___x_383_ = l_Lean_Syntax_getArg(v___x_301_, v___x_382_);
lean_dec(v___x_301_);
v___x_384_ = l_Lean_Syntax_isNone(v___x_383_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
lean_inc(v___x_383_);
v___x_385_ = l_Lean_Syntax_matchesNull(v___x_383_, v___x_264_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; lean_object* v___x_387_; 
lean_dec(v___x_383_);
lean_dec(v___x_341_);
lean_dec(v_whereTk_340_);
lean_dec_ref(v_signature_253_);
v___x_386_ = l_Lean_Fmt_Error_partialFormatter;
v___x_387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set(v___x_387_, 1, v_a_256_);
return v___x_387_;
}
else
{
lean_object* v_whereDecls_x3f_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_whereDecls_x3f_388_ = l_Lean_Syntax_getArg(v___x_383_, v___x_261_);
lean_dec(v___x_383_);
v___x_389_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__15));
lean_inc(v_whereDecls_x3f_388_);
v___x_390_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_388_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec(v_whereDecls_x3f_388_);
lean_dec(v___x_341_);
lean_dec(v_whereTk_340_);
lean_dec_ref(v_signature_253_);
v___x_391_ = l_Lean_Fmt_Error_partialFormatter;
v___x_392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v_a_256_);
return v___x_392_;
}
else
{
lean_object* v___x_393_; 
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v_whereDecls_x3f_388_);
v_whereDecls_x3f_343_ = v___x_393_;
v___y_344_ = v_a_255_;
v___y_345_ = v_a_256_;
goto v___jp_342_;
}
}
}
else
{
lean_object* v___x_394_; 
lean_dec(v___x_383_);
v___x_394_ = lean_box(0);
v_whereDecls_x3f_343_ = v___x_394_;
v___y_344_ = v_a_255_;
v___y_345_ = v_a_256_;
goto v___jp_342_;
}
v___jp_342_:
{
lean_object* v___x_346_; 
lean_inc(v_whereTk_340_);
v___x_346_ = l_Lean_Fmt_fmt(v_whereTk_340_, v___y_344_, v___y_345_);
if (lean_ptr_tag(v___x_346_) == 0)
{
lean_object* v_a_347_; lean_object* v_a_348_; lean_object* v_fields_349_; lean_object* v___x_350_; 
v_a_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_a_347_);
v_a_348_ = lean_ctor_get(v___x_346_, 1);
lean_inc(v_a_348_);
lean_dec_ref_known(v___x_346_, 2);
v_fields_349_ = l_Lean_Syntax_getArgs(v___x_341_);
lean_dec(v___x_341_);
lean_inc_ref(v_fields_349_);
v___x_350_ = l_Lean_Fmt_fmtTSepArray___redArg(v_fields_349_, v___y_344_, v_a_348_);
if (lean_ptr_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v_a_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_a_351_);
v_a_352_ = lean_ctor_get(v___x_350_, 1);
lean_inc(v_a_352_);
lean_dec_ref_known(v___x_350_, 2);
v___x_353_ = lean_mk_empty_array_with_capacity(v___x_264_);
v___x_354_ = lean_array_push(v___x_353_, v_whereTk_340_);
v___x_355_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_fields_349_);
lean_dec_ref(v_fields_349_);
v___x_356_ = l_Array_append___redArg(v___x_354_, v___x_355_);
lean_dec_ref(v___x_355_);
v___x_357_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__12));
v___x_358_ = lean_box(2);
v___x_359_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___x_357_);
lean_ctor_set(v___x_359_, 2, v___x_356_);
v___x_360_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_359_, v___x_265_, v___y_344_, v_a_352_);
if (lean_ptr_tag(v___x_360_) == 0)
{
lean_object* v_a_361_; lean_object* v_a_362_; lean_object* v___x_363_; 
v_a_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc(v_a_361_);
v_a_362_ = lean_ctor_get(v___x_360_, 1);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_360_, 2);
v___x_363_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__13));
if (!lean_is_scalar(v_whereDecls_x3f_343_))
{
lean_object* v_val_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_372_; 
v_val_365_ = lean_ctor_get(v_whereDecls_x3f_343_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v_whereDecls_x3f_343_);
if (v_isSharedCheck_372_ == 0)
{
v___x_367_ = v_whereDecls_x3f_343_;
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_val_365_);
lean_dec(v_whereDecls_x3f_343_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_370_; 
if (v_isShared_368_ == 0)
{
v___x_370_ = v___x_367_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_val_365_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
v___y_305_ = v_a_351_;
v___y_306_ = v_a_361_;
v___y_307_ = v___x_363_;
v___y_308_ = v_a_362_;
v___y_309_ = v___y_344_;
v___y_310_ = v_a_347_;
v___y_311_ = v___x_370_;
goto v___jp_304_;
}
}
}
else
{
lean_object* v___x_364_; 
v___x_364_ = lean_box(0);
v___y_305_ = v_a_351_;
v___y_306_ = v_a_361_;
v___y_307_ = v___x_363_;
v___y_308_ = v_a_362_;
v___y_309_ = v___y_344_;
v___y_310_ = v_a_347_;
v___y_311_ = v___x_364_;
goto v___jp_304_;
}
}
else
{
lean_dec(v_a_351_);
lean_dec(v_a_347_);
lean_dec(v_whereDecls_x3f_343_);
lean_dec_ref(v_signature_253_);
return v___x_360_;
}
}
else
{
lean_object* v_a_373_; lean_object* v_a_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_381_; 
lean_dec_ref(v_fields_349_);
lean_dec(v_a_347_);
lean_dec(v_whereDecls_x3f_343_);
lean_dec(v_whereTk_340_);
lean_dec_ref(v_signature_253_);
v_a_373_ = lean_ctor_get(v___x_350_, 0);
v_a_374_ = lean_ctor_get(v___x_350_, 1);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_381_ == 0)
{
v___x_376_ = v___x_350_;
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_a_374_);
lean_inc(v_a_373_);
lean_dec(v___x_350_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_a_373_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_a_374_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
else
{
lean_dec(v_whereDecls_x3f_343_);
lean_dec(v___x_341_);
lean_dec(v_whereTk_340_);
lean_dec_ref(v_signature_253_);
return v___x_346_;
}
}
}
}
}
else
{
lean_object* v___x_395_; lean_object* v_whereDecls_x3f_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_395_ = l_Lean_Syntax_getArg(v___x_301_, v___x_261_);
v___x_445_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__17));
lean_inc(v___x_395_);
v___x_446_ = l_Lean_Syntax_isOfKind(v___x_395_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; lean_object* v___x_448_; 
lean_dec(v___x_395_);
lean_dec(v___x_301_);
lean_dec_ref(v_signature_253_);
v___x_447_ = l_Lean_Fmt_Error_partialFormatter;
v___x_448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v_a_256_);
return v___x_448_;
}
else
{
lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = l_Lean_Syntax_getArg(v___x_301_, v___x_264_);
lean_dec(v___x_301_);
v___x_450_ = l_Lean_Syntax_isNone(v___x_449_);
if (v___x_450_ == 0)
{
uint8_t v___x_451_; 
lean_inc(v___x_449_);
v___x_451_ = l_Lean_Syntax_matchesNull(v___x_449_, v___x_264_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v___x_449_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
v___x_452_ = l_Lean_Fmt_Error_partialFormatter;
v___x_453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
lean_ctor_set(v___x_453_, 1, v_a_256_);
return v___x_453_;
}
else
{
lean_object* v_whereDecls_x3f_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v_whereDecls_x3f_454_ = l_Lean_Syntax_getArg(v___x_449_, v___x_261_);
lean_dec(v___x_449_);
v___x_455_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__15));
lean_inc(v_whereDecls_x3f_454_);
v___x_456_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_454_, v___x_455_);
if (v___x_456_ == 0)
{
lean_object* v___x_457_; lean_object* v___x_458_; 
lean_dec(v_whereDecls_x3f_454_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
v___x_457_ = l_Lean_Fmt_Error_partialFormatter;
v___x_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
lean_ctor_set(v___x_458_, 1, v_a_256_);
return v___x_458_;
}
else
{
lean_object* v___x_459_; 
v___x_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_459_, 0, v_whereDecls_x3f_454_);
v_whereDecls_x3f_397_ = v___x_459_;
v___y_398_ = v_a_255_;
v___y_399_ = v_a_256_;
goto v___jp_396_;
}
}
}
else
{
lean_object* v___x_460_; 
lean_dec(v___x_449_);
v___x_460_ = lean_box(0);
v_whereDecls_x3f_397_ = v___x_460_;
v___y_398_ = v_a_255_;
v___y_399_ = v_a_256_;
goto v___jp_396_;
}
}
v___jp_396_:
{
lean_object* v___x_400_; uint8_t v___x_401_; 
v___x_400_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__17));
lean_inc(v___x_395_);
v___x_401_ = l_Lean_Syntax_isOfKind(v___x_395_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; lean_object* v___x_403_; 
lean_dec(v_whereDecls_x3f_397_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
v___x_402_ = l_Lean_Fmt_Error_partialFormatter;
v___x_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
lean_ctor_set(v___x_403_, 1, v___y_399_);
return v___x_403_;
}
else
{
lean_object* v___x_404_; lean_object* v___x_405_; uint8_t v___x_406_; 
v___x_404_ = l_Lean_Syntax_getArg(v___x_395_, v___x_264_);
v___x_405_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__10));
lean_inc(v___x_404_);
v___x_406_ = l_Lean_Syntax_isOfKind(v___x_404_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; 
lean_dec(v___x_404_);
lean_dec(v_whereDecls_x3f_397_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
v___x_407_ = l_Lean_Fmt_Error_partialFormatter;
v___x_408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
lean_ctor_set(v___x_408_, 1, v___y_399_);
return v___x_408_;
}
else
{
lean_object* v_lbTk_409_; lean_object* v___x_410_; 
v_lbTk_409_ = l_Lean_Syntax_getArg(v___x_395_, v___x_261_);
v___x_410_ = l_Lean_Fmt_fmt(v_lbTk_409_, v___y_398_, v___y_399_);
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v_a_412_; lean_object* v___x_413_; lean_object* v_fields_414_; lean_object* v___x_415_; 
v_a_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_411_);
v_a_412_ = lean_ctor_get(v___x_410_, 1);
lean_inc(v_a_412_);
lean_dec_ref_known(v___x_410_, 2);
v___x_413_ = l_Lean_Syntax_getArg(v___x_404_, v___x_261_);
lean_dec(v___x_404_);
v_fields_414_ = l_Lean_Syntax_getArgs(v___x_413_);
lean_dec(v___x_413_);
v___x_415_ = l_Lean_Fmt_fmtTSepArray___redArg(v_fields_414_, v___y_398_, v_a_412_);
if (lean_ptr_tag(v___x_415_) == 0)
{
lean_object* v_a_416_; lean_object* v_a_417_; lean_object* v___x_418_; lean_object* v_rbTk_419_; lean_object* v___x_420_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_a_416_);
v_a_417_ = lean_ctor_get(v___x_415_, 1);
lean_inc(v_a_417_);
lean_dec_ref_known(v___x_415_, 2);
v___x_418_ = lean_unsigned_to_nat(2u);
v_rbTk_419_ = l_Lean_Syntax_getArg(v___x_395_, v___x_418_);
v___x_420_ = l_Lean_Fmt_fmt(v_rbTk_419_, v___y_398_, v_a_417_);
if (lean_ptr_tag(v___x_420_) == 0)
{
lean_object* v_a_421_; lean_object* v_a_422_; lean_object* v___x_423_; 
v_a_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_a_421_);
v_a_422_ = lean_ctor_get(v___x_420_, 1);
lean_inc(v_a_422_);
lean_dec_ref_known(v___x_420_, 2);
v___x_423_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_395_, v___x_265_, v___y_398_, v_a_422_);
if (lean_ptr_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v_a_425_; lean_object* v___x_426_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_a_424_);
v_a_425_ = lean_ctor_get(v___x_423_, 1);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_423_, 2);
v___x_426_ = ((lean_object*)(l_Lake_Formatters_fmtWithOptConfig___closed__13));
if (!lean_is_scalar(v_whereDecls_x3f_397_))
{
lean_object* v_val_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_435_; 
v_val_428_ = lean_ctor_get(v_whereDecls_x3f_397_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v_whereDecls_x3f_397_);
if (v_isSharedCheck_435_ == 0)
{
v___x_430_ = v_whereDecls_x3f_397_;
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_val_428_);
lean_dec(v_whereDecls_x3f_397_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_433_; 
if (v_isShared_431_ == 0)
{
v___x_433_ = v___x_430_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v_val_428_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
v___y_267_ = v_a_421_;
v___y_268_ = v_a_424_;
v___y_269_ = v_a_411_;
v___y_270_ = v___x_426_;
v___y_271_ = v_a_425_;
v___y_272_ = v___y_398_;
v___y_273_ = v_a_416_;
v___y_274_ = v___x_433_;
goto v___jp_266_;
}
}
}
else
{
lean_object* v___x_427_; 
v___x_427_ = lean_box(0);
v___y_267_ = v_a_421_;
v___y_268_ = v_a_424_;
v___y_269_ = v_a_411_;
v___y_270_ = v___x_426_;
v___y_271_ = v_a_425_;
v___y_272_ = v___y_398_;
v___y_273_ = v_a_416_;
v___y_274_ = v___x_427_;
goto v___jp_266_;
}
}
else
{
lean_dec(v_a_421_);
lean_dec(v_a_416_);
lean_dec(v_a_411_);
lean_dec(v_whereDecls_x3f_397_);
lean_dec_ref(v_signature_253_);
return v___x_423_;
}
}
else
{
lean_dec(v_a_416_);
lean_dec(v_a_411_);
lean_dec(v_whereDecls_x3f_397_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
return v___x_420_;
}
}
else
{
lean_object* v_a_436_; lean_object* v_a_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_444_; 
lean_dec(v_a_411_);
lean_dec(v_whereDecls_x3f_397_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
v_a_436_ = lean_ctor_get(v___x_415_, 0);
v_a_437_ = lean_ctor_get(v___x_415_, 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_444_ == 0)
{
v___x_439_ = v___x_415_;
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_a_437_);
lean_inc(v_a_436_);
lean_dec(v___x_415_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_442_; 
if (v_isShared_440_ == 0)
{
v___x_442_ = v___x_439_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_a_436_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_a_437_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
return v___x_442_;
}
}
}
}
else
{
lean_dec(v___x_404_);
lean_dec(v_whereDecls_x3f_397_);
lean_dec(v___x_395_);
lean_dec_ref(v_signature_253_);
return v___x_410_;
}
}
}
}
}
v___jp_304_:
{
lean_object* v___x_312_; 
v___x_312_ = l_Lean_Fmt_fmt_x3f(v___y_311_, v___y_309_, v___y_308_);
if (lean_ptr_tag(v___x_312_) == 0)
{
lean_object* v_a_313_; lean_object* v_a_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_330_; 
v_a_313_ = lean_ctor_get(v___x_312_, 0);
v_a_314_ = lean_ctor_get(v___x_312_, 1);
v_isSharedCheck_330_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_330_ == 0)
{
v___x_316_ = v___x_312_;
v_isShared_317_ = v_isSharedCheck_330_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_a_314_);
lean_inc(v_a_313_);
lean_dec(v___x_312_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_330_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
lean_inc_ref(v___y_307_);
v___x_318_ = l_Lean_Fmt_Layouts_sepLines(v___y_307_, v___y_305_, v___x_303_);
lean_dec_ref(v___y_305_);
v___x_319_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_318_);
v___x_320_ = l_Lean_Fmt_Layouts_whereDeclaration(v_signature_253_, v___y_310_, v___x_319_);
v___x_321_ = lean_unsigned_to_nat(3u);
v___x_322_ = lean_mk_empty_array_with_capacity(v___x_321_);
v___x_323_ = lean_array_push(v___x_322_, v___x_320_);
v___x_324_ = lean_array_push(v___x_323_, v___y_306_);
v___x_325_ = lean_array_push(v___x_324_, v_a_313_);
v___x_326_ = l_Lean_Fmt_Layouts_retainedWhitespace(v___x_325_);
lean_dec_ref(v___x_325_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 0, v___x_326_);
v___x_328_ = v___x_316_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_326_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_a_314_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
else
{
lean_dec_ref(v___y_310_);
lean_dec_ref(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec_ref(v_signature_253_);
return v___x_312_;
}
}
}
v___jp_266_:
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_Fmt_fmt_x3f(v___y_274_, v___y_272_, v___y_271_);
if (lean_ptr_tag(v___x_275_) == 0)
{
lean_object* v_a_276_; lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_298_; 
v_a_276_ = lean_ctor_get(v___x_275_, 0);
v_a_277_ = lean_ctor_get(v___x_275_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_275_);
if (v_isSharedCheck_298_ == 0)
{
v___x_279_ = v___x_275_;
v_isShared_280_ = v_isSharedCheck_298_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_inc(v_a_276_);
lean_dec(v___x_275_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_298_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
lean_inc_ref(v___y_270_);
v___x_281_ = l_Lean_Fmt_Layouts_sepLines(v___y_270_, v___y_273_, v___x_263_);
lean_dec_ref(v___y_273_);
v___x_282_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_281_);
v___x_283_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_284_ = 1;
v___x_285_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set_uint8(v___x_285_, sizeof(void*)*1, v___x_265_);
lean_ctor_set_uint8(v___x_285_, sizeof(void*)*1 + 1, v___x_284_);
v___x_286_ = l_Lean_Fmt_Layouts_bracketed(v___y_269_, v___x_282_, v___y_267_, v___x_285_);
v___x_287_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_288_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_signature_253_, v___x_287_, v___x_286_, v___x_263_);
v___x_289_ = lean_unsigned_to_nat(3u);
v___x_290_ = lean_mk_empty_array_with_capacity(v___x_289_);
v___x_291_ = lean_array_push(v___x_290_, v___x_288_);
v___x_292_ = lean_array_push(v___x_291_, v___y_268_);
v___x_293_ = lean_array_push(v___x_292_, v_a_276_);
v___x_294_ = l_Lean_Fmt_Layouts_retainedWhitespace(v___x_293_);
lean_dec_ref(v___x_293_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 0, v___x_294_);
v___x_296_ = v___x_279_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_294_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_a_277_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
else
{
lean_dec_ref(v___y_273_);
lean_dec_ref(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec_ref(v_signature_253_);
return v___x_275_;
}
}
}
else
{
lean_object* v___x_461_; 
lean_dec(v___x_262_);
v___x_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_461_, 0, v_signature_253_);
lean_ctor_set(v___x_461_, 1, v_a_256_);
return v___x_461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithOptConfig___boxed(lean_object* v_signature_462_, lean_object* v_config_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lake_Formatters_fmtWithOptConfig(v_signature_462_, v_config_463_, v_a_464_, v_a_465_);
lean_dec_ref(v_a_464_);
return v_res_466_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_DeclUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Formatters_DSL_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtIdentOrStr___regBuiltin_Lake_Formatters_fmtIdentOrStr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtDeclField___regBuiltin_Lake_Formatters_fmtDeclField__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtBracketedSimpleBinder___regBuiltin_Lake_Formatters_fmtBracketedSimpleBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_DeclUtil_0__Lake_Formatters_fmtSimpleBinder___regBuiltin_Lake_Formatters_fmtSimpleBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Formatters_DSL_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lake_DSL_DeclUtil(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Formatters_DSL_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Formatters_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Formatters_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Formatters_DSL_DeclUtil(builtin);
}
#ifdef __cplusplus
}
#endif
