// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Conv
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Init.Tactics meta import Init.Conv import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimpLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtExtractLetsLike___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
lean_object* l_Lean_Fmt_fmtRwLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtCaseDeclaration___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Fmt_fmtNextLike___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Fmt_fmtAltsTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtLiftLetsLike(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Conv"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "convSeq1Indented"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__4_value),LEAN_SCALAR_PTR_LITERAL(249, 35, 202, 76, 198, 168, 114, 30)}};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtConvSeq1Indented___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Fmt_fmtConvSeq1Indented___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq1Indented(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq1Indented___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtConvSeq1Indented"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 127, 99, 68, 13, 120, 107)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvSeqBracketed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "convSeqBracketed"};
static const lean_object* l_Lean_Fmt_fmtConvSeqBracketed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 46, 60, 206, 104, 220, 125, 67)}};
static const lean_object* l_Lean_Fmt_fmtConvSeqBracketed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSeqBracketed___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeqBracketed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeqBracketed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtConvSeqBracketed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 26, 93, 113, 72, 79, 140, 86)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "convSeq"};
static const lean_object* l_Lean_Fmt_fmtConvSeq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(202, 81, 30, 13, 252, 23, 29, 64)}};
static const lean_object* l_Lean_Fmt_fmtConvSeq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSeq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtConvSeq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 49, 157, 188, 28, 32, 31, 188)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvOccsIndexed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "occsIndexed"};
static const lean_object* l_Lean_Fmt_fmtConvOccsIndexed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 79, 250, 218, 138, 32, 121, 144)}};
static const lean_object* l_Lean_Fmt_fmtConvOccsIndexed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvOccsIndexed___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccsIndexed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccsIndexed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtConvOccsIndexed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 217, 161, 146, 151, 132, 204, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvOccs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "occs"};
static const lean_object* l_Lean_Fmt_fmtConvOccs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvOccs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 84, 10, 70, 31, 153, 125, 43)}};
static const lean_object* l_Lean_Fmt_fmtConvOccs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvOccs___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccs___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtConvOccs"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 76, 80, 30, 121, 17, 251, 9)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvArgArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtConvArgArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtConvArgArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvArgArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "argArg"};
static const lean_object* l_Lean_Fmt_fmtConvArgArg___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__3_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(59, 211, 157, 2, 56, 142, 56, 136)}};
static const lean_object* l_Lean_Fmt_fmtConvArgArg___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvArgArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtConvArgArg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 219, 67, 222, 110, 147, 30, 183)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtConvWithAnnotateState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtConvWithAnnotateState___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvWithAnnotateState___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvWithAnnotateState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvWithAnnotateState___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "withAnnotateState"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 133, 126, 96, 213, 194, 239, 44)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtConvWithAnnotateState"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(123, 231, 198, 49, 4, 92, 117, 161)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvArgTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "arg"};
static const lean_object* l_Lean_Fmt_fmtConvArgTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvArgTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 63, 45, 128, 216, 102, 81, 96)}};
static const lean_object* l_Lean_Fmt_fmtConvArgTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvArgTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtConvArgTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 7, 40, 94, 141, 246, 2, 63)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ext"};
static const lean_object* l_Lean_Fmt_fmtConvExt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvExt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvExt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvExt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 59, 213, 100, 231, 162, 190, 80)}};
static const lean_object* l_Lean_Fmt_fmtConvExt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvExt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtConvExt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 129, 226, 100, 26, 128, 195, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvChange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "change"};
static const lean_object* l_Lean_Fmt_fmtConvChange___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvChange___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvChange___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvChange___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvChange___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvChange___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvChange___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvChange___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvChange___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvChange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvChange___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvChange___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 48, 251, 99, 118, 217, 178, 16)}};
static const lean_object* l_Lean_Fmt_fmtConvChange___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvChange___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvChange(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvChange___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtConvChange"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 117, 93, 177, 31, 116, 216, 134)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvDelta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "delta"};
static const lean_object* l_Lean_Fmt_fmtConvDelta___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDelta___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 217, 17, 26, 4, 182, 95, 121)}};
static const lean_object* l_Lean_Fmt_fmtConvDelta___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvDelta___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDelta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDelta___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvDelta"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 240, 141, 107, 4, 114, 171, 158)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unfold"};
static const lean_object* l_Lean_Fmt_fmtConvUnfold___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 13, 86, 191, 228, 222, 83, 199)}};
static const lean_object* l_Lean_Fmt_fmtConvUnfold___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvUnfold___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvUnfold(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvUnfold___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtConvUnfold"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 211, 27, 39, 2, 198, 100, 171)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvClear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "clear"};
static const lean_object* l_Lean_Fmt_fmtConvClear___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvClear___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvClear___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvClear___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvClear___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvClear___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvClear___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvClear___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvClear___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvClear___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvClear___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(207, 78, 175, 7, 2, 107, 214, 173)}};
static const lean_object* l_Lean_Fmt_fmtConvClear___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvClear___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvClear(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvClear___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvClear"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 214, 197, 154, 79, 188, 110, 246)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "convIntro___"};
static const lean_object* l_Lean_Fmt_fmtConvIntro___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 68, 154, 126, 169, 192, 138, 68)}};
static const lean_object* l_Lean_Fmt_fmtConvIntro___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvIntro___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvIntro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvIntro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvIntro"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 214, 65, 251, 217, 14, 178, 1)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvApply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "convApply_"};
static const lean_object* l_Lean_Fmt_fmtConvApply___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvApply___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvApply___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvApply___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvApply___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvApply___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvApply___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvApply___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvApply___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvApply___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvApply___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvApply___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 7, 29, 82, 157, 206, 45, 91)}};
static const lean_object* l_Lean_Fmt_fmtConvApply___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvApply___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvApply(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvApply___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvApply"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 165, 70, 204, 127, 165, 133, 222)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "nestedTacticCore"};
static const lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 23, 62, 30, 134, 160, 158, 203)}};
static const lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTacticCore___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTacticCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtConvNestedTacticCore"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(107, 148, 184, 191, 29, 110, 112, 207)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvNestedTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nestedTactic"};
static const lean_object* l_Lean_Fmt_fmtConvNestedTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 28, 213, 2, 207, 8, 223, 137)}};
static const lean_object* l_Lean_Fmt_fmtConvNestedTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtConvNestedTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 243, 59, 137, 83, 219, 181, 65)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvTacticInTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "convTactic"};
static const lean_object* l_Lean_Fmt_fmtConvTacticInTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 239, 251, 250, 179, 30, 250, 48)}};
static const lean_object* l_Lean_Fmt_fmtConvTacticInTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvTacticInTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTacticInTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTacticInTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtConvTacticInTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 58, 90, 40, 36, 165, 156, 7)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvConvSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "convConvSeq"};
static const lean_object* l_Lean_Fmt_fmtConvConvSeq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvConvSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 85, 97, 250, 95, 212, 248, 253)}};
static const lean_object* l_Lean_Fmt_fmtConvConvSeq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvConvSeq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvConvSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvConvSeq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtConvConvSeq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 207, 79, 26, 94, 69, 200, 182)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvNestedConv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "nestedConv"};
static const lean_object* l_Lean_Fmt_fmtConvNestedConv___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNestedConv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 174, 232, 149, 164, 188, 109, 191)}};
static const lean_object* l_Lean_Fmt_fmtConvNestedConv___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvNestedConv___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedConv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedConv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtConvNestedConv"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 44, 246, 253, 45, 113, 88, 16)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Fmt_fmtConvParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 172, 52, 155, 88, 222, 189, 57)}};
static const lean_object* l_Lean_Fmt_fmtConvParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 6, 254, 118, 22, 47, 118, 26)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvAllGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "allGoals"};
static const lean_object* l_Lean_Fmt_fmtConvAllGoals___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAllGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 55, 182, 70, 128, 26, 115, 15)}};
static const lean_object* l_Lean_Fmt_fmtConvAllGoals___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvAllGoals___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAllGoals(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAllGoals___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtConvAllGoals"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 195, 9, 113, 245, 16, 32, 33)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvAnyGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "anyGoals"};
static const lean_object* l_Lean_Fmt_fmtConvAnyGoals___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvAnyGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 41, 143, 75, 238, 57, 26, 246)}};
static const lean_object* l_Lean_Fmt_fmtConvAnyGoals___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvAnyGoals___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAnyGoals(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAnyGoals___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtConvAnyGoals"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 241, 7, 158, 2, 89, 79, 212)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvFocus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "focus"};
static const lean_object* l_Lean_Fmt_fmtConvFocus___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFocus___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 104, 36, 236, 86, 45, 58, 207)}};
static const lean_object* l_Lean_Fmt_fmtConvFocus___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvFocus___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFocus(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFocus___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvFocus"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 45, 182, 213, 244, 173, 107, 180)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "failIfSuccess"};
static const lean_object* l_Lean_Fmt_fmtConvFailIfSuccess___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 74, 242, 37, 111, 42, 66, 94)}};
static const lean_object* l_Lean_Fmt_fmtConvFailIfSuccess___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvFailIfSuccess___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFailIfSuccess(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFailIfSuccess___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtConvFailIfSuccess"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 22, 242, 52, 246, 45, 130, 179)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvTry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "convTry_"};
static const lean_object* l_Lean_Fmt_fmtConvTry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvTry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvTry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTry___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTry___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvTry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 99, 115, 76, 123, 72, 244, 211)}};
static const lean_object* l_Lean_Fmt_fmtConvTry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvTry___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtConvTry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 137, 132, 125, 192, 33, 161, 238)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvRepeat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "convRepeat_"};
static const lean_object* l_Lean_Fmt_fmtConvRepeat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRepeat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 38, 239, 209, 98, 101, 29, 196)}};
static const lean_object* l_Lean_Fmt_fmtConvRepeat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvRepeat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRepeat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRepeat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtConvRepeat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 221, 186, 152, 53, 84, 80, 18)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvCase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "case"};
static const lean_object* l_Lean_Fmt_fmtConvCase___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvCase___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvCase___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvCase___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 23, 91, 126, 214, 77, 25, 163)}};
static const lean_object* l_Lean_Fmt_fmtConvCase___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvCase___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtConvCase"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 189, 51, 121, 235, 99, 229, 218)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvCase_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "case'"};
static const lean_object* l_Lean_Fmt_fmtConvCase_x27___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCase_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 157, 98, 160, 189, 128, 94, 31)}};
static const lean_object* l_Lean_Fmt_fmtConvCase_x27___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvCase_x27___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase_x27___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvCase'"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 236, 87, 106, 159, 182, 178, 20)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvNext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "convNext__=>_"};
static const lean_object* l_Lean_Fmt_fmtConvNext___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvNext___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvNext___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNext___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNext___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNext___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNext___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNext___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNext___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvNext___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvNext___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvNext___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 255, 234, 0, 142, 69, 158, 51)}};
static const lean_object* l_Lean_Fmt_fmtConvNext___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvNext___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNext___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtConvNext"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 245, 20, 217, 186, 31, 159, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvDot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 6, .m_data = "conv·_"};
static const lean_object* l_Lean_Fmt_fmtConvDot___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvDot___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvDot___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDot___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDot___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDot___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDot___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDot___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDot___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDot___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvDot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 17, 134, 179, 95, 143, 156, 206)}};
static const lean_object* l_Lean_Fmt_fmtConvDot___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvDot___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDot(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDot___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtConvDot"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 179, 175, 34, 152, 219, 0, 14)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqFocus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtConvSeqFocus___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSeqFocus___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSeqFocus___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSeqFocus___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtConvSeqFocus___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSeqFocus___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtConvSeqFocus___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtConvSeqFocus___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtConvSeqFocus___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtConvSeqFocus___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtConvSeqFocus___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtConvSeqFocus___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeqFocus;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "conv_<;>_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 57, 152, 10, 187, 180, 111, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtConvSeqFocus"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(177, 47, 203, 168, 236, 215, 84, 112)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvRw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "convRw__"};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 150, 200, 64, 217, 142, 60, 16)}};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvRw___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtConvRw___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rwRuleSeq"};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRw___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvRw___closed__4_value),LEAN_SCALAR_PTR_LITERAL(170, 212, 96, 120, 212, 17, 101, 100)}};
static const lean_object* l_Lean_Fmt_fmtConvRw___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtConvRw___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRw___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtConvRw"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 185, 145, 40, 254, 164, 24, 164)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvErw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "convErw__"};
static const lean_object* l_Lean_Fmt_fmtConvErw___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvErw___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvErw___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvErw___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvErw___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvErw___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvErw___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvErw___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvErw___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvErw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvErw___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvErw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 240, 248, 235, 235, 171, 22, 12)}};
static const lean_object* l_Lean_Fmt_fmtConvErw___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvErw___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvErw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvErw___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtConvErw"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 101, 186, 13, 112, 1, 87, 42)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvRewrite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l_Lean_Fmt_fmtConvRewrite___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvRewrite___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 123, 122, 14, 133, 216, 210, 10)}};
static const lean_object* l_Lean_Fmt_fmtConvRewrite___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvRewrite___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRewrite(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRewrite___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtConvRewrite"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 229, 24, 127, 139, 230, 47, 14)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Fmt_fmtConvSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 165, 42, 136, 187, 206, 234, 202)}};
static const lean_object* l_Lean_Fmt_fmtConvSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvSimp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "discharger"};
static const lean_object* l_Lean_Fmt_fmtConvSimp___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(233, 186, 255, 143, 150, 72, 152, 71)}};
static const lean_object* l_Lean_Fmt_fmtConvSimp___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvSimp___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtConvSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 252, 2, 233, 12, 44, 163, 131)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvDSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dsimp"};
static const lean_object* l_Lean_Fmt_fmtConvDSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 35, 2, 104, 74, 78, 120, 9)}};
static const lean_object* l_Lean_Fmt_fmtConvDSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvDSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 66, 86, 107, 169, 200, 73, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvSimpTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpTrace"};
static const lean_object* l_Lean_Fmt_fmtConvSimpTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 24, 207, 89, 155, 142, 251, 55)}};
static const lean_object* l_Lean_Fmt_fmtConvSimpTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvSimpTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simpArgs"};
static const lean_object* l_Lean_Fmt_fmtConvSimpTrace___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvSimpTrace___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(158, 198, 190, 154, 66, 126, 242, 208)}};
static const lean_object* l_Lean_Fmt_fmtConvSimpTrace___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvSimpTrace___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimpTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimpTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtConvSimpTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(218, 22, 130, 248, 42, 143, 23, 93)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvDSimpTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dsimpTrace"};
static const lean_object* l_Lean_Fmt_fmtConvDSimpTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 139, 45, 80, 126, 130, 141, 19)}};
static const lean_object* l_Lean_Fmt_fmtConvDSimpTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvDSimpTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "dsimpArgs"};
static const lean_object* l_Lean_Fmt_fmtConvDSimpTrace___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 87, 141, 148, 80, 213, 108, 207)}};
static const lean_object* l_Lean_Fmt_fmtConvDSimpTrace___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvDSimpTrace___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimpTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimpTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtConvDSimpTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 232, 230, 37, 208, 63, 190, 60)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "pattern"};
static const lean_object* l_Lean_Fmt_fmtConvPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 139, 144, 223, 221, 17, 152, 53)}};
static const lean_object* l_Lean_Fmt_fmtConvPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtConvPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 57, 60, 234, 206, 82, 253, 203)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvExtractLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "extractLets"};
static const lean_object* l_Lean_Fmt_fmtConvExtractLets___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvExtractLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 111, 123, 142, 92, 98, 88, 43)}};
static const lean_object* l_Lean_Fmt_fmtConvExtractLets___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvExtractLets___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExtractLets(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExtractLets___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtConvExtractLets"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 39, 137, 211, 109, 184, 16, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvLiftLets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "liftLets"};
static const lean_object* l_Lean_Fmt_fmtConvLiftLets___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvLiftLets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 68, 102, 93, 72, 158, 25, 211)}};
static const lean_object* l_Lean_Fmt_fmtConvLiftLets___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvLiftLets___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvLiftLets(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvLiftLets___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtConvLiftLets"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 52, 98, 79, 152, 142, 128, 116)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvEnterPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "enterPattern"};
static const lean_object* l_Lean_Fmt_fmtConvEnterPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 190, 181, 104, 228, 19, 208, 104)}};
static const lean_object* l_Lean_Fmt_fmtConvEnterPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtConvEnterPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 216, 150, 29, 30, 229, 86, 218)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvEnterArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "enterArg"};
static const lean_object* l_Lean_Fmt_fmtConvEnterArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 39, 81, 184, 62, 123, 191, 109)}};
static const lean_object* l_Lean_Fmt_fmtConvEnterArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvEnterArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Fmt_fmtConvEnterArg___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnterArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_Lean_Fmt_fmtConvEnterArg___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvEnterArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtConvEnterArg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 240, 14, 70, 202, 74, 26, 44)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvEnter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "enter"};
static const lean_object* l_Lean_Fmt_fmtConvEnter___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvEnter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 212, 211, 21, 88, 173, 115, 108)}};
static const lean_object* l_Lean_Fmt_fmtConvEnter___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvEnter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtConvEnter___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvEnter___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnter___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvEnter"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 3, 147, 49, 3, 164, 162, 16)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvFirst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "first"};
static const lean_object* l_Lean_Fmt_fmtConvFirst___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvFirst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 113, 181, 219, 229, 158, 34, 244)}};
static const lean_object* l_Lean_Fmt_fmtConvFirst___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvFirst___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFirst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFirst___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtConvFirst"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 226, 87, 71, 169, 109, 134, 118)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "conv"};
static const lean_object* l_Lean_Fmt_fmtConvTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 39, 103, 162, 58, 5, 181, 114)}};
static const lean_object* l_Lean_Fmt_fmtConvTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConvTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtConvTactic___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtConvTactic___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConvTactic___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtConvTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConvSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 125, 174, 118, 181, 47, 21, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq1Indented(lean_object* v_x_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq1Indented___closed__5));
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
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v_convs_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_13_, v___x_20_);
lean_dec(v_x_13_);
v___x_22_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq1Indented___closed__6));
v_convs_23_ = l_Lean_Syntax_getArgs(v___x_21_);
lean_dec(v___x_21_);
v___x_24_ = lean_box(0);
v___x_25_ = l_Lean_Fmt_fmtSeq___redArg(v___x_22_, v_convs_23_, v___x_24_, v_a_14_, v_a_15_);
lean_dec_ref(v_convs_23_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq1Indented___boxed(lean_object* v_x_26_, lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_Fmt_fmtConvSeq1Indented(v_x_26_, v_a_27_, v_a_28_);
lean_dec_ref(v_a_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1(){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_37_ = l_Lean_Fmt_fmtAttribute;
v___x_38_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq1Indented___closed__5));
v___x_39_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___closed__2));
v___x_40_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvSeq1Indented___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_37_, v___x_38_, v___x_39_, v___x_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___boxed(lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1();
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeqBracketed(lean_object* v_x_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeqBracketed___closed__1));
lean_inc(v_x_52_);
v___x_56_ = l_Lean_Syntax_isOfKind(v_x_52_, v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; 
lean_dec(v_x_52_);
v___x_57_ = l_Lean_Fmt_Error_partialFormatter;
v___x_58_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v_a_54_);
return v___x_58_;
}
else
{
lean_object* v___x_59_; lean_object* v_lbTk_60_; lean_object* v___x_61_; 
v___x_59_ = lean_unsigned_to_nat(0u);
v_lbTk_60_ = l_Lean_Syntax_getArg(v_x_52_, v___x_59_);
v___x_61_ = l_Lean_Fmt_fmt(v_lbTk_60_, v_a_53_, v_a_54_);
if (lean_ptr_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v_a_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v_convs_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v_a_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_a_62_);
v_a_63_ = lean_ctor_get(v___x_61_, 1);
lean_inc(v_a_63_);
lean_dec_ref_known(v___x_61_, 2);
v___x_64_ = lean_unsigned_to_nat(1u);
v___x_65_ = l_Lean_Syntax_getArg(v_x_52_, v___x_64_);
v___x_66_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq1Indented___closed__6));
v_convs_67_ = l_Lean_Syntax_getArgs(v___x_65_);
lean_dec(v___x_65_);
v___x_68_ = lean_box(0);
v___x_69_ = l_Lean_Fmt_fmtSeq___redArg(v___x_66_, v_convs_67_, v___x_68_, v_a_53_, v_a_63_);
lean_dec_ref(v_convs_67_);
if (lean_ptr_tag(v___x_69_) == 0)
{
lean_object* v_a_70_; lean_object* v_a_71_; lean_object* v___x_72_; lean_object* v_rbTk_73_; lean_object* v___x_74_; 
v_a_70_ = lean_ctor_get(v___x_69_, 0);
lean_inc(v_a_70_);
v_a_71_ = lean_ctor_get(v___x_69_, 1);
lean_inc(v_a_71_);
lean_dec_ref_known(v___x_69_, 2);
v___x_72_ = lean_unsigned_to_nat(2u);
v_rbTk_73_ = l_Lean_Syntax_getArg(v_x_52_, v___x_72_);
lean_dec(v_x_52_);
v___x_74_ = l_Lean_Fmt_fmt(v_rbTk_73_, v_a_53_, v_a_71_);
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v_a_75_; lean_object* v_a_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_87_; 
v_a_75_ = lean_ctor_get(v___x_74_, 0);
v_a_76_ = lean_ctor_get(v___x_74_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_87_ == 0)
{
v___x_78_ = v___x_74_;
v_isShared_79_ = v_isSharedCheck_87_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_a_76_);
lean_inc(v_a_75_);
lean_dec(v___x_74_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_87_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_80_; uint8_t v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_85_; 
v___x_80_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_81_ = 1;
v___x_82_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_82_, 0, v___x_80_);
lean_ctor_set_uint8(v___x_82_, sizeof(void*)*1, v___x_56_);
lean_ctor_set_uint8(v___x_82_, sizeof(void*)*1 + 1, v___x_81_);
v___x_83_ = l_Lean_Fmt_Layouts_bracketed(v_a_62_, v_a_70_, v_a_75_, v___x_82_);
if (v_isShared_79_ == 0)
{
lean_ctor_set(v___x_78_, 0, v___x_83_);
v___x_85_ = v___x_78_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v___x_83_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_a_76_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
return v___x_85_;
}
}
}
else
{
lean_dec(v_a_70_);
lean_dec(v_a_62_);
return v___x_74_;
}
}
else
{
lean_dec(v_a_62_);
lean_dec(v_x_52_);
return v___x_69_;
}
}
else
{
lean_dec(v_x_52_);
return v___x_61_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeqBracketed___boxed(lean_object* v_x_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_Fmt_fmtConvSeqBracketed(v_x_88_, v_a_89_, v_a_90_);
lean_dec_ref(v_a_89_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1(){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_98_ = l_Lean_Fmt_fmtAttribute;
v___x_99_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeqBracketed___closed__1));
v___x_100_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___closed__1));
v___x_101_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvSeqBracketed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_98_, v___x_99_, v___x_100_, v___x_101_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___boxed(lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1();
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq(lean_object* v_x_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v_x_113_);
v___x_117_ = l_Lean_Syntax_isOfKind(v_x_113_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
lean_dec(v_x_113_);
v___x_118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v_a_115_);
return v___x_119_;
}
else
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_120_ = lean_unsigned_to_nat(0u);
v___x_121_ = l_Lean_Syntax_getArg(v_x_113_, v___x_120_);
lean_dec(v_x_113_);
v___x_122_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeqBracketed___closed__1));
lean_inc(v___x_121_);
v___x_123_ = l_Lean_Syntax_isOfKind(v___x_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq1Indented___closed__5));
lean_inc(v___x_121_);
v___x_125_ = l_Lean_Syntax_isOfKind(v___x_121_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v___x_121_);
v___x_126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_115_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; 
v___x_128_ = l_Lean_Fmt_fmt(v___x_121_, v_a_114_, v_a_115_);
return v___x_128_;
}
}
else
{
lean_object* v___x_129_; 
v___x_129_ = l_Lean_Fmt_fmt(v___x_121_, v_a_114_, v_a_115_);
return v___x_129_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSeq___boxed(lean_object* v_x_130_, lean_object* v_a_131_, lean_object* v_a_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Lean_Fmt_fmtConvSeq(v_x_130_, v_a_131_, v_a_132_);
lean_dec_ref(v_a_131_);
return v_res_133_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1(){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_140_ = l_Lean_Fmt_fmtAttribute;
v___x_141_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
v___x_142_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___closed__1));
v___x_143_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvSeq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_140_, v___x_141_, v___x_142_, v___x_143_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___boxed(lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1();
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccsIndexed(lean_object* v_x_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_158_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccsIndexed___closed__1));
lean_inc(v_x_155_);
v___x_159_ = l_Lean_Syntax_isOfKind(v_x_155_, v___x_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; lean_object* v___x_161_; 
lean_dec(v_x_155_);
v___x_160_ = l_Lean_Fmt_Error_partialFormatter;
v___x_161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
lean_ctor_set(v___x_161_, 1, v_a_157_);
return v___x_161_;
}
else
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v_nums_164_; lean_object* v___x_165_; 
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = l_Lean_Syntax_getArg(v_x_155_, v___x_162_);
lean_dec(v_x_155_);
v_nums_164_ = l_Lean_Syntax_getArgs(v___x_163_);
lean_dec(v___x_163_);
v___x_165_ = l_Lean_Fmt_fmtArray___redArg(v_nums_164_, v_a_156_, v_a_157_);
if (lean_ptr_tag(v___x_165_) == 0)
{
lean_object* v_a_166_; lean_object* v_a_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_175_; 
v_a_166_ = lean_ctor_get(v___x_165_, 0);
v_a_167_ = lean_ctor_get(v___x_165_, 1);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_165_);
if (v_isSharedCheck_175_ == 0)
{
v___x_169_ = v___x_165_;
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_a_167_);
lean_inc(v_a_166_);
lean_dec(v___x_165_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_171_ = l_Lean_Fmt_Layouts_fill(v_a_166_);
lean_dec(v_a_166_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_171_);
v___x_173_ = v___x_169_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_a_167_);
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
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_184_; 
v_a_176_ = lean_ctor_get(v___x_165_, 0);
v_a_177_ = lean_ctor_get(v___x_165_, 1);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_165_);
if (v_isSharedCheck_184_ == 0)
{
v___x_179_ = v___x_165_;
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_inc(v_a_176_);
lean_dec(v___x_165_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_182_; 
if (v_isShared_180_ == 0)
{
v___x_182_ = v___x_179_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_a_176_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_a_177_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccsIndexed___boxed(lean_object* v_x_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_Fmt_fmtConvOccsIndexed(v_x_185_, v_a_186_, v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1(){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_195_ = l_Lean_Fmt_fmtAttribute;
v___x_196_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccsIndexed___closed__1));
v___x_197_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___closed__1));
v___x_198_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvOccsIndexed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_195_, v___x_196_, v___x_197_, v___x_198_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___boxed(lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1();
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccs(lean_object* v_x_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_213_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccs___closed__1));
lean_inc(v_x_210_);
v___x_214_ = l_Lean_Syntax_isOfKind(v_x_210_, v___x_213_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; lean_object* v___x_216_; 
lean_dec(v_x_210_);
v___x_215_ = l_Lean_Fmt_Error_partialFormatter;
v___x_216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
lean_ctor_set(v___x_216_, 1, v_a_212_);
return v___x_216_;
}
else
{
lean_object* v___x_217_; lean_object* v_lbTk_218_; lean_object* v___x_219_; lean_object* v_occsTk_220_; lean_object* v___x_221_; lean_object* v_colonEqTk_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v_rbTk_226_; lean_object* v___x_227_; 
v___x_217_ = lean_unsigned_to_nat(0u);
v_lbTk_218_ = l_Lean_Syntax_getArg(v_x_210_, v___x_217_);
v___x_219_ = lean_unsigned_to_nat(1u);
v_occsTk_220_ = l_Lean_Syntax_getArg(v_x_210_, v___x_219_);
v___x_221_ = lean_unsigned_to_nat(2u);
v_colonEqTk_222_ = l_Lean_Syntax_getArg(v_x_210_, v___x_221_);
v___x_223_ = lean_unsigned_to_nat(3u);
v___x_224_ = l_Lean_Syntax_getArg(v_x_210_, v___x_223_);
v___x_225_ = lean_unsigned_to_nat(4u);
v_rbTk_226_ = l_Lean_Syntax_getArg(v_x_210_, v___x_225_);
lean_dec(v_x_210_);
v___x_227_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_218_, v_occsTk_220_, v_colonEqTk_222_, v___x_224_, v_rbTk_226_, v_a_211_, v_a_212_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvOccs___boxed(lean_object* v_x_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Fmt_fmtConvOccs(v_x_228_, v_a_229_, v_a_230_);
lean_dec_ref(v_a_229_);
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1(){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_238_ = l_Lean_Fmt_fmtAttribute;
v___x_239_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccs___closed__1));
v___x_240_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___closed__1));
v___x_241_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvOccs___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_238_, v___x_239_, v___x_240_, v___x_241_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___boxed(lean_object* v_a_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1();
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgArg(lean_object* v_x_256_, lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
lean_object* v___y_260_; lean_object* v_negTk_x3f_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_292_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgArg___closed__3));
lean_inc(v_x_256_);
v___x_293_ = l_Lean_Syntax_isOfKind(v_x_256_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_dec(v_x_256_);
v___x_294_ = l_Lean_Fmt_Error_partialFormatter;
v___x_295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v_a_258_);
return v___x_295_;
}
else
{
lean_object* v___x_296_; lean_object* v_atTk_x3f_298_; lean_object* v___y_299_; lean_object* v___y_300_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_310_ = l_Lean_Syntax_getArg(v_x_256_, v___x_296_);
v___x_311_ = l_Lean_Syntax_isNone(v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_310_);
v___x_313_ = l_Lean_Syntax_matchesNull(v___x_310_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___x_315_; 
lean_dec(v___x_310_);
lean_dec(v_x_256_);
v___x_314_ = l_Lean_Fmt_Error_partialFormatter;
v___x_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v_a_258_);
return v___x_315_;
}
else
{
lean_object* v_atTk_x3f_316_; lean_object* v___x_317_; 
v_atTk_x3f_316_ = l_Lean_Syntax_getArg(v___x_310_, v___x_296_);
lean_dec(v___x_310_);
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v_atTk_x3f_316_);
v_atTk_x3f_298_ = v___x_317_;
v___y_299_ = v_a_257_;
v___y_300_ = v_a_258_;
goto v___jp_297_;
}
}
else
{
lean_object* v___x_318_; 
lean_dec(v___x_310_);
v___x_318_ = lean_box(0);
v_atTk_x3f_298_ = v___x_318_;
v___y_299_ = v_a_257_;
v___y_300_ = v_a_258_;
goto v___jp_297_;
}
v___jp_297_:
{
lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_301_ = lean_unsigned_to_nat(1u);
v___x_302_ = l_Lean_Syntax_getArg(v_x_256_, v___x_301_);
v___x_303_ = l_Lean_Syntax_isNone(v___x_302_);
if (v___x_303_ == 0)
{
uint8_t v___x_304_; 
lean_inc(v___x_302_);
v___x_304_ = l_Lean_Syntax_matchesNull(v___x_302_, v___x_301_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec(v___x_302_);
lean_dec(v_atTk_x3f_298_);
lean_dec(v_x_256_);
v___x_305_ = l_Lean_Fmt_Error_partialFormatter;
v___x_306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___y_300_);
return v___x_306_;
}
else
{
lean_object* v_negTk_x3f_307_; lean_object* v___x_308_; 
v_negTk_x3f_307_ = l_Lean_Syntax_getArg(v___x_302_, v___x_296_);
lean_dec(v___x_302_);
v___x_308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_308_, 0, v_negTk_x3f_307_);
v___y_260_ = v_atTk_x3f_298_;
v_negTk_x3f_261_ = v___x_308_;
v___y_262_ = v___y_299_;
v___y_263_ = v___y_300_;
goto v___jp_259_;
}
}
else
{
lean_object* v___x_309_; 
lean_dec(v___x_302_);
v___x_309_ = lean_box(0);
v___y_260_ = v_atTk_x3f_298_;
v_negTk_x3f_261_ = v___x_309_;
v___y_262_ = v___y_299_;
v___y_263_ = v___y_300_;
goto v___jp_259_;
}
}
}
v___jp_259_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_264_ = lean_unsigned_to_nat(2u);
v___x_265_ = l_Lean_Syntax_getArg(v_x_256_, v___x_264_);
lean_dec(v_x_256_);
v___x_266_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgArg___closed__1));
lean_inc(v___x_265_);
v___x_267_ = l_Lean_Syntax_isOfKind(v___x_265_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec(v___x_265_);
lean_dec(v_negTk_x3f_261_);
lean_dec(v___y_260_);
v___x_268_ = l_Lean_Fmt_Error_partialFormatter;
v___x_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___y_263_);
return v___x_269_;
}
else
{
lean_object* v___x_270_; 
v___x_270_ = l_Lean_Fmt_fmt_x3f(v___y_260_, v___y_262_, v___y_263_);
if (lean_ptr_tag(v___x_270_) == 0)
{
lean_object* v_a_271_; lean_object* v_a_272_; lean_object* v___x_273_; 
v_a_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_271_);
v_a_272_ = lean_ctor_get(v___x_270_, 1);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_270_, 2);
v___x_273_ = l_Lean_Fmt_fmt_x3f(v_negTk_x3f_261_, v___y_262_, v_a_272_);
if (lean_ptr_tag(v___x_273_) == 0)
{
lean_object* v_a_274_; lean_object* v_a_275_; lean_object* v___x_276_; 
v_a_274_ = lean_ctor_get(v___x_273_, 0);
lean_inc(v_a_274_);
v_a_275_ = lean_ctor_get(v___x_273_, 1);
lean_inc(v_a_275_);
lean_dec_ref_known(v___x_273_, 2);
v___x_276_ = l_Lean_Fmt_fmt(v___x_265_, v___y_262_, v_a_275_);
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; lean_object* v_a_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_291_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
v_a_278_ = lean_ctor_get(v___x_276_, 1);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_291_ == 0)
{
v___x_280_ = v___x_276_;
v_isShared_281_ = v_isSharedCheck_291_;
goto v_resetjp_279_;
}
else
{
lean_inc(v_a_278_);
lean_inc(v_a_277_);
lean_dec(v___x_276_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_291_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_282_ = lean_unsigned_to_nat(3u);
v___x_283_ = lean_mk_empty_array_with_capacity(v___x_282_);
v___x_284_ = lean_array_push(v___x_283_, v_a_271_);
v___x_285_ = lean_array_push(v___x_284_, v_a_274_);
v___x_286_ = lean_array_push(v___x_285_, v_a_277_);
v___x_287_ = l_Lean_Fmt_Layouts_atomic(v___x_286_);
lean_dec_ref(v___x_286_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 0, v___x_287_);
v___x_289_ = v___x_280_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_a_278_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
else
{
lean_dec(v_a_274_);
lean_dec(v_a_271_);
return v___x_276_;
}
}
else
{
lean_dec(v_a_271_);
lean_dec(v___x_265_);
return v___x_273_;
}
}
else
{
lean_dec(v___x_265_);
lean_dec(v_negTk_x3f_261_);
return v___x_270_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgArg___boxed(lean_object* v_x_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_Fmt_fmtConvArgArg(v_x_319_, v_a_320_, v_a_321_);
lean_dec_ref(v_a_320_);
return v_res_322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1(){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_329_ = l_Lean_Fmt_fmtAttribute;
v___x_330_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgArg___closed__3));
v___x_331_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___closed__1));
v___x_332_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvArgArg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_329_, v___x_330_, v___x_331_, v___x_332_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___boxed(lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1();
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvWithAnnotateState(lean_object* v_stx_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = lean_unsigned_to_nat(0u);
v___x_344_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_340_, v___x_343_, v_a_342_);
if (lean_ptr_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_345_);
v_a_346_ = lean_ctor_get(v___x_344_, 1);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_344_, 2);
v___x_347_ = lean_unsigned_to_nat(1u);
v___x_348_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_340_, v___x_347_, v_a_346_);
if (lean_ptr_tag(v___x_348_) == 0)
{
lean_object* v_a_349_; lean_object* v_a_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_a_349_ = lean_ctor_get(v___x_348_, 0);
lean_inc(v_a_349_);
v_a_350_ = lean_ctor_get(v___x_348_, 1);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_348_, 2);
v___x_351_ = lean_unsigned_to_nat(2u);
v___x_352_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_340_, v___x_351_, v_a_350_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v_a_354_; lean_object* v___x_355_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_353_);
v_a_354_ = lean_ctor_get(v___x_352_, 1);
lean_inc(v_a_354_);
lean_dec_ref_known(v___x_352_, 2);
v___x_355_ = l_Lean_Fmt_fmt(v_a_345_, v_a_341_, v_a_354_);
if (lean_ptr_tag(v___x_355_) == 0)
{
lean_object* v_a_356_; lean_object* v_a_357_; lean_object* v___x_358_; 
v_a_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc(v_a_356_);
v_a_357_ = lean_ctor_get(v___x_355_, 1);
lean_inc(v_a_357_);
lean_dec_ref_known(v___x_355_, 2);
v___x_358_ = l_Lean_Fmt_fmt(v_a_349_, v_a_341_, v_a_357_);
if (lean_ptr_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; lean_object* v_a_360_; lean_object* v___x_361_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc(v_a_359_);
v_a_360_ = lean_ctor_get(v___x_358_, 1);
lean_inc(v_a_360_);
lean_dec_ref_known(v___x_358_, 2);
v___x_361_ = l_Lean_Fmt_fmt(v_a_353_, v_a_341_, v_a_360_);
if (lean_ptr_tag(v___x_361_) == 0)
{
lean_object* v_a_362_; lean_object* v_a_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_377_; 
v_a_362_ = lean_ctor_get(v___x_361_, 0);
v_a_363_ = lean_ctor_get(v___x_361_, 1);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_361_);
if (v_isSharedCheck_377_ == 0)
{
v___x_365_ = v___x_361_;
v_isShared_366_ = v_isSharedCheck_377_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_a_363_);
lean_inc(v_a_362_);
lean_dec(v___x_361_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_377_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_375_; 
v___x_367_ = lean_unsigned_to_nat(3u);
v___x_368_ = lean_mk_empty_array_with_capacity(v___x_367_);
v___x_369_ = lean_array_push(v___x_368_, v_a_356_);
v___x_370_ = lean_array_push(v___x_369_, v_a_359_);
v___x_371_ = lean_array_push(v___x_370_, v_a_362_);
v___x_372_ = ((lean_object*)(l_Lean_Fmt_fmtConvWithAnnotateState___closed__0));
v___x_373_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_371_, v___x_372_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 0, v___x_373_);
v___x_375_ = v___x_365_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_376_, 1, v_a_363_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
return v___x_375_;
}
}
}
else
{
lean_dec(v_a_359_);
lean_dec(v_a_356_);
return v___x_361_;
}
}
else
{
lean_dec(v_a_356_);
lean_dec(v_a_353_);
return v___x_358_;
}
}
else
{
lean_dec(v_a_353_);
lean_dec(v_a_349_);
return v___x_355_;
}
}
else
{
lean_object* v_a_378_; lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_386_; 
lean_dec(v_a_349_);
lean_dec(v_a_345_);
v_a_378_ = lean_ctor_get(v___x_352_, 0);
v_a_379_ = lean_ctor_get(v___x_352_, 1);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_386_ == 0)
{
v___x_381_ = v___x_352_;
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_inc(v_a_378_);
lean_dec(v___x_352_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_384_; 
if (v_isShared_382_ == 0)
{
v___x_384_ = v___x_381_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_a_378_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_a_379_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
}
else
{
lean_object* v_a_387_; lean_object* v_a_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_395_; 
lean_dec(v_a_345_);
v_a_387_ = lean_ctor_get(v___x_348_, 0);
v_a_388_ = lean_ctor_get(v___x_348_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_395_ == 0)
{
v___x_390_ = v___x_348_;
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_a_388_);
lean_inc(v_a_387_);
lean_dec(v___x_348_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_391_ == 0)
{
v___x_393_ = v___x_390_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_a_387_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_a_388_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
}
else
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
v_a_396_ = lean_ctor_get(v___x_344_, 0);
v_a_397_ = lean_ctor_get(v___x_344_, 1);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_344_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_inc(v_a_396_);
lean_dec(v___x_344_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_396_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_a_397_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvWithAnnotateState___boxed(lean_object* v_stx_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_Fmt_fmtConvWithAnnotateState(v_stx_405_, v_a_406_, v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_stx_405_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1(){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_422_ = l_Lean_Fmt_fmtAttribute;
v___x_423_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__1));
v___x_424_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___closed__3));
v___x_425_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvWithAnnotateState___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_422_, v___x_423_, v___x_424_, v___x_425_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___boxed(lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1();
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgTactic(lean_object* v_x_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgTactic___closed__1));
lean_inc(v_x_437_);
v___x_441_ = l_Lean_Syntax_isOfKind(v_x_437_, v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; lean_object* v___x_443_; 
lean_dec(v_x_437_);
v___x_442_ = l_Lean_Fmt_Error_partialFormatter;
v___x_443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_442_);
lean_ctor_set(v___x_443_, 1, v_a_439_);
return v___x_443_;
}
else
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_444_ = lean_unsigned_to_nat(1u);
v___x_445_ = l_Lean_Syntax_getArg(v_x_437_, v___x_444_);
v___x_446_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgArg___closed__3));
lean_inc(v___x_445_);
v___x_447_ = l_Lean_Syntax_isOfKind(v___x_445_, v___x_446_);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; lean_object* v___x_449_; 
lean_dec(v___x_445_);
lean_dec(v_x_437_);
v___x_448_ = l_Lean_Fmt_Error_partialFormatter;
v___x_449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
lean_ctor_set(v___x_449_, 1, v_a_439_);
return v___x_449_;
}
else
{
lean_object* v___x_450_; lean_object* v_argTk_451_; lean_object* v___x_452_; 
v___x_450_ = lean_unsigned_to_nat(0u);
v_argTk_451_ = l_Lean_Syntax_getArg(v_x_437_, v___x_450_);
lean_dec(v_x_437_);
v___x_452_ = l_Lean_Fmt_fmt(v_argTk_451_, v_a_438_, v_a_439_);
if (lean_ptr_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; lean_object* v_a_454_; lean_object* v___x_455_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_453_);
v_a_454_ = lean_ctor_get(v___x_452_, 1);
lean_inc(v_a_454_);
lean_dec_ref_known(v___x_452_, 2);
v___x_455_ = l_Lean_Fmt_fmt(v___x_445_, v_a_438_, v_a_454_);
if (lean_ptr_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v_a_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_471_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
v_a_457_ = lean_ctor_get(v___x_455_, 1);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_471_ == 0)
{
v___x_459_ = v___x_455_;
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_a_457_);
lean_inc(v_a_456_);
lean_dec(v___x_455_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_469_; 
v___x_461_ = lean_unsigned_to_nat(2u);
v___x_462_ = lean_mk_empty_array_with_capacity(v___x_461_);
v___x_463_ = lean_array_push(v___x_462_, v_a_453_);
v___x_464_ = lean_array_push(v___x_463_, v_a_456_);
v___x_465_ = 0;
v___x_466_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_466_, 0, v___x_447_);
lean_ctor_set_uint8(v___x_466_, 1, v___x_465_);
lean_ctor_set_uint8(v___x_466_, 2, v___x_465_);
lean_ctor_set_uint8(v___x_466_, 3, v___x_465_);
v___x_467_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_464_, v___x_466_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 0, v___x_467_);
v___x_469_ = v___x_459_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_a_457_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
else
{
lean_dec(v_a_453_);
return v___x_455_;
}
}
else
{
lean_dec(v___x_445_);
return v___x_452_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvArgTactic___boxed(lean_object* v_x_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_Lean_Fmt_fmtConvArgTactic(v_x_472_, v_a_473_, v_a_474_);
lean_dec_ref(v_a_473_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1(){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_482_ = l_Lean_Fmt_fmtAttribute;
v___x_483_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgTactic___closed__1));
v___x_484_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___closed__1));
v___x_485_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvArgTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_482_, v___x_483_, v___x_484_, v___x_485_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___boxed(lean_object* v_a_488_){
_start:
{
lean_object* v_res_489_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1();
v_res_489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_489_, 0, _res.v0);
}
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExt(lean_object* v_x_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = ((lean_object*)(l_Lean_Fmt_fmtConvExt___closed__1));
lean_inc(v_x_497_);
v___x_501_ = l_Lean_Syntax_isOfKind(v_x_497_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; 
lean_dec(v_x_497_);
v___x_502_ = l_Lean_Fmt_Error_partialFormatter;
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
lean_ctor_set(v___x_503_, 1, v_a_499_);
return v___x_503_;
}
else
{
lean_object* v___x_504_; lean_object* v_extTk_505_; lean_object* v___x_506_; 
v___x_504_ = lean_unsigned_to_nat(0u);
v_extTk_505_ = l_Lean_Syntax_getArg(v_x_497_, v___x_504_);
v___x_506_ = l_Lean_Fmt_fmt(v_extTk_505_, v_a_498_, v_a_499_);
if (lean_ptr_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v_a_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v_args_511_; lean_object* v___x_512_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_a_507_);
v_a_508_ = lean_ctor_get(v___x_506_, 1);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_506_, 2);
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = l_Lean_Syntax_getArg(v_x_497_, v___x_509_);
lean_dec(v_x_497_);
v_args_511_ = l_Lean_Syntax_getArgs(v___x_510_);
lean_dec(v___x_510_);
v___x_512_ = l_Lean_Fmt_fmtArray___redArg(v_args_511_, v_a_498_, v_a_508_);
if (lean_ptr_tag(v___x_512_) == 0)
{
lean_object* v_a_513_; lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_527_; 
v_a_513_ = lean_ctor_get(v___x_512_, 0);
v_a_514_ = lean_ctor_get(v___x_512_, 1);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_527_ == 0)
{
v___x_516_ = v___x_512_;
v_isShared_517_ = v_isSharedCheck_527_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_inc(v_a_513_);
lean_dec(v___x_512_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_527_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_525_; 
v___x_518_ = lean_mk_empty_array_with_capacity(v___x_509_);
v___x_519_ = lean_array_push(v___x_518_, v_a_507_);
v___x_520_ = l_Array_append___redArg(v___x_519_, v_a_513_);
lean_dec(v_a_513_);
v___x_521_ = 0;
v___x_522_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_522_, 0, v___x_501_);
lean_ctor_set_uint8(v___x_522_, 1, v___x_521_);
lean_ctor_set_uint8(v___x_522_, 2, v___x_521_);
lean_ctor_set_uint8(v___x_522_, 3, v___x_521_);
v___x_523_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_520_, v___x_522_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v___x_523_);
v___x_525_ = v___x_516_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_523_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_a_514_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
}
else
{
lean_object* v_a_528_; lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
lean_dec(v_a_507_);
v_a_528_ = lean_ctor_get(v___x_512_, 0);
v_a_529_ = lean_ctor_get(v___x_512_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_512_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_inc(v_a_528_);
lean_dec(v___x_512_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_528_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
else
{
lean_dec(v_x_497_);
return v___x_506_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExt___boxed(lean_object* v_x_537_, lean_object* v_a_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Lean_Fmt_fmtConvExt(v_x_537_, v_a_538_, v_a_539_);
lean_dec_ref(v_a_538_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1(){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_547_ = l_Lean_Fmt_fmtAttribute;
v___x_548_ = ((lean_object*)(l_Lean_Fmt_fmtConvExt___closed__1));
v___x_549_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___closed__1));
v___x_550_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvExt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_547_, v___x_548_, v___x_549_, v___x_550_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___boxed(lean_object* v_a_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1();
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvChange(lean_object* v_x_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_565_ = ((lean_object*)(l_Lean_Fmt_fmtConvChange___closed__1));
lean_inc(v_x_562_);
v___x_566_ = l_Lean_Syntax_isOfKind(v_x_562_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_dec(v_x_562_);
v___x_567_ = l_Lean_Fmt_Error_partialFormatter;
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v_a_564_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; lean_object* v_changeTk_570_; lean_object* v___x_571_; 
v___x_569_ = lean_unsigned_to_nat(0u);
v_changeTk_570_ = l_Lean_Syntax_getArg(v_x_562_, v___x_569_);
v___x_571_ = l_Lean_Fmt_fmt(v_changeTk_570_, v_a_563_, v_a_564_);
if (lean_ptr_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; lean_object* v_a_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_a_572_);
v_a_573_ = lean_ctor_get(v___x_571_, 1);
lean_inc(v_a_573_);
lean_dec_ref_known(v___x_571_, 2);
v___x_574_ = lean_unsigned_to_nat(1u);
v___x_575_ = l_Lean_Syntax_getArg(v_x_562_, v___x_574_);
lean_dec(v_x_562_);
v___x_576_ = l_Lean_Fmt_fmt(v___x_575_, v_a_563_, v_a_573_);
if (lean_ptr_tag(v___x_576_) == 0)
{
lean_object* v_a_577_; lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_592_; 
v_a_577_ = lean_ctor_get(v___x_576_, 0);
v_a_578_ = lean_ctor_get(v___x_576_, 1);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_576_);
if (v_isSharedCheck_592_ == 0)
{
v___x_580_ = v___x_576_;
v_isShared_581_ = v_isSharedCheck_592_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_inc(v_a_577_);
lean_dec(v___x_576_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_592_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_582_ = lean_unsigned_to_nat(2u);
v___x_583_ = lean_mk_empty_array_with_capacity(v___x_582_);
v___x_584_ = lean_array_push(v___x_583_, v_a_572_);
v___x_585_ = lean_array_push(v___x_584_, v_a_577_);
v___x_586_ = 0;
v___x_587_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_587_, 0, v___x_566_);
lean_ctor_set_uint8(v___x_587_, 1, v___x_586_);
lean_ctor_set_uint8(v___x_587_, 2, v___x_586_);
lean_ctor_set_uint8(v___x_587_, 3, v___x_586_);
v___x_588_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_585_, v___x_587_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_588_);
v___x_590_ = v___x_580_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_a_578_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
else
{
lean_dec(v_a_572_);
return v___x_576_;
}
}
else
{
lean_dec(v_x_562_);
return v___x_571_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvChange___boxed(lean_object* v_x_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_Fmt_fmtConvChange(v_x_593_, v_a_594_, v_a_595_);
lean_dec_ref(v_a_594_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1(){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_603_ = l_Lean_Fmt_fmtAttribute;
v___x_604_ = ((lean_object*)(l_Lean_Fmt_fmtConvChange___closed__1));
v___x_605_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___closed__1));
v___x_606_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvChange___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_603_, v___x_604_, v___x_605_, v___x_606_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___boxed(lean_object* v_a_609_){
_start:
{
lean_object* v_res_610_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1();
v_res_610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_610_, 0, _res.v0);
}
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDelta(lean_object* v_x_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_621_ = ((lean_object*)(l_Lean_Fmt_fmtConvDelta___closed__1));
lean_inc(v_x_618_);
v___x_622_ = l_Lean_Syntax_isOfKind(v_x_618_, v___x_621_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; 
lean_dec(v_x_618_);
v___x_623_ = l_Lean_Fmt_Error_partialFormatter;
v___x_624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set(v___x_624_, 1, v_a_620_);
return v___x_624_;
}
else
{
lean_object* v___x_625_; lean_object* v_deltaTk_626_; lean_object* v___x_627_; 
v___x_625_ = lean_unsigned_to_nat(0u);
v_deltaTk_626_ = l_Lean_Syntax_getArg(v_x_618_, v___x_625_);
v___x_627_ = l_Lean_Fmt_fmt(v_deltaTk_626_, v_a_619_, v_a_620_);
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v_a_628_; lean_object* v_a_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v_ids_632_; lean_object* v___x_633_; 
v_a_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_628_);
v_a_629_ = lean_ctor_get(v___x_627_, 1);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_627_, 2);
v___x_630_ = lean_unsigned_to_nat(1u);
v___x_631_ = l_Lean_Syntax_getArg(v_x_618_, v___x_630_);
lean_dec(v_x_618_);
v_ids_632_ = l_Lean_Syntax_getArgs(v___x_631_);
lean_dec(v___x_631_);
v___x_633_ = l_Lean_Fmt_fmtArray___redArg(v_ids_632_, v_a_619_, v_a_629_);
if (lean_ptr_tag(v___x_633_) == 0)
{
lean_object* v_a_634_; lean_object* v_a_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_648_; 
v_a_634_ = lean_ctor_get(v___x_633_, 0);
v_a_635_ = lean_ctor_get(v___x_633_, 1);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_633_);
if (v_isSharedCheck_648_ == 0)
{
v___x_637_ = v___x_633_;
v_isShared_638_ = v_isSharedCheck_648_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_a_635_);
lean_inc(v_a_634_);
lean_dec(v___x_633_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_648_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; uint8_t v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_639_ = lean_mk_empty_array_with_capacity(v___x_630_);
v___x_640_ = lean_array_push(v___x_639_, v_a_628_);
v___x_641_ = l_Array_append___redArg(v___x_640_, v_a_634_);
lean_dec(v_a_634_);
v___x_642_ = 0;
v___x_643_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_643_, 0, v___x_622_);
lean_ctor_set_uint8(v___x_643_, 1, v___x_642_);
lean_ctor_set_uint8(v___x_643_, 2, v___x_642_);
lean_ctor_set_uint8(v___x_643_, 3, v___x_642_);
v___x_644_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_641_, v___x_643_);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 0, v___x_644_);
v___x_646_ = v___x_637_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_a_635_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
else
{
lean_object* v_a_649_; lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_657_; 
lean_dec(v_a_628_);
v_a_649_ = lean_ctor_get(v___x_633_, 0);
v_a_650_ = lean_ctor_get(v___x_633_, 1);
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_633_);
if (v_isSharedCheck_657_ == 0)
{
v___x_652_ = v___x_633_;
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_inc(v_a_649_);
lean_dec(v___x_633_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_a_649_);
lean_ctor_set(v_reuseFailAlloc_656_, 1, v_a_650_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
}
else
{
lean_dec(v_x_618_);
return v___x_627_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDelta___boxed(lean_object* v_x_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
v_res_661_ = l_Lean_Fmt_fmtConvDelta(v_x_658_, v_a_659_, v_a_660_);
lean_dec_ref(v_a_659_);
return v_res_661_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1(){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_668_ = l_Lean_Fmt_fmtAttribute;
v___x_669_ = ((lean_object*)(l_Lean_Fmt_fmtConvDelta___closed__1));
v___x_670_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___closed__1));
v___x_671_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvDelta___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_668_, v___x_669_, v___x_670_, v___x_671_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___boxed(lean_object* v_a_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1();
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvUnfold(lean_object* v_x_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_686_ = ((lean_object*)(l_Lean_Fmt_fmtConvUnfold___closed__1));
lean_inc(v_x_683_);
v___x_687_ = l_Lean_Syntax_isOfKind(v_x_683_, v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; 
lean_dec(v_x_683_);
v___x_688_ = l_Lean_Fmt_Error_partialFormatter;
v___x_689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_689_, 0, v___x_688_);
lean_ctor_set(v___x_689_, 1, v_a_685_);
return v___x_689_;
}
else
{
lean_object* v___x_690_; lean_object* v_unfoldTk_691_; lean_object* v___x_692_; 
v___x_690_ = lean_unsigned_to_nat(0u);
v_unfoldTk_691_ = l_Lean_Syntax_getArg(v_x_683_, v___x_690_);
v___x_692_ = l_Lean_Fmt_fmt(v_unfoldTk_691_, v_a_684_, v_a_685_);
if (lean_ptr_tag(v___x_692_) == 0)
{
lean_object* v_a_693_; lean_object* v_a_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v_ids_697_; lean_object* v___x_698_; 
v_a_693_ = lean_ctor_get(v___x_692_, 0);
lean_inc(v_a_693_);
v_a_694_ = lean_ctor_get(v___x_692_, 1);
lean_inc(v_a_694_);
lean_dec_ref_known(v___x_692_, 2);
v___x_695_ = lean_unsigned_to_nat(1u);
v___x_696_ = l_Lean_Syntax_getArg(v_x_683_, v___x_695_);
lean_dec(v_x_683_);
v_ids_697_ = l_Lean_Syntax_getArgs(v___x_696_);
lean_dec(v___x_696_);
v___x_698_ = l_Lean_Fmt_fmtArray___redArg(v_ids_697_, v_a_684_, v_a_694_);
if (lean_ptr_tag(v___x_698_) == 0)
{
lean_object* v_a_699_; lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_713_; 
v_a_699_ = lean_ctor_get(v___x_698_, 0);
v_a_700_ = lean_ctor_get(v___x_698_, 1);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_713_ == 0)
{
v___x_702_ = v___x_698_;
v_isShared_703_ = v_isSharedCheck_713_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_inc(v_a_699_);
lean_dec(v___x_698_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_713_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_704_ = lean_mk_empty_array_with_capacity(v___x_695_);
v___x_705_ = lean_array_push(v___x_704_, v_a_693_);
v___x_706_ = l_Array_append___redArg(v___x_705_, v_a_699_);
lean_dec(v_a_699_);
v___x_707_ = 0;
v___x_708_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_708_, 0, v___x_687_);
lean_ctor_set_uint8(v___x_708_, 1, v___x_707_);
lean_ctor_set_uint8(v___x_708_, 2, v___x_707_);
lean_ctor_set_uint8(v___x_708_, 3, v___x_707_);
v___x_709_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_706_, v___x_708_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 0, v___x_709_);
v___x_711_ = v___x_702_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_a_700_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
else
{
lean_object* v_a_714_; lean_object* v_a_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_722_; 
lean_dec(v_a_693_);
v_a_714_ = lean_ctor_get(v___x_698_, 0);
v_a_715_ = lean_ctor_get(v___x_698_, 1);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_722_ == 0)
{
v___x_717_ = v___x_698_;
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_a_715_);
lean_inc(v_a_714_);
lean_dec(v___x_698_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_720_; 
if (v_isShared_718_ == 0)
{
v___x_720_ = v___x_717_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_a_714_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_a_715_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
else
{
lean_dec(v_x_683_);
return v___x_692_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvUnfold___boxed(lean_object* v_x_723_, lean_object* v_a_724_, lean_object* v_a_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lean_Fmt_fmtConvUnfold(v_x_723_, v_a_724_, v_a_725_);
lean_dec_ref(v_a_724_);
return v_res_726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1(){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_733_ = l_Lean_Fmt_fmtAttribute;
v___x_734_ = ((lean_object*)(l_Lean_Fmt_fmtConvUnfold___closed__1));
v___x_735_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___closed__1));
v___x_736_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvUnfold___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_733_, v___x_734_, v___x_735_, v___x_736_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___boxed(lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1();
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvClear(lean_object* v_stx_748_, lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
lean_object* v___x_751_; uint8_t v___x_752_; 
v___x_751_ = ((lean_object*)(l_Lean_Fmt_fmtConvClear___closed__1));
lean_inc(v_stx_748_);
v___x_752_ = l_Lean_Syntax_isOfKind(v_stx_748_, v___x_751_);
if (v___x_752_ == 0)
{
lean_object* v___x_753_; lean_object* v___x_754_; 
lean_dec(v_stx_748_);
v___x_753_ = l_Lean_Fmt_Error_partialFormatter;
v___x_754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
lean_ctor_set(v___x_754_, 1, v_a_750_);
return v___x_754_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = lean_unsigned_to_nat(0u);
v___x_756_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_748_, v___x_755_, v_a_750_);
if (lean_ptr_tag(v___x_756_) == 0)
{
lean_object* v_a_757_; lean_object* v_a_758_; lean_object* v___x_759_; 
v_a_757_ = lean_ctor_get(v___x_756_, 0);
lean_inc(v_a_757_);
v_a_758_ = lean_ctor_get(v___x_756_, 1);
lean_inc(v_a_758_);
lean_dec_ref_known(v___x_756_, 2);
v___x_759_ = l_Lean_Fmt_fmt(v_a_757_, v_a_749_, v_a_758_);
if (lean_ptr_tag(v___x_759_) == 0)
{
lean_object* v_a_760_; lean_object* v_a_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v_args_764_; lean_object* v___x_765_; 
v_a_760_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_760_);
v_a_761_ = lean_ctor_get(v___x_759_, 1);
lean_inc(v_a_761_);
lean_dec_ref_known(v___x_759_, 2);
v___x_762_ = lean_unsigned_to_nat(1u);
v___x_763_ = l_Lean_Syntax_getArg(v_stx_748_, v___x_762_);
lean_dec(v_stx_748_);
v_args_764_ = l_Lean_Syntax_getArgs(v___x_763_);
lean_dec(v___x_763_);
v___x_765_ = l_Lean_Fmt_fmtArray___redArg(v_args_764_, v_a_749_, v_a_761_);
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_object* v_a_766_; lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_780_; 
v_a_766_ = lean_ctor_get(v___x_765_, 0);
v_a_767_ = lean_ctor_get(v___x_765_, 1);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_780_ == 0)
{
v___x_769_ = v___x_765_;
v_isShared_770_ = v_isSharedCheck_780_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_inc(v_a_766_);
lean_dec(v___x_765_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_780_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_771_ = lean_mk_empty_array_with_capacity(v___x_762_);
v___x_772_ = lean_array_push(v___x_771_, v_a_760_);
v___x_773_ = l_Array_append___redArg(v___x_772_, v_a_766_);
lean_dec(v_a_766_);
v___x_774_ = 0;
v___x_775_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_775_, 0, v___x_752_);
lean_ctor_set_uint8(v___x_775_, 1, v___x_774_);
lean_ctor_set_uint8(v___x_775_, 2, v___x_752_);
lean_ctor_set_uint8(v___x_775_, 3, v___x_774_);
v___x_776_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_773_, v___x_775_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 0, v___x_776_);
v___x_778_ = v___x_769_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_a_767_);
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
lean_object* v_a_781_; lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
lean_dec(v_a_760_);
v_a_781_ = lean_ctor_get(v___x_765_, 0);
v_a_782_ = lean_ctor_get(v___x_765_, 1);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_765_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_inc(v_a_781_);
lean_dec(v___x_765_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_781_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_a_782_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
}
else
{
lean_dec(v_stx_748_);
return v___x_759_;
}
}
else
{
lean_object* v_a_790_; lean_object* v_a_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_798_; 
lean_dec(v_stx_748_);
v_a_790_ = lean_ctor_get(v___x_756_, 0);
v_a_791_ = lean_ctor_get(v___x_756_, 1);
v_isSharedCheck_798_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_798_ == 0)
{
v___x_793_ = v___x_756_;
v_isShared_794_ = v_isSharedCheck_798_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_a_791_);
lean_inc(v_a_790_);
lean_dec(v___x_756_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_798_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_796_; 
if (v_isShared_794_ == 0)
{
v___x_796_ = v___x_793_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v_a_790_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_a_791_);
v___x_796_ = v_reuseFailAlloc_797_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
return v___x_796_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvClear___boxed(lean_object* v_stx_799_, lean_object* v_a_800_, lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l_Lean_Fmt_fmtConvClear(v_stx_799_, v_a_800_, v_a_801_);
lean_dec_ref(v_a_800_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1(){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_809_ = l_Lean_Fmt_fmtAttribute;
v___x_810_ = ((lean_object*)(l_Lean_Fmt_fmtConvClear___closed__1));
v___x_811_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___closed__1));
v___x_812_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvClear___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_809_, v___x_810_, v___x_811_, v___x_812_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___boxed(lean_object* v_a_815_){
_start:
{
lean_object* v_res_816_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1();
v_res_816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_816_, 0, _res.v0);
}
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvIntro(lean_object* v_x_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_Fmt_fmtConvIntro___closed__1));
lean_inc(v_x_824_);
v___x_828_ = l_Lean_Syntax_isOfKind(v_x_824_, v___x_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; 
lean_dec(v_x_824_);
v___x_829_ = l_Lean_Fmt_Error_partialFormatter;
v___x_830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v_a_826_);
return v___x_830_;
}
else
{
lean_object* v___x_831_; lean_object* v_introTk_832_; lean_object* v___x_833_; 
v___x_831_ = lean_unsigned_to_nat(0u);
v_introTk_832_ = l_Lean_Syntax_getArg(v_x_824_, v___x_831_);
v___x_833_ = l_Lean_Fmt_fmt(v_introTk_832_, v_a_825_, v_a_826_);
if (lean_ptr_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v_a_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v_args_838_; lean_object* v___x_839_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_834_);
v_a_835_ = lean_ctor_get(v___x_833_, 1);
lean_inc(v_a_835_);
lean_dec_ref_known(v___x_833_, 2);
v___x_836_ = lean_unsigned_to_nat(1u);
v___x_837_ = l_Lean_Syntax_getArg(v_x_824_, v___x_836_);
lean_dec(v_x_824_);
v_args_838_ = l_Lean_Syntax_getArgs(v___x_837_);
lean_dec(v___x_837_);
v___x_839_ = l_Lean_Fmt_fmtArray___redArg(v_args_838_, v_a_825_, v_a_835_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_object* v_a_840_; lean_object* v_a_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_854_; 
v_a_840_ = lean_ctor_get(v___x_839_, 0);
v_a_841_ = lean_ctor_get(v___x_839_, 1);
v_isSharedCheck_854_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_854_ == 0)
{
v___x_843_ = v___x_839_;
v_isShared_844_ = v_isSharedCheck_854_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_a_841_);
lean_inc(v_a_840_);
lean_dec(v___x_839_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_854_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_852_; 
v___x_845_ = lean_mk_empty_array_with_capacity(v___x_836_);
v___x_846_ = lean_array_push(v___x_845_, v_a_834_);
v___x_847_ = l_Array_append___redArg(v___x_846_, v_a_840_);
lean_dec(v_a_840_);
v___x_848_ = 0;
v___x_849_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_849_, 0, v___x_828_);
lean_ctor_set_uint8(v___x_849_, 1, v___x_848_);
lean_ctor_set_uint8(v___x_849_, 2, v___x_848_);
lean_ctor_set_uint8(v___x_849_, 3, v___x_848_);
v___x_850_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_847_, v___x_849_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 0, v___x_850_);
v___x_852_ = v___x_843_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_850_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_a_841_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
else
{
lean_object* v_a_855_; lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_863_; 
lean_dec(v_a_834_);
v_a_855_ = lean_ctor_get(v___x_839_, 0);
v_a_856_ = lean_ctor_get(v___x_839_, 1);
v_isSharedCheck_863_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_863_ == 0)
{
v___x_858_ = v___x_839_;
v_isShared_859_ = v_isSharedCheck_863_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_inc(v_a_855_);
lean_dec(v___x_839_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_863_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v___x_861_; 
if (v_isShared_859_ == 0)
{
v___x_861_ = v___x_858_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_a_855_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_a_856_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
else
{
lean_dec(v_x_824_);
return v___x_833_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvIntro___boxed(lean_object* v_x_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Lean_Fmt_fmtConvIntro(v_x_864_, v_a_865_, v_a_866_);
lean_dec_ref(v_a_865_);
return v_res_867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1(){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_874_ = l_Lean_Fmt_fmtAttribute;
v___x_875_ = ((lean_object*)(l_Lean_Fmt_fmtConvIntro___closed__1));
v___x_876_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___closed__1));
v___x_877_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvIntro___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_874_, v___x_875_, v___x_876_, v___x_877_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___boxed(lean_object* v_a_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1();
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvApply(lean_object* v_x_889_, lean_object* v_a_890_, lean_object* v_a_891_){
_start:
{
lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_892_ = ((lean_object*)(l_Lean_Fmt_fmtConvApply___closed__1));
lean_inc(v_x_889_);
v___x_893_ = l_Lean_Syntax_isOfKind(v_x_889_, v___x_892_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; lean_object* v___x_895_; 
lean_dec(v_x_889_);
v___x_894_ = l_Lean_Fmt_Error_partialFormatter;
v___x_895_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
lean_ctor_set(v___x_895_, 1, v_a_891_);
return v___x_895_;
}
else
{
lean_object* v___x_896_; lean_object* v_applyTk_897_; lean_object* v___x_898_; 
v___x_896_ = lean_unsigned_to_nat(0u);
v_applyTk_897_ = l_Lean_Syntax_getArg(v_x_889_, v___x_896_);
v___x_898_ = l_Lean_Fmt_fmt(v_applyTk_897_, v_a_890_, v_a_891_);
if (lean_ptr_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v_a_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_899_);
v_a_900_ = lean_ctor_get(v___x_898_, 1);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_898_, 2);
v___x_901_ = lean_unsigned_to_nat(1u);
v___x_902_ = l_Lean_Syntax_getArg(v_x_889_, v___x_901_);
lean_dec(v_x_889_);
v___x_903_ = l_Lean_Fmt_fmt(v___x_902_, v_a_890_, v_a_900_);
if (lean_ptr_tag(v___x_903_) == 0)
{
lean_object* v_a_904_; lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_919_; 
v_a_904_ = lean_ctor_get(v___x_903_, 0);
v_a_905_ = lean_ctor_get(v___x_903_, 1);
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_903_);
if (v_isSharedCheck_919_ == 0)
{
v___x_907_ = v___x_903_;
v_isShared_908_ = v_isSharedCheck_919_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_inc(v_a_904_);
lean_dec(v___x_903_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_919_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_909_ = lean_unsigned_to_nat(2u);
v___x_910_ = lean_mk_empty_array_with_capacity(v___x_909_);
v___x_911_ = lean_array_push(v___x_910_, v_a_899_);
v___x_912_ = lean_array_push(v___x_911_, v_a_904_);
v___x_913_ = 0;
v___x_914_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_914_, 0, v___x_893_);
lean_ctor_set_uint8(v___x_914_, 1, v___x_913_);
lean_ctor_set_uint8(v___x_914_, 2, v___x_913_);
lean_ctor_set_uint8(v___x_914_, 3, v___x_913_);
v___x_915_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_912_, v___x_914_);
if (v_isShared_908_ == 0)
{
lean_ctor_set(v___x_907_, 0, v___x_915_);
v___x_917_ = v___x_907_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_a_905_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
else
{
lean_dec(v_a_899_);
return v___x_903_;
}
}
else
{
lean_dec(v_x_889_);
return v___x_898_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvApply___boxed(lean_object* v_x_920_, lean_object* v_a_921_, lean_object* v_a_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_Lean_Fmt_fmtConvApply(v_x_920_, v_a_921_, v_a_922_);
lean_dec_ref(v_a_921_);
return v_res_923_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1(){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_930_ = l_Lean_Fmt_fmtAttribute;
v___x_931_ = ((lean_object*)(l_Lean_Fmt_fmtConvApply___closed__1));
v___x_932_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___closed__1));
v___x_933_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvApply___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_930_, v___x_931_, v___x_932_, v___x_933_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___boxed(lean_object* v_a_936_){
_start:
{
lean_object* v_res_937_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1();
v_res_937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_937_, 0, _res.v0);
}
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTacticCore(lean_object* v_x_951_, lean_object* v_a_952_, lean_object* v_a_953_){
_start:
{
lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTacticCore___closed__1));
lean_inc(v_x_951_);
v___x_955_ = l_Lean_Syntax_isOfKind(v_x_951_, v___x_954_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; 
lean_dec(v_x_951_);
v___x_956_ = l_Lean_Fmt_Error_partialFormatter;
v___x_957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
lean_ctor_set(v___x_957_, 1, v_a_953_);
return v___x_957_;
}
else
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_958_ = lean_unsigned_to_nat(2u);
v___x_959_ = l_Lean_Syntax_getArg(v_x_951_, v___x_958_);
v___x_960_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTacticCore___closed__3));
lean_inc(v___x_959_);
v___x_961_ = l_Lean_Syntax_isOfKind(v___x_959_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; 
lean_dec(v___x_959_);
lean_dec(v_x_951_);
v___x_962_ = l_Lean_Fmt_Error_partialFormatter;
v___x_963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
lean_ctor_set(v___x_963_, 1, v_a_953_);
return v___x_963_;
}
else
{
lean_object* v___x_964_; lean_object* v_tk_965_; lean_object* v___x_966_; 
v___x_964_ = lean_unsigned_to_nat(0u);
v_tk_965_ = l_Lean_Syntax_getArg(v_x_951_, v___x_964_);
v___x_966_ = l_Lean_Fmt_fmt(v_tk_965_, v_a_952_, v_a_953_);
if (lean_ptr_tag(v___x_966_) == 0)
{
lean_object* v_a_967_; lean_object* v_a_968_; lean_object* v___x_969_; lean_object* v_arrowTk_970_; lean_object* v___x_971_; 
v_a_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc(v_a_967_);
v_a_968_ = lean_ctor_get(v___x_966_, 1);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_966_, 2);
v___x_969_ = lean_unsigned_to_nat(1u);
v_arrowTk_970_ = l_Lean_Syntax_getArg(v_x_951_, v___x_969_);
lean_dec(v_x_951_);
v___x_971_ = l_Lean_Fmt_fmt(v_arrowTk_970_, v_a_952_, v_a_968_);
if (lean_ptr_tag(v___x_971_) == 0)
{
lean_object* v_a_972_; lean_object* v_a_973_; lean_object* v___x_974_; 
v_a_972_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_972_);
v_a_973_ = lean_ctor_get(v___x_971_, 1);
lean_inc(v_a_973_);
lean_dec_ref_known(v___x_971_, 2);
v___x_974_ = l_Lean_Fmt_fmt(v___x_959_, v_a_952_, v_a_973_);
if (lean_ptr_tag(v___x_974_) == 0)
{
lean_object* v_a_975_; lean_object* v_a_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_985_; 
v_a_975_ = lean_ctor_get(v___x_974_, 0);
v_a_976_ = lean_ctor_get(v___x_974_, 1);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_974_);
if (v_isSharedCheck_985_ == 0)
{
v___x_978_ = v___x_974_;
v_isShared_979_ = v_isSharedCheck_985_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_a_976_);
lean_inc(v_a_975_);
lean_dec(v___x_974_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_985_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
uint8_t v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_980_ = 0;
v___x_981_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_967_, v_a_972_, v_a_975_, v___x_980_);
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 0, v___x_981_);
v___x_983_ = v___x_978_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_a_976_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
else
{
lean_dec(v_a_972_);
lean_dec(v_a_967_);
return v___x_974_;
}
}
else
{
lean_dec(v_a_967_);
lean_dec(v___x_959_);
return v___x_971_;
}
}
else
{
lean_dec(v___x_959_);
lean_dec(v_x_951_);
return v___x_966_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTacticCore___boxed(lean_object* v_x_986_, lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Lean_Fmt_fmtConvNestedTacticCore(v_x_986_, v_a_987_, v_a_988_);
lean_dec_ref(v_a_987_);
return v_res_989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1(){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_996_ = l_Lean_Fmt_fmtAttribute;
v___x_997_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTacticCore___closed__1));
v___x_998_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___closed__1));
v___x_999_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvNestedTacticCore___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_996_, v___x_997_, v___x_998_, v___x_999_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___boxed(lean_object* v_a_1002_){
_start:
{
lean_object* v_res_1003_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1();
v_res_1003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1003_, 0, _res.v0);
}
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTactic(lean_object* v_x_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_){
_start:
{
lean_object* v___x_1014_; uint8_t v___x_1015_; 
v___x_1014_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTactic___closed__1));
lean_inc(v_x_1011_);
v___x_1015_ = l_Lean_Syntax_isOfKind(v_x_1011_, v___x_1014_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_dec(v_x_1011_);
v___x_1016_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v_a_1013_);
return v___x_1017_;
}
else
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1018_ = lean_unsigned_to_nat(2u);
v___x_1019_ = l_Lean_Syntax_getArg(v_x_1011_, v___x_1018_);
v___x_1020_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTacticCore___closed__3));
lean_inc(v___x_1019_);
v___x_1021_ = l_Lean_Syntax_isOfKind(v___x_1019_, v___x_1020_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
lean_dec(v___x_1019_);
lean_dec(v_x_1011_);
v___x_1022_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v_a_1013_);
return v___x_1023_;
}
else
{
lean_object* v___x_1024_; lean_object* v_tk_1025_; lean_object* v___x_1026_; 
v___x_1024_ = lean_unsigned_to_nat(0u);
v_tk_1025_ = l_Lean_Syntax_getArg(v_x_1011_, v___x_1024_);
v___x_1026_ = l_Lean_Fmt_fmt(v_tk_1025_, v_a_1012_, v_a_1013_);
if (lean_ptr_tag(v___x_1026_) == 0)
{
lean_object* v_a_1027_; lean_object* v_a_1028_; lean_object* v___x_1029_; lean_object* v_arrowTk_1030_; lean_object* v___x_1031_; 
v_a_1027_ = lean_ctor_get(v___x_1026_, 0);
lean_inc(v_a_1027_);
v_a_1028_ = lean_ctor_get(v___x_1026_, 1);
lean_inc(v_a_1028_);
lean_dec_ref_known(v___x_1026_, 2);
v___x_1029_ = lean_unsigned_to_nat(1u);
v_arrowTk_1030_ = l_Lean_Syntax_getArg(v_x_1011_, v___x_1029_);
lean_dec(v_x_1011_);
v___x_1031_ = l_Lean_Fmt_fmt(v_arrowTk_1030_, v_a_1012_, v_a_1028_);
if (lean_ptr_tag(v___x_1031_) == 0)
{
lean_object* v_a_1032_; lean_object* v_a_1033_; lean_object* v___x_1034_; 
v_a_1032_ = lean_ctor_get(v___x_1031_, 0);
lean_inc(v_a_1032_);
v_a_1033_ = lean_ctor_get(v___x_1031_, 1);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1031_, 2);
v___x_1034_ = l_Lean_Fmt_fmt(v___x_1019_, v_a_1012_, v_a_1033_);
if (lean_ptr_tag(v___x_1034_) == 0)
{
lean_object* v_a_1035_; lean_object* v_a_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1045_; 
v_a_1035_ = lean_ctor_get(v___x_1034_, 0);
v_a_1036_ = lean_ctor_get(v___x_1034_, 1);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1034_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1038_ = v___x_1034_;
v_isShared_1039_ = v_isSharedCheck_1045_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_a_1036_);
lean_inc(v_a_1035_);
lean_dec(v___x_1034_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1045_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
uint8_t v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___x_1040_ = 0;
v___x_1041_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1027_, v_a_1032_, v_a_1035_, v___x_1040_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 0, v___x_1041_);
v___x_1043_ = v___x_1038_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_a_1036_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
else
{
lean_dec(v_a_1032_);
lean_dec(v_a_1027_);
return v___x_1034_;
}
}
else
{
lean_dec(v_a_1027_);
lean_dec(v___x_1019_);
return v___x_1031_;
}
}
else
{
lean_dec(v___x_1019_);
lean_dec(v_x_1011_);
return v___x_1026_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedTactic___boxed(lean_object* v_x_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_Lean_Fmt_fmtConvNestedTactic(v_x_1046_, v_a_1047_, v_a_1048_);
lean_dec_ref(v_a_1047_);
return v_res_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1(){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1056_ = l_Lean_Fmt_fmtAttribute;
v___x_1057_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedTactic___closed__1));
v___x_1058_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___closed__1));
v___x_1059_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvNestedTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1056_, v___x_1057_, v___x_1058_, v___x_1059_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___boxed(lean_object* v_a_1062_){
_start:
{
lean_object* v_res_1063_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1();
v_res_1063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1063_, 0, _res.v0);
}
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTacticInTactic(lean_object* v_x_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v___x_1074_; uint8_t v___x_1075_; 
v___x_1074_ = ((lean_object*)(l_Lean_Fmt_fmtConvTacticInTactic___closed__1));
lean_inc(v_x_1071_);
v___x_1075_ = l_Lean_Syntax_isOfKind(v_x_1071_, v___x_1074_);
if (v___x_1075_ == 0)
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_dec(v_x_1071_);
v___x_1076_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1077_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v_a_1073_);
return v___x_1077_;
}
else
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1078_ = lean_unsigned_to_nat(2u);
v___x_1079_ = l_Lean_Syntax_getArg(v_x_1071_, v___x_1078_);
v___x_1080_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1079_);
v___x_1081_ = l_Lean_Syntax_isOfKind(v___x_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
lean_dec(v___x_1079_);
lean_dec(v_x_1071_);
v___x_1082_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
lean_ctor_set(v___x_1083_, 1, v_a_1073_);
return v___x_1083_;
}
else
{
lean_object* v___x_1084_; lean_object* v_tk_1085_; lean_object* v___x_1086_; 
v___x_1084_ = lean_unsigned_to_nat(0u);
v_tk_1085_ = l_Lean_Syntax_getArg(v_x_1071_, v___x_1084_);
v___x_1086_ = l_Lean_Fmt_fmt(v_tk_1085_, v_a_1072_, v_a_1073_);
if (lean_ptr_tag(v___x_1086_) == 0)
{
lean_object* v_a_1087_; lean_object* v_a_1088_; lean_object* v___x_1089_; lean_object* v_arrowTk_1090_; lean_object* v___x_1091_; 
v_a_1087_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_a_1087_);
v_a_1088_ = lean_ctor_get(v___x_1086_, 1);
lean_inc(v_a_1088_);
lean_dec_ref_known(v___x_1086_, 2);
v___x_1089_ = lean_unsigned_to_nat(1u);
v_arrowTk_1090_ = l_Lean_Syntax_getArg(v_x_1071_, v___x_1089_);
lean_dec(v_x_1071_);
v___x_1091_ = l_Lean_Fmt_fmt(v_arrowTk_1090_, v_a_1072_, v_a_1088_);
if (lean_ptr_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v_a_1093_; lean_object* v___x_1094_; 
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1092_);
v_a_1093_ = lean_ctor_get(v___x_1091_, 1);
lean_inc(v_a_1093_);
lean_dec_ref_known(v___x_1091_, 2);
v___x_1094_ = l_Lean_Fmt_fmt(v___x_1079_, v_a_1072_, v_a_1093_);
if (lean_ptr_tag(v___x_1094_) == 0)
{
lean_object* v_a_1095_; lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1105_; 
v_a_1095_ = lean_ctor_get(v___x_1094_, 0);
v_a_1096_ = lean_ctor_get(v___x_1094_, 1);
v_isSharedCheck_1105_ = !lean_is_exclusive(v___x_1094_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1098_ = v___x_1094_;
v_isShared_1099_ = v_isSharedCheck_1105_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_inc(v_a_1095_);
lean_dec(v___x_1094_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1105_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
uint8_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1103_; 
v___x_1100_ = 0;
v___x_1101_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1087_, v_a_1092_, v_a_1095_, v___x_1100_);
if (v_isShared_1099_ == 0)
{
lean_ctor_set(v___x_1098_, 0, v___x_1101_);
v___x_1103_ = v___x_1098_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v___x_1101_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v_a_1096_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
else
{
lean_dec(v_a_1092_);
lean_dec(v_a_1087_);
return v___x_1094_;
}
}
else
{
lean_dec(v_a_1087_);
lean_dec(v___x_1079_);
return v___x_1091_;
}
}
else
{
lean_dec(v___x_1079_);
lean_dec(v_x_1071_);
return v___x_1086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTacticInTactic___boxed(lean_object* v_x_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_Fmt_fmtConvTacticInTactic(v_x_1106_, v_a_1107_, v_a_1108_);
lean_dec_ref(v_a_1107_);
return v_res_1109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1(){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1116_ = l_Lean_Fmt_fmtAttribute;
v___x_1117_ = ((lean_object*)(l_Lean_Fmt_fmtConvTacticInTactic___closed__1));
v___x_1118_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___closed__1));
v___x_1119_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvTacticInTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1116_, v___x_1117_, v___x_1118_, v___x_1119_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___boxed(lean_object* v_a_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1();
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvConvSeq(lean_object* v_x_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v___x_1134_; uint8_t v___x_1135_; 
v___x_1134_ = ((lean_object*)(l_Lean_Fmt_fmtConvConvSeq___closed__1));
lean_inc(v_x_1131_);
v___x_1135_ = l_Lean_Syntax_isOfKind(v_x_1131_, v___x_1134_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
lean_dec(v_x_1131_);
v___x_1136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___x_1136_);
lean_ctor_set(v___x_1137_, 1, v_a_1133_);
return v___x_1137_;
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1138_ = lean_unsigned_to_nat(2u);
v___x_1139_ = l_Lean_Syntax_getArg(v_x_1131_, v___x_1138_);
v___x_1140_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1139_);
v___x_1141_ = l_Lean_Syntax_isOfKind(v___x_1139_, v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
lean_dec(v___x_1139_);
lean_dec(v_x_1131_);
v___x_1142_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1142_);
lean_ctor_set(v___x_1143_, 1, v_a_1133_);
return v___x_1143_;
}
else
{
lean_object* v___x_1144_; lean_object* v_tk_1145_; lean_object* v___x_1146_; 
v___x_1144_ = lean_unsigned_to_nat(0u);
v_tk_1145_ = l_Lean_Syntax_getArg(v_x_1131_, v___x_1144_);
v___x_1146_ = l_Lean_Fmt_fmt(v_tk_1145_, v_a_1132_, v_a_1133_);
if (lean_ptr_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; lean_object* v_a_1148_; lean_object* v___x_1149_; lean_object* v_arrowTk_1150_; lean_object* v___x_1151_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_a_1147_);
v_a_1148_ = lean_ctor_get(v___x_1146_, 1);
lean_inc(v_a_1148_);
lean_dec_ref_known(v___x_1146_, 2);
v___x_1149_ = lean_unsigned_to_nat(1u);
v_arrowTk_1150_ = l_Lean_Syntax_getArg(v_x_1131_, v___x_1149_);
lean_dec(v_x_1131_);
v___x_1151_ = l_Lean_Fmt_fmt(v_arrowTk_1150_, v_a_1132_, v_a_1148_);
if (lean_ptr_tag(v___x_1151_) == 0)
{
lean_object* v_a_1152_; lean_object* v_a_1153_; lean_object* v___x_1154_; 
v_a_1152_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_a_1152_);
v_a_1153_ = lean_ctor_get(v___x_1151_, 1);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___x_1151_, 2);
v___x_1154_ = l_Lean_Fmt_fmt(v___x_1139_, v_a_1132_, v_a_1153_);
if (lean_ptr_tag(v___x_1154_) == 0)
{
lean_object* v_a_1155_; lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1165_; 
v_a_1155_ = lean_ctor_get(v___x_1154_, 0);
v_a_1156_ = lean_ctor_get(v___x_1154_, 1);
v_isSharedCheck_1165_ = !lean_is_exclusive(v___x_1154_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1158_ = v___x_1154_;
v_isShared_1159_ = v_isSharedCheck_1165_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_inc(v_a_1155_);
lean_dec(v___x_1154_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1165_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
uint8_t v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1160_ = 0;
v___x_1161_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1147_, v_a_1152_, v_a_1155_, v___x_1160_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 0, v___x_1161_);
v___x_1163_ = v___x_1158_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v_a_1156_);
v___x_1163_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
return v___x_1163_;
}
}
}
else
{
lean_dec(v_a_1152_);
lean_dec(v_a_1147_);
return v___x_1154_;
}
}
else
{
lean_dec(v_a_1147_);
lean_dec(v___x_1139_);
return v___x_1151_;
}
}
else
{
lean_dec(v___x_1139_);
lean_dec(v_x_1131_);
return v___x_1146_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvConvSeq___boxed(lean_object* v_x_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_Fmt_fmtConvConvSeq(v_x_1166_, v_a_1167_, v_a_1168_);
lean_dec_ref(v_a_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1(){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1176_ = l_Lean_Fmt_fmtAttribute;
v___x_1177_ = ((lean_object*)(l_Lean_Fmt_fmtConvConvSeq___closed__1));
v___x_1178_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___closed__1));
v___x_1179_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvConvSeq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1176_, v___x_1177_, v___x_1178_, v___x_1179_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___boxed(lean_object* v_a_1182_){
_start:
{
lean_object* v_res_1183_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1();
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedConv(lean_object* v_x_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1194_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedConv___closed__1));
lean_inc(v_x_1191_);
v___x_1195_ = l_Lean_Syntax_isOfKind(v_x_1191_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
lean_dec(v_x_1191_);
v___x_1196_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1196_);
lean_ctor_set(v___x_1197_, 1, v_a_1193_);
return v___x_1197_;
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; uint8_t v___x_1201_; 
v___x_1198_ = lean_unsigned_to_nat(0u);
v___x_1199_ = l_Lean_Syntax_getArg(v_x_1191_, v___x_1198_);
lean_dec(v_x_1191_);
v___x_1200_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeqBracketed___closed__1));
lean_inc(v___x_1199_);
v___x_1201_ = l_Lean_Syntax_isOfKind(v___x_1199_, v___x_1200_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_dec(v___x_1199_);
v___x_1202_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set(v___x_1203_, 1, v_a_1193_);
return v___x_1203_;
}
else
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_Fmt_fmt(v___x_1199_, v_a_1192_, v_a_1193_);
return v___x_1204_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNestedConv___boxed(lean_object* v_x_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_){
_start:
{
lean_object* v_res_1208_; 
v_res_1208_ = l_Lean_Fmt_fmtConvNestedConv(v_x_1205_, v_a_1206_, v_a_1207_);
lean_dec_ref(v_a_1206_);
return v_res_1208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1(){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1215_ = l_Lean_Fmt_fmtAttribute;
v___x_1216_ = ((lean_object*)(l_Lean_Fmt_fmtConvNestedConv___closed__1));
v___x_1217_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___closed__1));
v___x_1218_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvNestedConv___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1215_, v___x_1216_, v___x_1217_, v___x_1218_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___boxed(lean_object* v_a_1221_){
_start:
{
lean_object* v_res_1222_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1();
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvParen(lean_object* v_x_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_){
_start:
{
lean_object* v___x_1233_; uint8_t v___x_1234_; 
v___x_1233_ = ((lean_object*)(l_Lean_Fmt_fmtConvParen___closed__1));
lean_inc(v_x_1230_);
v___x_1234_ = l_Lean_Syntax_isOfKind(v_x_1230_, v___x_1233_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_dec(v_x_1230_);
v___x_1235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v_a_1232_);
return v___x_1236_;
}
else
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v___x_1240_; 
v___x_1237_ = lean_unsigned_to_nat(1u);
v___x_1238_ = l_Lean_Syntax_getArg(v_x_1230_, v___x_1237_);
v___x_1239_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1238_);
v___x_1240_ = l_Lean_Syntax_isOfKind(v___x_1238_, v___x_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
lean_dec(v___x_1238_);
lean_dec(v_x_1230_);
v___x_1241_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
lean_ctor_set(v___x_1242_, 1, v_a_1232_);
return v___x_1242_;
}
else
{
lean_object* v___x_1243_; lean_object* v_lbTk_1244_; lean_object* v___x_1245_; 
v___x_1243_ = lean_unsigned_to_nat(0u);
v_lbTk_1244_ = l_Lean_Syntax_getArg(v_x_1230_, v___x_1243_);
v___x_1245_ = l_Lean_Fmt_fmt(v_lbTk_1244_, v_a_1231_, v_a_1232_);
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v_a_1247_; lean_object* v___x_1248_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
v_a_1247_ = lean_ctor_get(v___x_1245_, 1);
lean_inc(v_a_1247_);
lean_dec_ref_known(v___x_1245_, 2);
v___x_1248_ = l_Lean_Fmt_fmt(v___x_1238_, v_a_1231_, v_a_1247_);
if (lean_ptr_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; lean_object* v_a_1250_; lean_object* v___x_1251_; lean_object* v_rbTk_1252_; lean_object* v___x_1253_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
lean_inc(v_a_1249_);
v_a_1250_ = lean_ctor_get(v___x_1248_, 1);
lean_inc(v_a_1250_);
lean_dec_ref_known(v___x_1248_, 2);
v___x_1251_ = lean_unsigned_to_nat(2u);
v_rbTk_1252_ = l_Lean_Syntax_getArg(v_x_1230_, v___x_1251_);
lean_dec(v_x_1230_);
v___x_1253_ = l_Lean_Fmt_fmt(v_rbTk_1252_, v_a_1231_, v_a_1250_);
if (lean_ptr_tag(v___x_1253_) == 0)
{
lean_object* v_a_1254_; lean_object* v_a_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1263_; 
v_a_1254_ = lean_ctor_get(v___x_1253_, 0);
v_a_1255_ = lean_ctor_get(v___x_1253_, 1);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1257_ = v___x_1253_;
v_isShared_1258_ = v_isSharedCheck_1263_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_a_1255_);
lean_inc(v_a_1254_);
lean_dec(v___x_1253_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1263_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1259_; lean_object* v___x_1261_; 
v___x_1259_ = l_Lean_Fmt_Layouts_parenthesizedSeq(v_a_1246_, v_a_1249_, v_a_1254_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 0, v___x_1259_);
v___x_1261_ = v___x_1257_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1262_, 1, v_a_1255_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
}
else
{
lean_dec(v_a_1249_);
lean_dec(v_a_1246_);
return v___x_1253_;
}
}
else
{
lean_dec(v_a_1246_);
lean_dec(v_x_1230_);
return v___x_1248_;
}
}
else
{
lean_dec(v___x_1238_);
lean_dec(v_x_1230_);
return v___x_1245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvParen___boxed(lean_object* v_x_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_Fmt_fmtConvParen(v_x_1264_, v_a_1265_, v_a_1266_);
lean_dec_ref(v_a_1265_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1(){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1274_ = l_Lean_Fmt_fmtAttribute;
v___x_1275_ = ((lean_object*)(l_Lean_Fmt_fmtConvParen___closed__1));
v___x_1276_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___closed__1));
v___x_1277_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1274_, v___x_1275_, v___x_1276_, v___x_1277_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___boxed(lean_object* v_a_1280_){
_start:
{
lean_object* v_res_1281_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1();
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAllGoals(lean_object* v_x_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1292_ = ((lean_object*)(l_Lean_Fmt_fmtConvAllGoals___closed__1));
lean_inc(v_x_1289_);
v___x_1293_ = l_Lean_Syntax_isOfKind(v_x_1289_, v___x_1292_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
lean_dec(v_x_1289_);
v___x_1294_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
lean_ctor_set(v___x_1295_, 1, v_a_1291_);
return v___x_1295_;
}
else
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; 
v___x_1296_ = lean_unsigned_to_nat(1u);
v___x_1297_ = l_Lean_Syntax_getArg(v_x_1289_, v___x_1296_);
v___x_1298_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1297_);
v___x_1299_ = l_Lean_Syntax_isOfKind(v___x_1297_, v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
lean_dec(v___x_1297_);
lean_dec(v_x_1289_);
v___x_1300_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v_a_1291_);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; lean_object* v_tk_1303_; lean_object* v___x_1304_; 
v___x_1302_ = lean_unsigned_to_nat(0u);
v_tk_1303_ = l_Lean_Syntax_getArg(v_x_1289_, v___x_1302_);
lean_dec(v_x_1289_);
v___x_1304_ = l_Lean_Fmt_fmt(v_tk_1303_, v_a_1290_, v_a_1291_);
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v_a_1306_; lean_object* v___x_1307_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc(v_a_1305_);
v_a_1306_ = lean_ctor_get(v___x_1304_, 1);
lean_inc(v_a_1306_);
lean_dec_ref_known(v___x_1304_, 2);
v___x_1307_ = l_Lean_Fmt_fmt(v___x_1297_, v_a_1290_, v_a_1306_);
if (lean_ptr_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v_a_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1318_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
v_a_1309_ = lean_ctor_get(v___x_1307_, 1);
v_isSharedCheck_1318_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1311_ = v___x_1307_;
v_isShared_1312_ = v_isSharedCheck_1318_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_a_1309_);
lean_inc(v_a_1308_);
lean_dec(v___x_1307_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1318_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
uint8_t v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1316_; 
v___x_1313_ = 1;
v___x_1314_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1305_, v_a_1308_, v___x_1313_);
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 0, v___x_1314_);
v___x_1316_ = v___x_1311_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_a_1309_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
}
else
{
lean_dec(v_a_1305_);
return v___x_1307_;
}
}
else
{
lean_dec(v___x_1297_);
return v___x_1304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAllGoals___boxed(lean_object* v_x_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Lean_Fmt_fmtConvAllGoals(v_x_1319_, v_a_1320_, v_a_1321_);
lean_dec_ref(v_a_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1(){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1329_ = l_Lean_Fmt_fmtAttribute;
v___x_1330_ = ((lean_object*)(l_Lean_Fmt_fmtConvAllGoals___closed__1));
v___x_1331_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___closed__1));
v___x_1332_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvAllGoals___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1329_, v___x_1330_, v___x_1331_, v___x_1332_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___boxed(lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1();
v_res_1336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1336_, 0, _res.v0);
}
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAnyGoals(lean_object* v_x_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_){
_start:
{
lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1347_ = ((lean_object*)(l_Lean_Fmt_fmtConvAnyGoals___closed__1));
lean_inc(v_x_1344_);
v___x_1348_ = l_Lean_Syntax_isOfKind(v_x_1344_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_dec(v_x_1344_);
v___x_1349_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
lean_ctor_set(v___x_1350_, 1, v_a_1346_);
return v___x_1350_;
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1351_ = lean_unsigned_to_nat(1u);
v___x_1352_ = l_Lean_Syntax_getArg(v_x_1344_, v___x_1351_);
v___x_1353_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1352_);
v___x_1354_ = l_Lean_Syntax_isOfKind(v___x_1352_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
lean_dec(v___x_1352_);
lean_dec(v_x_1344_);
v___x_1355_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1355_);
lean_ctor_set(v___x_1356_, 1, v_a_1346_);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; lean_object* v_tk_1358_; lean_object* v___x_1359_; 
v___x_1357_ = lean_unsigned_to_nat(0u);
v_tk_1358_ = l_Lean_Syntax_getArg(v_x_1344_, v___x_1357_);
lean_dec(v_x_1344_);
v___x_1359_ = l_Lean_Fmt_fmt(v_tk_1358_, v_a_1345_, v_a_1346_);
if (lean_ptr_tag(v___x_1359_) == 0)
{
lean_object* v_a_1360_; lean_object* v_a_1361_; lean_object* v___x_1362_; 
v_a_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_a_1360_);
v_a_1361_ = lean_ctor_get(v___x_1359_, 1);
lean_inc(v_a_1361_);
lean_dec_ref_known(v___x_1359_, 2);
v___x_1362_ = l_Lean_Fmt_fmt(v___x_1352_, v_a_1345_, v_a_1361_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v_a_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1373_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
v_a_1364_ = lean_ctor_get(v___x_1362_, 1);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1366_ = v___x_1362_;
v_isShared_1367_ = v_isSharedCheck_1373_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_a_1364_);
lean_inc(v_a_1363_);
lean_dec(v___x_1362_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1373_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
uint8_t v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1371_; 
v___x_1368_ = 1;
v___x_1369_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1360_, v_a_1363_, v___x_1368_);
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 0, v___x_1369_);
v___x_1371_ = v___x_1366_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1369_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_a_1364_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
else
{
lean_dec(v_a_1360_);
return v___x_1362_;
}
}
else
{
lean_dec(v___x_1352_);
return v___x_1359_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvAnyGoals___boxed(lean_object* v_x_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Fmt_fmtConvAnyGoals(v_x_1374_, v_a_1375_, v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1(){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1384_ = l_Lean_Fmt_fmtAttribute;
v___x_1385_ = ((lean_object*)(l_Lean_Fmt_fmtConvAnyGoals___closed__1));
v___x_1386_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___closed__1));
v___x_1387_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvAnyGoals___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1384_, v___x_1385_, v___x_1386_, v___x_1387_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___boxed(lean_object* v_a_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1();
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFocus(lean_object* v_x_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1402_ = ((lean_object*)(l_Lean_Fmt_fmtConvFocus___closed__1));
lean_inc(v_x_1399_);
v___x_1403_ = l_Lean_Syntax_isOfKind(v_x_1399_, v___x_1402_);
if (v___x_1403_ == 0)
{
lean_object* v___x_1404_; lean_object* v___x_1405_; 
lean_dec(v_x_1399_);
v___x_1404_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
lean_ctor_set(v___x_1405_, 1, v_a_1401_);
return v___x_1405_;
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = l_Lean_Syntax_getArg(v_x_1399_, v___x_1406_);
v___x_1408_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1407_);
v___x_1409_ = l_Lean_Syntax_isOfKind(v___x_1407_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
lean_dec(v___x_1407_);
lean_dec(v_x_1399_);
v___x_1410_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1410_);
lean_ctor_set(v___x_1411_, 1, v_a_1401_);
return v___x_1411_;
}
else
{
lean_object* v___x_1412_; lean_object* v_tk_1413_; lean_object* v___x_1414_; 
v___x_1412_ = lean_unsigned_to_nat(0u);
v_tk_1413_ = l_Lean_Syntax_getArg(v_x_1399_, v___x_1412_);
lean_dec(v_x_1399_);
v___x_1414_ = l_Lean_Fmt_fmt(v_tk_1413_, v_a_1400_, v_a_1401_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v_a_1416_; lean_object* v___x_1417_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_a_1415_);
v_a_1416_ = lean_ctor_get(v___x_1414_, 1);
lean_inc(v_a_1416_);
lean_dec_ref_known(v___x_1414_, 2);
v___x_1417_ = l_Lean_Fmt_fmt(v___x_1407_, v_a_1400_, v_a_1416_);
if (lean_ptr_tag(v___x_1417_) == 0)
{
lean_object* v_a_1418_; lean_object* v_a_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1428_; 
v_a_1418_ = lean_ctor_get(v___x_1417_, 0);
v_a_1419_ = lean_ctor_get(v___x_1417_, 1);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1421_ = v___x_1417_;
v_isShared_1422_ = v_isSharedCheck_1428_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_a_1419_);
lean_inc(v_a_1418_);
lean_dec(v___x_1417_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1428_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___x_1423_ = 1;
v___x_1424_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1415_, v_a_1418_, v___x_1423_);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 0, v___x_1424_);
v___x_1426_ = v___x_1421_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v_a_1419_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
else
{
lean_dec(v_a_1415_);
return v___x_1417_;
}
}
else
{
lean_dec(v___x_1407_);
return v___x_1414_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFocus___boxed(lean_object* v_x_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_Lean_Fmt_fmtConvFocus(v_x_1429_, v_a_1430_, v_a_1431_);
lean_dec_ref(v_a_1430_);
return v_res_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1(){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1439_ = l_Lean_Fmt_fmtAttribute;
v___x_1440_ = ((lean_object*)(l_Lean_Fmt_fmtConvFocus___closed__1));
v___x_1441_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___closed__1));
v___x_1442_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvFocus___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1439_, v___x_1440_, v___x_1441_, v___x_1442_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___boxed(lean_object* v_a_1445_){
_start:
{
lean_object* v_res_1446_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1();
v_res_1446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1446_, 0, _res.v0);
}
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFailIfSuccess(lean_object* v_x_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v___x_1457_; uint8_t v___x_1458_; 
v___x_1457_ = ((lean_object*)(l_Lean_Fmt_fmtConvFailIfSuccess___closed__1));
lean_inc(v_x_1454_);
v___x_1458_ = l_Lean_Syntax_isOfKind(v_x_1454_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
lean_dec(v_x_1454_);
v___x_1459_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
lean_ctor_set(v___x_1460_, 1, v_a_1456_);
return v___x_1460_;
}
else
{
lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; 
v___x_1461_ = lean_unsigned_to_nat(1u);
v___x_1462_ = l_Lean_Syntax_getArg(v_x_1454_, v___x_1461_);
v___x_1463_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1462_);
v___x_1464_ = l_Lean_Syntax_isOfKind(v___x_1462_, v___x_1463_);
if (v___x_1464_ == 0)
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
lean_dec(v___x_1462_);
lean_dec(v_x_1454_);
v___x_1465_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v_a_1456_);
return v___x_1466_;
}
else
{
lean_object* v___x_1467_; lean_object* v_tk_1468_; lean_object* v___x_1469_; 
v___x_1467_ = lean_unsigned_to_nat(0u);
v_tk_1468_ = l_Lean_Syntax_getArg(v_x_1454_, v___x_1467_);
lean_dec(v_x_1454_);
v___x_1469_ = l_Lean_Fmt_fmt(v_tk_1468_, v_a_1455_, v_a_1456_);
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v_a_1471_; lean_object* v___x_1472_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
lean_inc(v_a_1470_);
v_a_1471_ = lean_ctor_get(v___x_1469_, 1);
lean_inc(v_a_1471_);
lean_dec_ref_known(v___x_1469_, 2);
v___x_1472_ = l_Lean_Fmt_fmt(v___x_1462_, v_a_1455_, v_a_1471_);
if (lean_ptr_tag(v___x_1472_) == 0)
{
lean_object* v_a_1473_; lean_object* v_a_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1483_; 
v_a_1473_ = lean_ctor_get(v___x_1472_, 0);
v_a_1474_ = lean_ctor_get(v___x_1472_, 1);
v_isSharedCheck_1483_ = !lean_is_exclusive(v___x_1472_);
if (v_isSharedCheck_1483_ == 0)
{
v___x_1476_ = v___x_1472_;
v_isShared_1477_ = v_isSharedCheck_1483_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_a_1474_);
lean_inc(v_a_1473_);
lean_dec(v___x_1472_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1483_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
uint8_t v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1481_; 
v___x_1478_ = 1;
v___x_1479_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1470_, v_a_1473_, v___x_1478_);
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 0, v___x_1479_);
v___x_1481_ = v___x_1476_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1479_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_a_1474_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
return v___x_1481_;
}
}
}
else
{
lean_dec(v_a_1470_);
return v___x_1472_;
}
}
else
{
lean_dec(v___x_1462_);
return v___x_1469_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFailIfSuccess___boxed(lean_object* v_x_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_Fmt_fmtConvFailIfSuccess(v_x_1484_, v_a_1485_, v_a_1486_);
lean_dec_ref(v_a_1485_);
return v_res_1487_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1(){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1494_ = l_Lean_Fmt_fmtAttribute;
v___x_1495_ = ((lean_object*)(l_Lean_Fmt_fmtConvFailIfSuccess___closed__1));
v___x_1496_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___closed__1));
v___x_1497_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvFailIfSuccess___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1494_, v___x_1495_, v___x_1496_, v___x_1497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___boxed(lean_object* v_a_1500_){
_start:
{
lean_object* v_res_1501_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1();
v_res_1501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1501_, 0, _res.v0);
}
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTry(lean_object* v_x_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_){
_start:
{
lean_object* v___x_1512_; uint8_t v___x_1513_; 
v___x_1512_ = ((lean_object*)(l_Lean_Fmt_fmtConvTry___closed__1));
lean_inc(v_x_1509_);
v___x_1513_ = l_Lean_Syntax_isOfKind(v_x_1509_, v___x_1512_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1515_; 
lean_dec(v_x_1509_);
v___x_1514_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
lean_ctor_set(v___x_1515_, 1, v_a_1511_);
return v___x_1515_;
}
else
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; 
v___x_1516_ = lean_unsigned_to_nat(1u);
v___x_1517_ = l_Lean_Syntax_getArg(v_x_1509_, v___x_1516_);
v___x_1518_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1517_);
v___x_1519_ = l_Lean_Syntax_isOfKind(v___x_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
lean_dec(v___x_1517_);
lean_dec(v_x_1509_);
v___x_1520_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
lean_ctor_set(v___x_1521_, 1, v_a_1511_);
return v___x_1521_;
}
else
{
lean_object* v___x_1522_; lean_object* v_tk_1523_; lean_object* v___x_1524_; 
v___x_1522_ = lean_unsigned_to_nat(0u);
v_tk_1523_ = l_Lean_Syntax_getArg(v_x_1509_, v___x_1522_);
lean_dec(v_x_1509_);
v___x_1524_ = l_Lean_Fmt_fmt(v_tk_1523_, v_a_1510_, v_a_1511_);
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; lean_object* v_a_1526_; lean_object* v___x_1527_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_a_1525_);
v_a_1526_ = lean_ctor_get(v___x_1524_, 1);
lean_inc(v_a_1526_);
lean_dec_ref_known(v___x_1524_, 2);
v___x_1527_ = l_Lean_Fmt_fmt(v___x_1517_, v_a_1510_, v_a_1526_);
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1538_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
v_a_1529_ = lean_ctor_get(v___x_1527_, 1);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1531_ = v___x_1527_;
v_isShared_1532_ = v_isSharedCheck_1538_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_inc(v_a_1528_);
lean_dec(v___x_1527_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1538_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
uint8_t v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1536_; 
v___x_1533_ = 1;
v___x_1534_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1525_, v_a_1528_, v___x_1533_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1534_);
v___x_1536_ = v___x_1531_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_a_1529_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
}
else
{
lean_dec(v_a_1525_);
return v___x_1527_;
}
}
else
{
lean_dec(v___x_1517_);
return v___x_1524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTry___boxed(lean_object* v_x_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l_Lean_Fmt_fmtConvTry(v_x_1539_, v_a_1540_, v_a_1541_);
lean_dec_ref(v_a_1540_);
return v_res_1542_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1(){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1549_ = l_Lean_Fmt_fmtAttribute;
v___x_1550_ = ((lean_object*)(l_Lean_Fmt_fmtConvTry___closed__1));
v___x_1551_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___closed__1));
v___x_1552_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvTry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1549_, v___x_1550_, v___x_1551_, v___x_1552_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___boxed(lean_object* v_a_1555_){
_start:
{
lean_object* v_res_1556_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1();
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRepeat(lean_object* v_x_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
lean_object* v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = ((lean_object*)(l_Lean_Fmt_fmtConvRepeat___closed__1));
lean_inc(v_x_1564_);
v___x_1568_ = l_Lean_Syntax_isOfKind(v_x_1564_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
lean_dec(v_x_1564_);
v___x_1569_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1569_);
lean_ctor_set(v___x_1570_, 1, v_a_1566_);
return v___x_1570_;
}
else
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1571_ = lean_unsigned_to_nat(1u);
v___x_1572_ = l_Lean_Syntax_getArg(v_x_1564_, v___x_1571_);
v___x_1573_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1572_);
v___x_1574_ = l_Lean_Syntax_isOfKind(v___x_1572_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_dec(v___x_1572_);
lean_dec(v_x_1564_);
v___x_1575_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
lean_ctor_set(v___x_1576_, 1, v_a_1566_);
return v___x_1576_;
}
else
{
lean_object* v___x_1577_; lean_object* v_tk_1578_; lean_object* v___x_1579_; 
v___x_1577_ = lean_unsigned_to_nat(0u);
v_tk_1578_ = l_Lean_Syntax_getArg(v_x_1564_, v___x_1577_);
lean_dec(v_x_1564_);
v___x_1579_ = l_Lean_Fmt_fmt(v_tk_1578_, v_a_1565_, v_a_1566_);
if (lean_ptr_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; lean_object* v_a_1581_; lean_object* v___x_1582_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_a_1580_);
v_a_1581_ = lean_ctor_get(v___x_1579_, 1);
lean_inc(v_a_1581_);
lean_dec_ref_known(v___x_1579_, 2);
v___x_1582_ = l_Lean_Fmt_fmt(v___x_1572_, v_a_1565_, v_a_1581_);
if (lean_ptr_tag(v___x_1582_) == 0)
{
lean_object* v_a_1583_; lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1593_; 
v_a_1583_ = lean_ctor_get(v___x_1582_, 0);
v_a_1584_ = lean_ctor_get(v___x_1582_, 1);
v_isSharedCheck_1593_ = !lean_is_exclusive(v___x_1582_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1586_ = v___x_1582_;
v_isShared_1587_ = v_isSharedCheck_1593_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_inc(v_a_1583_);
lean_dec(v___x_1582_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1593_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
uint8_t v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1591_; 
v___x_1588_ = 1;
v___x_1589_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1580_, v_a_1583_, v___x_1588_);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v___x_1589_);
v___x_1591_ = v___x_1586_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1589_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_a_1584_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
else
{
lean_dec(v_a_1580_);
return v___x_1582_;
}
}
else
{
lean_dec(v___x_1572_);
return v___x_1579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRepeat___boxed(lean_object* v_x_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_Fmt_fmtConvRepeat(v_x_1594_, v_a_1595_, v_a_1596_);
lean_dec_ref(v_a_1595_);
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1(){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1604_ = l_Lean_Fmt_fmtAttribute;
v___x_1605_ = ((lean_object*)(l_Lean_Fmt_fmtConvRepeat___closed__1));
v___x_1606_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___closed__1));
v___x_1607_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvRepeat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1604_, v___x_1605_, v___x_1606_, v___x_1607_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___boxed(lean_object* v_a_1610_){
_start:
{
lean_object* v_res_1611_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1();
v_res_1611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1611_, 0, _res.v0);
}
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase(lean_object* v_x_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
lean_object* v___x_1622_; uint8_t v___x_1623_; 
v___x_1622_ = ((lean_object*)(l_Lean_Fmt_fmtConvCase___closed__1));
lean_inc(v_x_1619_);
v___x_1623_ = l_Lean_Syntax_isOfKind(v_x_1619_, v___x_1622_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
lean_dec(v_x_1619_);
v___x_1624_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1624_);
lean_ctor_set(v___x_1625_, 1, v_a_1621_);
return v___x_1625_;
}
else
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1626_ = lean_unsigned_to_nat(3u);
v___x_1627_ = l_Lean_Syntax_getArg(v_x_1619_, v___x_1626_);
v___x_1628_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1627_);
v___x_1629_ = l_Lean_Syntax_isOfKind(v___x_1627_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec(v___x_1627_);
lean_dec(v_x_1619_);
v___x_1630_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
lean_ctor_set(v___x_1631_, 1, v_a_1621_);
return v___x_1631_;
}
else
{
lean_object* v___x_1632_; lean_object* v_caseTk_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v_arrowTk_1637_; lean_object* v_args_1638_; lean_object* v___x_1639_; 
v___x_1632_ = lean_unsigned_to_nat(0u);
v_caseTk_1633_ = l_Lean_Syntax_getArg(v_x_1619_, v___x_1632_);
v___x_1634_ = lean_unsigned_to_nat(1u);
v___x_1635_ = l_Lean_Syntax_getArg(v_x_1619_, v___x_1634_);
v___x_1636_ = lean_unsigned_to_nat(2u);
v_arrowTk_1637_ = l_Lean_Syntax_getArg(v_x_1619_, v___x_1636_);
lean_dec(v_x_1619_);
v_args_1638_ = l_Lean_Syntax_getArgs(v___x_1635_);
lean_dec(v___x_1635_);
v___x_1639_ = l_Lean_Fmt_fmtCaseDeclaration___redArg(v_caseTk_1633_, v_args_1638_, v_arrowTk_1637_, v___x_1627_, v_a_1620_, v_a_1621_);
return v___x_1639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase___boxed(lean_object* v_x_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Lean_Fmt_fmtConvCase(v_x_1640_, v_a_1641_, v_a_1642_);
lean_dec_ref(v_a_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1(){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1650_ = l_Lean_Fmt_fmtAttribute;
v___x_1651_ = ((lean_object*)(l_Lean_Fmt_fmtConvCase___closed__1));
v___x_1652_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___closed__1));
v___x_1653_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvCase___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1650_, v___x_1651_, v___x_1652_, v___x_1653_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___boxed(lean_object* v_a_1656_){
_start:
{
lean_object* v_res_1657_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1();
v_res_1657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1657_, 0, _res.v0);
}
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase_x27(lean_object* v_x_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v___x_1668_; uint8_t v___x_1669_; 
v___x_1668_ = ((lean_object*)(l_Lean_Fmt_fmtConvCase_x27___closed__1));
lean_inc(v_x_1665_);
v___x_1669_ = l_Lean_Syntax_isOfKind(v_x_1665_, v___x_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_dec(v_x_1665_);
v___x_1670_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_ctor_set(v___x_1671_, 1, v_a_1667_);
return v___x_1671_;
}
else
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v___x_1672_ = lean_unsigned_to_nat(3u);
v___x_1673_ = l_Lean_Syntax_getArg(v_x_1665_, v___x_1672_);
v___x_1674_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1673_);
v___x_1675_ = l_Lean_Syntax_isOfKind(v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_dec(v___x_1673_);
lean_dec(v_x_1665_);
v___x_1676_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
lean_ctor_set(v___x_1677_, 1, v_a_1667_);
return v___x_1677_;
}
else
{
lean_object* v___x_1678_; lean_object* v_caseTk_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v_arrowTk_1683_; lean_object* v_args_1684_; lean_object* v___x_1685_; 
v___x_1678_ = lean_unsigned_to_nat(0u);
v_caseTk_1679_ = l_Lean_Syntax_getArg(v_x_1665_, v___x_1678_);
v___x_1680_ = lean_unsigned_to_nat(1u);
v___x_1681_ = l_Lean_Syntax_getArg(v_x_1665_, v___x_1680_);
v___x_1682_ = lean_unsigned_to_nat(2u);
v_arrowTk_1683_ = l_Lean_Syntax_getArg(v_x_1665_, v___x_1682_);
lean_dec(v_x_1665_);
v_args_1684_ = l_Lean_Syntax_getArgs(v___x_1681_);
lean_dec(v___x_1681_);
v___x_1685_ = l_Lean_Fmt_fmtCaseDeclaration___redArg(v_caseTk_1679_, v_args_1684_, v_arrowTk_1683_, v___x_1673_, v_a_1666_, v_a_1667_);
return v___x_1685_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCase_x27___boxed(lean_object* v_x_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_Lean_Fmt_fmtConvCase_x27(v_x_1686_, v_a_1687_, v_a_1688_);
lean_dec_ref(v_a_1687_);
return v_res_1689_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1(){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1696_ = l_Lean_Fmt_fmtAttribute;
v___x_1697_ = ((lean_object*)(l_Lean_Fmt_fmtConvCase_x27___closed__1));
v___x_1698_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___closed__1));
v___x_1699_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvCase_x27___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1696_, v___x_1697_, v___x_1698_, v___x_1699_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___boxed(lean_object* v_a_1702_){
_start:
{
lean_object* v_res_1703_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1();
v_res_1703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1703_, 0, _res.v0);
}
return v_res_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNext(lean_object* v_x_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_){
_start:
{
lean_object* v___x_1714_; uint8_t v___x_1715_; 
v___x_1714_ = ((lean_object*)(l_Lean_Fmt_fmtConvNext___closed__1));
lean_inc(v_x_1711_);
v___x_1715_ = l_Lean_Syntax_isOfKind(v_x_1711_, v___x_1714_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; 
lean_dec(v_x_1711_);
v___x_1716_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1716_);
lean_ctor_set(v___x_1717_, 1, v_a_1713_);
return v___x_1717_;
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1718_ = lean_unsigned_to_nat(3u);
v___x_1719_ = l_Lean_Syntax_getArg(v_x_1711_, v___x_1718_);
v___x_1720_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1719_);
v___x_1721_ = l_Lean_Syntax_isOfKind(v___x_1719_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
lean_dec(v___x_1719_);
lean_dec(v_x_1711_);
v___x_1722_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
lean_ctor_set(v___x_1723_, 1, v_a_1713_);
return v___x_1723_;
}
else
{
lean_object* v___x_1724_; lean_object* v_nextTk_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v_arrowTk_1729_; lean_object* v_args_1730_; lean_object* v___x_1731_; 
v___x_1724_ = lean_unsigned_to_nat(0u);
v_nextTk_1725_ = l_Lean_Syntax_getArg(v_x_1711_, v___x_1724_);
v___x_1726_ = lean_unsigned_to_nat(1u);
v___x_1727_ = l_Lean_Syntax_getArg(v_x_1711_, v___x_1726_);
v___x_1728_ = lean_unsigned_to_nat(2u);
v_arrowTk_1729_ = l_Lean_Syntax_getArg(v_x_1711_, v___x_1728_);
lean_dec(v_x_1711_);
v_args_1730_ = l_Lean_Syntax_getArgs(v___x_1727_);
lean_dec(v___x_1727_);
v___x_1731_ = l_Lean_Fmt_fmtNextLike___redArg(v_nextTk_1725_, v_args_1730_, v_arrowTk_1729_, v___x_1719_, v_a_1712_, v_a_1713_);
return v___x_1731_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvNext___boxed(lean_object* v_x_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l_Lean_Fmt_fmtConvNext(v_x_1732_, v_a_1733_, v_a_1734_);
lean_dec_ref(v_a_1733_);
return v_res_1735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1(){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1742_ = l_Lean_Fmt_fmtAttribute;
v___x_1743_ = ((lean_object*)(l_Lean_Fmt_fmtConvNext___closed__1));
v___x_1744_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___closed__1));
v___x_1745_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvNext___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1742_, v___x_1743_, v___x_1744_, v___x_1745_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___boxed(lean_object* v_a_1748_){
_start:
{
lean_object* v_res_1749_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1();
v_res_1749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1749_, 0, _res.v0);
}
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDot(lean_object* v_x_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_){
_start:
{
lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = ((lean_object*)(l_Lean_Fmt_fmtConvDot___closed__1));
lean_inc(v_x_1757_);
v___x_1761_ = l_Lean_Syntax_isOfKind(v_x_1757_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; lean_object* v___x_1763_; 
lean_dec(v_x_1757_);
v___x_1762_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1762_);
lean_ctor_set(v___x_1763_, 1, v_a_1759_);
return v___x_1763_;
}
else
{
lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v___x_1767_; 
v___x_1764_ = lean_unsigned_to_nat(1u);
v___x_1765_ = l_Lean_Syntax_getArg(v_x_1757_, v___x_1764_);
v___x_1766_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_1765_);
v___x_1767_ = l_Lean_Syntax_isOfKind(v___x_1765_, v___x_1766_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; lean_object* v___x_1769_; 
lean_dec(v___x_1765_);
lean_dec(v_x_1757_);
v___x_1768_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
lean_ctor_set(v___x_1769_, 1, v_a_1759_);
return v___x_1769_;
}
else
{
lean_object* v___x_1770_; lean_object* v_dotTk_1771_; lean_object* v___x_1772_; 
v___x_1770_ = lean_unsigned_to_nat(0u);
v_dotTk_1771_ = l_Lean_Syntax_getArg(v_x_1757_, v___x_1770_);
lean_dec(v_x_1757_);
v___x_1772_ = l_Lean_Fmt_fmt(v_dotTk_1771_, v_a_1758_, v_a_1759_);
if (lean_ptr_tag(v___x_1772_) == 0)
{
lean_object* v_a_1773_; lean_object* v_a_1774_; lean_object* v___x_1775_; 
v_a_1773_ = lean_ctor_get(v___x_1772_, 0);
lean_inc(v_a_1773_);
v_a_1774_ = lean_ctor_get(v___x_1772_, 1);
lean_inc(v_a_1774_);
lean_dec_ref_known(v___x_1772_, 2);
v___x_1775_ = l_Lean_Fmt_fmt(v___x_1765_, v_a_1758_, v_a_1774_);
if (lean_ptr_tag(v___x_1775_) == 0)
{
lean_object* v_a_1776_; lean_object* v_a_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1790_; 
v_a_1776_ = lean_ctor_get(v___x_1775_, 0);
v_a_1777_ = lean_ctor_get(v___x_1775_, 1);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1779_ = v___x_1775_;
v_isShared_1780_ = v_isSharedCheck_1790_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_a_1777_);
lean_inc(v_a_1776_);
lean_dec(v___x_1775_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1790_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1788_; 
v___x_1781_ = lean_unsigned_to_nat(2u);
v___x_1782_ = lean_mk_empty_array_with_capacity(v___x_1781_);
v___x_1783_ = lean_array_push(v___x_1782_, v_a_1773_);
v___x_1784_ = lean_array_push(v___x_1783_, v_a_1776_);
v___x_1785_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_1784_);
lean_dec_ref(v___x_1784_);
v___x_1786_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1785_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 0, v___x_1786_);
v___x_1788_ = v___x_1779_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v___x_1786_);
lean_ctor_set(v_reuseFailAlloc_1789_, 1, v_a_1777_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
else
{
lean_dec(v_a_1773_);
return v___x_1775_;
}
}
else
{
lean_dec(v___x_1765_);
return v___x_1772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDot___boxed(lean_object* v_x_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Lean_Fmt_fmtConvDot(v_x_1791_, v_a_1792_, v_a_1793_);
lean_dec_ref(v_a_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1(){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1801_ = l_Lean_Fmt_fmtAttribute;
v___x_1802_ = ((lean_object*)(l_Lean_Fmt_fmtConvDot___closed__1));
v___x_1803_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___closed__1));
v___x_1804_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvDot___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1801_, v___x_1802_, v___x_1803_, v___x_1804_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___boxed(lean_object* v_a_1807_){
_start:
{
lean_object* v_res_1808_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1();
v_res_1808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1808_, 0, _res.v0);
}
return v_res_1808_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtConvSeqFocus___closed__2(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1814_ = lean_box(0);
v___x_1815_ = lean_unsigned_to_nat(16u);
v___x_1816_ = lean_mk_array(v___x_1815_, v___x_1814_);
return v___x_1816_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtConvSeqFocus___closed__3(void){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1817_ = lean_obj_once(&l_Lean_Fmt_fmtConvSeqFocus___closed__2, &l_Lean_Fmt_fmtConvSeqFocus___closed__2_once, _init_l_Lean_Fmt_fmtConvSeqFocus___closed__2);
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
lean_ctor_set(v___x_1819_, 1, v___x_1817_);
return v___x_1819_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtConvSeqFocus___closed__4(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; uint8_t v___x_1822_; lean_object* v___x_1823_; 
v___x_1820_ = lean_obj_once(&l_Lean_Fmt_fmtConvSeqFocus___closed__3, &l_Lean_Fmt_fmtConvSeqFocus___closed__3_once, _init_l_Lean_Fmt_fmtConvSeqFocus___closed__3);
v___x_1821_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeqFocus___closed__1));
v___x_1822_ = 0;
v___x_1823_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_1823_, 0, v___x_1821_);
lean_ctor_set(v___x_1823_, 1, v___x_1820_);
lean_ctor_set_uint8(v___x_1823_, sizeof(void*)*2, v___x_1822_);
lean_ctor_set_uint8(v___x_1823_, sizeof(void*)*2 + 1, v___x_1822_);
return v___x_1823_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtConvSeqFocus(void){
_start:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_obj_once(&l_Lean_Fmt_fmtConvSeqFocus___closed__4, &l_Lean_Fmt_fmtConvSeqFocus___closed__4_once, _init_l_Lean_Fmt_fmtConvSeqFocus___closed__4);
return v___x_1824_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1(){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1838_ = l_Lean_Fmt_infixFmtAttribute;
v___x_1839_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__1));
v___x_1840_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___closed__3));
v___x_1841_ = l_Lean_Fmt_fmtConvSeqFocus;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1838_, v___x_1839_, v___x_1840_, v___x_1841_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___boxed(lean_object* v_a_1844_){
_start:
{
lean_object* v_res_1845_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1();
v_res_1845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1845_, 0, _res.v0);
}
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRw(lean_object* v_x_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__1));
lean_inc(v_x_1865_);
v___x_1869_ = l_Lean_Syntax_isOfKind(v_x_1865_, v___x_1868_);
if (v___x_1869_ == 0)
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
lean_dec(v_x_1865_);
v___x_1870_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
lean_ctor_set(v___x_1871_, 1, v_a_1867_);
return v___x_1871_;
}
else
{
lean_object* v___x_1872_; lean_object* v_cfg_1873_; lean_object* v___x_1874_; uint8_t v___x_1875_; 
v___x_1872_ = lean_unsigned_to_nat(1u);
v_cfg_1873_ = l_Lean_Syntax_getArg(v_x_1865_, v___x_1872_);
v___x_1874_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_1873_);
v___x_1875_ = l_Lean_Syntax_isOfKind(v_cfg_1873_, v___x_1874_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; 
lean_dec(v_cfg_1873_);
lean_dec(v_x_1865_);
v___x_1876_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1876_);
lean_ctor_set(v___x_1877_, 1, v_a_1867_);
return v___x_1877_;
}
else
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; uint8_t v___x_1881_; 
v___x_1878_ = lean_unsigned_to_nat(2u);
v___x_1879_ = l_Lean_Syntax_getArg(v_x_1865_, v___x_1878_);
v___x_1880_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__5));
lean_inc(v___x_1879_);
v___x_1881_ = l_Lean_Syntax_isOfKind(v___x_1879_, v___x_1880_);
if (v___x_1881_ == 0)
{
lean_object* v___x_1882_; lean_object* v___x_1883_; 
lean_dec(v___x_1879_);
lean_dec(v_cfg_1873_);
lean_dec(v_x_1865_);
v___x_1882_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
lean_ctor_set(v___x_1883_, 1, v_a_1867_);
return v___x_1883_;
}
else
{
lean_object* v___x_1884_; lean_object* v_rwTk_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1884_ = lean_unsigned_to_nat(0u);
v_rwTk_1885_ = l_Lean_Syntax_getArg(v_x_1865_, v___x_1884_);
lean_dec(v_x_1865_);
v___x_1886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1886_, 0, v_cfg_1873_);
v___x_1887_ = lean_box(0);
v___x_1888_ = l_Lean_Fmt_fmtRwLike(v_rwTk_1885_, v___x_1886_, v___x_1879_, v___x_1887_, v_a_1866_, v_a_1867_);
return v___x_1888_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRw___boxed(lean_object* v_x_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_){
_start:
{
lean_object* v_res_1892_; 
v_res_1892_ = l_Lean_Fmt_fmtConvRw(v_x_1889_, v_a_1890_, v_a_1891_);
lean_dec_ref(v_a_1890_);
return v_res_1892_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1(){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1899_ = l_Lean_Fmt_fmtAttribute;
v___x_1900_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__1));
v___x_1901_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___closed__1));
v___x_1902_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvRw___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1899_, v___x_1900_, v___x_1901_, v___x_1902_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___boxed(lean_object* v_a_1905_){
_start:
{
lean_object* v_res_1906_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1();
v_res_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1906_, 0, _res.v0);
}
return v_res_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvErw(lean_object* v_x_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v___x_1917_; uint8_t v___x_1918_; 
v___x_1917_ = ((lean_object*)(l_Lean_Fmt_fmtConvErw___closed__1));
lean_inc(v_x_1914_);
v___x_1918_ = l_Lean_Syntax_isOfKind(v_x_1914_, v___x_1917_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_dec(v_x_1914_);
v___x_1919_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v_a_1916_);
return v___x_1920_;
}
else
{
lean_object* v___x_1921_; lean_object* v_cfg_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1921_ = lean_unsigned_to_nat(1u);
v_cfg_1922_ = l_Lean_Syntax_getArg(v_x_1914_, v___x_1921_);
v___x_1923_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_1922_);
v___x_1924_ = l_Lean_Syntax_isOfKind(v_cfg_1922_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
lean_dec(v_cfg_1922_);
lean_dec(v_x_1914_);
v___x_1925_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set(v___x_1926_, 1, v_a_1916_);
return v___x_1926_;
}
else
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; uint8_t v___x_1930_; 
v___x_1927_ = lean_unsigned_to_nat(2u);
v___x_1928_ = l_Lean_Syntax_getArg(v_x_1914_, v___x_1927_);
v___x_1929_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__5));
lean_inc(v___x_1928_);
v___x_1930_ = l_Lean_Syntax_isOfKind(v___x_1928_, v___x_1929_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
lean_dec(v___x_1928_);
lean_dec(v_cfg_1922_);
lean_dec(v_x_1914_);
v___x_1931_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v_a_1916_);
return v___x_1932_;
}
else
{
lean_object* v___x_1933_; lean_object* v_erwTk_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1933_ = lean_unsigned_to_nat(0u);
v_erwTk_1934_ = l_Lean_Syntax_getArg(v_x_1914_, v___x_1933_);
lean_dec(v_x_1914_);
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v_cfg_1922_);
v___x_1936_ = lean_box(0);
v___x_1937_ = l_Lean_Fmt_fmtRwLike(v_erwTk_1934_, v___x_1935_, v___x_1928_, v___x_1936_, v_a_1915_, v_a_1916_);
return v___x_1937_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvErw___boxed(lean_object* v_x_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v_res_1941_; 
v_res_1941_ = l_Lean_Fmt_fmtConvErw(v_x_1938_, v_a_1939_, v_a_1940_);
lean_dec_ref(v_a_1939_);
return v_res_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1(){
_start:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v___x_1948_ = l_Lean_Fmt_fmtAttribute;
v___x_1949_ = ((lean_object*)(l_Lean_Fmt_fmtConvErw___closed__1));
v___x_1950_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___closed__1));
v___x_1951_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvErw___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1948_, v___x_1949_, v___x_1950_, v___x_1951_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___boxed(lean_object* v_a_1954_){
_start:
{
lean_object* v_res_1955_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1();
v_res_1955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1955_, 0, _res.v0);
}
return v_res_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRewrite(lean_object* v_x_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_){
_start:
{
lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1966_ = ((lean_object*)(l_Lean_Fmt_fmtConvRewrite___closed__1));
lean_inc(v_x_1963_);
v___x_1967_ = l_Lean_Syntax_isOfKind(v_x_1963_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_object* v___x_1968_; lean_object* v___x_1969_; 
lean_dec(v_x_1963_);
v___x_1968_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
lean_ctor_set(v___x_1969_, 1, v_a_1965_);
return v___x_1969_;
}
else
{
lean_object* v___x_1970_; lean_object* v_cfg_1971_; lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1970_ = lean_unsigned_to_nat(1u);
v_cfg_1971_ = l_Lean_Syntax_getArg(v_x_1963_, v___x_1970_);
v___x_1972_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_1971_);
v___x_1973_ = l_Lean_Syntax_isOfKind(v_cfg_1971_, v___x_1972_);
if (v___x_1973_ == 0)
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
lean_dec(v_cfg_1971_);
lean_dec(v_x_1963_);
v___x_1974_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
lean_ctor_set(v___x_1975_, 1, v_a_1965_);
return v___x_1975_;
}
else
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1976_ = lean_unsigned_to_nat(2u);
v___x_1977_ = l_Lean_Syntax_getArg(v_x_1963_, v___x_1976_);
v___x_1978_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__5));
lean_inc(v___x_1977_);
v___x_1979_ = l_Lean_Syntax_isOfKind(v___x_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
lean_dec(v___x_1977_);
lean_dec(v_cfg_1971_);
lean_dec(v_x_1963_);
v___x_1980_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v_a_1965_);
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; lean_object* v_rewriteTk_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1982_ = lean_unsigned_to_nat(0u);
v_rewriteTk_1983_ = l_Lean_Syntax_getArg(v_x_1963_, v___x_1982_);
lean_dec(v_x_1963_);
v___x_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1984_, 0, v_cfg_1971_);
v___x_1985_ = lean_box(0);
v___x_1986_ = l_Lean_Fmt_fmtRwLike(v_rewriteTk_1983_, v___x_1984_, v___x_1977_, v___x_1985_, v_a_1964_, v_a_1965_);
return v___x_1986_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvRewrite___boxed(lean_object* v_x_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l_Lean_Fmt_fmtConvRewrite(v_x_1987_, v_a_1988_, v_a_1989_);
lean_dec_ref(v_a_1988_);
return v_res_1990_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1(){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1997_ = l_Lean_Fmt_fmtAttribute;
v___x_1998_ = ((lean_object*)(l_Lean_Fmt_fmtConvRewrite___closed__1));
v___x_1999_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___closed__1));
v___x_2000_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvRewrite___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1997_, v___x_1998_, v___x_1999_, v___x_2000_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___boxed(lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1();
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimp(lean_object* v_x_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v___x_2021_; uint8_t v___x_2022_; 
v___x_2021_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimp___closed__1));
lean_inc(v_x_2018_);
v___x_2022_ = l_Lean_Syntax_isOfKind(v_x_2018_, v___x_2021_);
if (v___x_2022_ == 0)
{
lean_object* v___x_2023_; lean_object* v___x_2024_; 
lean_dec(v_x_2018_);
v___x_2023_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2023_);
lean_ctor_set(v___x_2024_, 1, v_a_2020_);
return v___x_2024_;
}
else
{
lean_object* v___x_2025_; lean_object* v_cfg_2026_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v___y_2034_; lean_object* v___y_2035_; lean_object* v___x_2038_; uint8_t v___x_2039_; 
v___x_2025_ = lean_unsigned_to_nat(1u);
v_cfg_2026_ = l_Lean_Syntax_getArg(v_x_2018_, v___x_2025_);
v___x_2038_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2026_);
v___x_2039_ = l_Lean_Syntax_isOfKind(v_cfg_2026_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
lean_dec(v_cfg_2026_);
lean_dec(v_x_2018_);
v___x_2040_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2041_, 0, v___x_2040_);
lean_ctor_set(v___x_2041_, 1, v_a_2020_);
return v___x_2041_;
}
else
{
lean_object* v___x_2042_; lean_object* v_simpTk_2043_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v_lbTk_x3f_2047_; lean_object* v_args_x3f_2048_; lean_object* v_rbTk_x3f_2049_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___x_2063_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v_only_x3f_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v_disch_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2042_ = lean_unsigned_to_nat(0u);
v_simpTk_2043_ = l_Lean_Syntax_getArg(v_x_2018_, v___x_2042_);
v___x_2063_ = lean_unsigned_to_nat(2u);
v___x_2097_ = l_Lean_Syntax_getArg(v_x_2018_, v___x_2063_);
v___x_2098_ = l_Lean_Syntax_isNone(v___x_2097_);
if (v___x_2098_ == 0)
{
uint8_t v___x_2099_; 
lean_inc(v___x_2097_);
v___x_2099_ = l_Lean_Syntax_matchesNull(v___x_2097_, v___x_2025_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_dec(v___x_2097_);
lean_dec(v_simpTk_2043_);
lean_dec(v_cfg_2026_);
lean_dec(v_x_2018_);
v___x_2100_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2100_);
lean_ctor_set(v___x_2101_, 1, v_a_2020_);
return v___x_2101_;
}
else
{
lean_object* v_disch_2102_; lean_object* v___x_2103_; uint8_t v___x_2104_; 
v_disch_2102_ = l_Lean_Syntax_getArg(v___x_2097_, v___x_2042_);
lean_dec(v___x_2097_);
v___x_2103_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimp___closed__3));
lean_inc(v_disch_2102_);
v___x_2104_ = l_Lean_Syntax_isOfKind(v_disch_2102_, v___x_2103_);
if (v___x_2104_ == 0)
{
lean_object* v___x_2105_; lean_object* v___x_2106_; 
lean_dec(v_disch_2102_);
lean_dec(v_simpTk_2043_);
lean_dec(v_cfg_2026_);
lean_dec(v_x_2018_);
v___x_2105_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v_a_2020_);
return v___x_2106_;
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2107_, 0, v_disch_2102_);
v_disch_2085_ = v___x_2107_;
v___y_2086_ = v_a_2019_;
v___y_2087_ = v_a_2020_;
goto v___jp_2084_;
}
}
}
else
{
lean_object* v___x_2108_; 
lean_dec(v___x_2097_);
v___x_2108_ = lean_box(0);
v_disch_2085_ = v___x_2108_;
v___y_2086_ = v_a_2019_;
v___y_2087_ = v_a_2020_;
goto v___jp_2084_;
}
v___jp_2044_:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2052_ = lean_mk_empty_array_with_capacity(v___x_2025_);
v___x_2053_ = lean_array_push(v___x_2052_, v_simpTk_2043_);
if (!lean_is_scalar(v_args_x3f_2048_))
{
lean_object* v_val_2055_; lean_object* v___x_2057_; uint8_t v_isShared_2058_; uint8_t v_isSharedCheck_2062_; 
v_val_2055_ = lean_ctor_get(v_args_x3f_2048_, 0);
v_isSharedCheck_2062_ = !lean_is_exclusive(v_args_x3f_2048_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2057_ = v_args_x3f_2048_;
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
else
{
lean_inc(v_val_2055_);
lean_dec(v_args_x3f_2048_);
v___x_2057_ = lean_box(0);
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
v_resetjp_2056_:
{
lean_object* v___x_2060_; 
if (v_isShared_2058_ == 0)
{
v___x_2060_ = v___x_2057_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_val_2055_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___x_2053_;
v___y_2030_ = v_lbTk_x3f_2047_;
v___y_2031_ = v___y_2045_;
v___y_2032_ = v_rbTk_x3f_2049_;
v___y_2033_ = v___y_2051_;
v___y_2034_ = v___y_2046_;
v___y_2035_ = v___x_2060_;
goto v___jp_2027_;
}
}
}
else
{
lean_object* v___x_2054_; 
v___x_2054_ = lean_box(0);
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___x_2053_;
v___y_2030_ = v_lbTk_x3f_2047_;
v___y_2031_ = v___y_2045_;
v___y_2032_ = v_rbTk_x3f_2049_;
v___y_2033_ = v___y_2051_;
v___y_2034_ = v___y_2046_;
v___y_2035_ = v___x_2054_;
goto v___jp_2027_;
}
}
v___jp_2064_:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; 
v___x_2070_ = lean_unsigned_to_nat(4u);
v___x_2071_ = l_Lean_Syntax_getArg(v_x_2018_, v___x_2070_);
lean_dec(v_x_2018_);
v___x_2072_ = l_Lean_Syntax_isNone(v___x_2071_);
if (v___x_2072_ == 0)
{
uint8_t v___x_2073_; 
lean_inc(v___x_2071_);
v___x_2073_ = l_Lean_Syntax_matchesNull(v___x_2071_, v___y_2066_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
lean_dec(v___x_2071_);
lean_dec(v_only_x3f_2067_);
lean_dec(v___y_2065_);
lean_dec(v_simpTk_2043_);
lean_dec(v_cfg_2026_);
v___x_2074_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
lean_ctor_set(v___x_2075_, 1, v___y_2069_);
return v___x_2075_;
}
else
{
lean_object* v_lbTk_x3f_2076_; lean_object* v___x_2077_; lean_object* v_rbTk_x3f_2078_; lean_object* v_args_x3f_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v_lbTk_x3f_2076_ = l_Lean_Syntax_getArg(v___x_2071_, v___x_2042_);
v___x_2077_ = l_Lean_Syntax_getArg(v___x_2071_, v___x_2025_);
v_rbTk_x3f_2078_ = l_Lean_Syntax_getArg(v___x_2071_, v___x_2063_);
lean_dec(v___x_2071_);
v_args_x3f_2079_ = l_Lean_Syntax_getArgs(v___x_2077_);
lean_dec(v___x_2077_);
v___x_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2080_, 0, v_lbTk_x3f_2076_);
v___x_2081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2081_, 0, v_args_x3f_2079_);
v___x_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2082_, 0, v_rbTk_x3f_2078_);
v___y_2045_ = v___y_2065_;
v___y_2046_ = v_only_x3f_2067_;
v_lbTk_x3f_2047_ = v___x_2080_;
v_args_x3f_2048_ = v___x_2081_;
v_rbTk_x3f_2049_ = v___x_2082_;
v___y_2050_ = v___y_2068_;
v___y_2051_ = v___y_2069_;
goto v___jp_2044_;
}
}
else
{
lean_object* v___x_2083_; 
lean_dec(v___x_2071_);
v___x_2083_ = lean_box(0);
v___y_2045_ = v___y_2065_;
v___y_2046_ = v_only_x3f_2067_;
v_lbTk_x3f_2047_ = v___x_2083_;
v_args_x3f_2048_ = v___x_2083_;
v_rbTk_x3f_2049_ = v___x_2083_;
v___y_2050_ = v___y_2068_;
v___y_2051_ = v___y_2069_;
goto v___jp_2044_;
}
}
v___jp_2084_:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; uint8_t v___x_2090_; 
v___x_2088_ = lean_unsigned_to_nat(3u);
v___x_2089_ = l_Lean_Syntax_getArg(v_x_2018_, v___x_2088_);
v___x_2090_ = l_Lean_Syntax_isNone(v___x_2089_);
if (v___x_2090_ == 0)
{
uint8_t v___x_2091_; 
lean_inc(v___x_2089_);
v___x_2091_ = l_Lean_Syntax_matchesNull(v___x_2089_, v___x_2025_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; lean_object* v___x_2093_; 
lean_dec(v___x_2089_);
lean_dec(v_disch_2085_);
lean_dec(v_simpTk_2043_);
lean_dec(v_cfg_2026_);
lean_dec(v_x_2018_);
v___x_2092_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v___y_2087_);
return v___x_2093_;
}
else
{
lean_object* v_only_x3f_2094_; lean_object* v___x_2095_; 
v_only_x3f_2094_ = l_Lean_Syntax_getArg(v___x_2089_, v___x_2042_);
lean_dec(v___x_2089_);
v___x_2095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2095_, 0, v_only_x3f_2094_);
v___y_2065_ = v_disch_2085_;
v___y_2066_ = v___x_2088_;
v_only_x3f_2067_ = v___x_2095_;
v___y_2068_ = v___y_2086_;
v___y_2069_ = v___y_2087_;
goto v___jp_2064_;
}
}
else
{
lean_object* v___x_2096_; 
lean_dec(v___x_2089_);
v___x_2096_ = lean_box(0);
v___y_2065_ = v_disch_2085_;
v___y_2066_ = v___x_2088_;
v_only_x3f_2067_ = v___x_2096_;
v___y_2068_ = v___y_2086_;
v___y_2069_ = v___y_2087_;
goto v___jp_2064_;
}
}
}
v___jp_2027_:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2036_ = lean_box(0);
v___x_2037_ = l_Lean_Fmt_fmtSimpLike(v___y_2029_, v_cfg_2026_, v___y_2031_, v___y_2034_, v___y_2030_, v___y_2035_, v___y_2032_, v___x_2036_, v___y_2028_, v___y_2033_);
return v___x_2037_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimp___boxed(lean_object* v_x_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Lean_Fmt_fmtConvSimp(v_x_2109_, v_a_2110_, v_a_2111_);
lean_dec_ref(v_a_2110_);
return v_res_2112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1(){
_start:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2119_ = l_Lean_Fmt_fmtAttribute;
v___x_2120_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimp___closed__1));
v___x_2121_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___closed__1));
v___x_2122_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2119_, v___x_2120_, v___x_2121_, v___x_2122_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___boxed(lean_object* v_a_2125_){
_start:
{
lean_object* v_res_2126_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1();
v_res_2126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2126_, 0, _res.v0);
}
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimp(lean_object* v_x_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = ((lean_object*)(l_Lean_Fmt_fmtConvDSimp___closed__1));
lean_inc(v_x_2134_);
v___x_2138_ = l_Lean_Syntax_isOfKind(v_x_2134_, v___x_2137_);
if (v___x_2138_ == 0)
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_dec(v_x_2134_);
v___x_2139_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
lean_ctor_set(v___x_2140_, 1, v_a_2136_);
return v___x_2140_;
}
else
{
lean_object* v___x_2141_; lean_object* v_cfg_2142_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v___x_2141_ = lean_unsigned_to_nat(1u);
v_cfg_2142_ = l_Lean_Syntax_getArg(v_x_2134_, v___x_2141_);
v___x_2154_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2142_);
v___x_2155_ = l_Lean_Syntax_isOfKind(v_cfg_2142_, v___x_2154_);
if (v___x_2155_ == 0)
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
lean_dec(v_cfg_2142_);
lean_dec(v_x_2134_);
v___x_2156_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v_a_2136_);
return v___x_2157_;
}
else
{
lean_object* v___x_2158_; lean_object* v_dsimpTk_2159_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v_lbTk_x3f_2163_; lean_object* v_args_x3f_2164_; lean_object* v_rbTk_x3f_2165_; lean_object* v___y_2166_; lean_object* v___y_2167_; lean_object* v___x_2179_; lean_object* v___y_2181_; lean_object* v___y_2182_; lean_object* v_only_x3f_2183_; lean_object* v___y_2184_; lean_object* v___y_2185_; lean_object* v_disch_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___x_2213_; uint8_t v___x_2214_; 
v___x_2158_ = lean_unsigned_to_nat(0u);
v_dsimpTk_2159_ = l_Lean_Syntax_getArg(v_x_2134_, v___x_2158_);
v___x_2179_ = lean_unsigned_to_nat(2u);
v___x_2213_ = l_Lean_Syntax_getArg(v_x_2134_, v___x_2179_);
v___x_2214_ = l_Lean_Syntax_isNone(v___x_2213_);
if (v___x_2214_ == 0)
{
uint8_t v___x_2215_; 
lean_inc(v___x_2213_);
v___x_2215_ = l_Lean_Syntax_matchesNull(v___x_2213_, v___x_2141_);
if (v___x_2215_ == 0)
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
lean_dec(v___x_2213_);
lean_dec(v_dsimpTk_2159_);
lean_dec(v_cfg_2142_);
lean_dec(v_x_2134_);
v___x_2216_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
lean_ctor_set(v___x_2217_, 1, v_a_2136_);
return v___x_2217_;
}
else
{
lean_object* v_disch_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v_disch_2218_ = l_Lean_Syntax_getArg(v___x_2213_, v___x_2158_);
lean_dec(v___x_2213_);
v___x_2219_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimp___closed__3));
lean_inc(v_disch_2218_);
v___x_2220_ = l_Lean_Syntax_isOfKind(v_disch_2218_, v___x_2219_);
if (v___x_2220_ == 0)
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
lean_dec(v_disch_2218_);
lean_dec(v_dsimpTk_2159_);
lean_dec(v_cfg_2142_);
lean_dec(v_x_2134_);
v___x_2221_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2221_);
lean_ctor_set(v___x_2222_, 1, v_a_2136_);
return v___x_2222_;
}
else
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2223_, 0, v_disch_2218_);
v_disch_2201_ = v___x_2223_;
v___y_2202_ = v_a_2135_;
v___y_2203_ = v_a_2136_;
goto v___jp_2200_;
}
}
}
else
{
lean_object* v___x_2224_; 
lean_dec(v___x_2213_);
v___x_2224_ = lean_box(0);
v_disch_2201_ = v___x_2224_;
v___y_2202_ = v_a_2135_;
v___y_2203_ = v_a_2136_;
goto v___jp_2200_;
}
v___jp_2160_:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2168_ = lean_mk_empty_array_with_capacity(v___x_2141_);
v___x_2169_ = lean_array_push(v___x_2168_, v_dsimpTk_2159_);
if (!lean_is_scalar(v_args_x3f_2164_))
{
lean_object* v_val_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
v_val_2171_ = lean_ctor_get(v_args_x3f_2164_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v_args_x3f_2164_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v_args_x3f_2164_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_val_2171_);
lean_dec(v_args_x3f_2164_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_val_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
v___y_2144_ = v___y_2167_;
v___y_2145_ = v___y_2166_;
v___y_2146_ = v_lbTk_x3f_2163_;
v___y_2147_ = v_rbTk_x3f_2165_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2161_;
v___y_2150_ = v___x_2169_;
v___y_2151_ = v___x_2176_;
goto v___jp_2143_;
}
}
}
else
{
lean_object* v___x_2170_; 
v___x_2170_ = lean_box(0);
v___y_2144_ = v___y_2167_;
v___y_2145_ = v___y_2166_;
v___y_2146_ = v_lbTk_x3f_2163_;
v___y_2147_ = v_rbTk_x3f_2165_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2161_;
v___y_2150_ = v___x_2169_;
v___y_2151_ = v___x_2170_;
goto v___jp_2143_;
}
}
v___jp_2180_:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; 
v___x_2186_ = lean_unsigned_to_nat(4u);
v___x_2187_ = l_Lean_Syntax_getArg(v_x_2134_, v___x_2186_);
lean_dec(v_x_2134_);
v___x_2188_ = l_Lean_Syntax_isNone(v___x_2187_);
if (v___x_2188_ == 0)
{
uint8_t v___x_2189_; 
lean_inc(v___x_2187_);
v___x_2189_ = l_Lean_Syntax_matchesNull(v___x_2187_, v___y_2181_);
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
lean_dec(v___x_2187_);
lean_dec(v_only_x3f_2183_);
lean_dec(v___y_2182_);
lean_dec(v_dsimpTk_2159_);
lean_dec(v_cfg_2142_);
v___x_2190_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2190_);
lean_ctor_set(v___x_2191_, 1, v___y_2185_);
return v___x_2191_;
}
else
{
lean_object* v_lbTk_x3f_2192_; lean_object* v___x_2193_; lean_object* v_rbTk_x3f_2194_; lean_object* v_args_x3f_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v_lbTk_x3f_2192_ = l_Lean_Syntax_getArg(v___x_2187_, v___x_2158_);
v___x_2193_ = l_Lean_Syntax_getArg(v___x_2187_, v___x_2141_);
v_rbTk_x3f_2194_ = l_Lean_Syntax_getArg(v___x_2187_, v___x_2179_);
lean_dec(v___x_2187_);
v_args_x3f_2195_ = l_Lean_Syntax_getArgs(v___x_2193_);
lean_dec(v___x_2193_);
v___x_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2196_, 0, v_lbTk_x3f_2192_);
v___x_2197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2197_, 0, v_args_x3f_2195_);
v___x_2198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2198_, 0, v_rbTk_x3f_2194_);
v___y_2161_ = v___y_2182_;
v___y_2162_ = v_only_x3f_2183_;
v_lbTk_x3f_2163_ = v___x_2196_;
v_args_x3f_2164_ = v___x_2197_;
v_rbTk_x3f_2165_ = v___x_2198_;
v___y_2166_ = v___y_2184_;
v___y_2167_ = v___y_2185_;
goto v___jp_2160_;
}
}
else
{
lean_object* v___x_2199_; 
lean_dec(v___x_2187_);
v___x_2199_ = lean_box(0);
v___y_2161_ = v___y_2182_;
v___y_2162_ = v_only_x3f_2183_;
v_lbTk_x3f_2163_ = v___x_2199_;
v_args_x3f_2164_ = v___x_2199_;
v_rbTk_x3f_2165_ = v___x_2199_;
v___y_2166_ = v___y_2184_;
v___y_2167_ = v___y_2185_;
goto v___jp_2160_;
}
}
v___jp_2200_:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2204_ = lean_unsigned_to_nat(3u);
v___x_2205_ = l_Lean_Syntax_getArg(v_x_2134_, v___x_2204_);
v___x_2206_ = l_Lean_Syntax_isNone(v___x_2205_);
if (v___x_2206_ == 0)
{
uint8_t v___x_2207_; 
lean_inc(v___x_2205_);
v___x_2207_ = l_Lean_Syntax_matchesNull(v___x_2205_, v___x_2141_);
if (v___x_2207_ == 0)
{
lean_object* v___x_2208_; lean_object* v___x_2209_; 
lean_dec(v___x_2205_);
lean_dec(v_disch_2201_);
lean_dec(v_dsimpTk_2159_);
lean_dec(v_cfg_2142_);
lean_dec(v_x_2134_);
v___x_2208_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2208_);
lean_ctor_set(v___x_2209_, 1, v___y_2203_);
return v___x_2209_;
}
else
{
lean_object* v_only_x3f_2210_; lean_object* v___x_2211_; 
v_only_x3f_2210_ = l_Lean_Syntax_getArg(v___x_2205_, v___x_2158_);
lean_dec(v___x_2205_);
v___x_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2211_, 0, v_only_x3f_2210_);
v___y_2181_ = v___x_2204_;
v___y_2182_ = v_disch_2201_;
v_only_x3f_2183_ = v___x_2211_;
v___y_2184_ = v___y_2202_;
v___y_2185_ = v___y_2203_;
goto v___jp_2180_;
}
}
else
{
lean_object* v___x_2212_; 
lean_dec(v___x_2205_);
v___x_2212_ = lean_box(0);
v___y_2181_ = v___x_2204_;
v___y_2182_ = v_disch_2201_;
v_only_x3f_2183_ = v___x_2212_;
v___y_2184_ = v___y_2202_;
v___y_2185_ = v___y_2203_;
goto v___jp_2180_;
}
}
}
v___jp_2143_:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2152_ = lean_box(0);
v___x_2153_ = l_Lean_Fmt_fmtSimpLike(v___y_2150_, v_cfg_2142_, v___y_2149_, v___y_2148_, v___y_2146_, v___y_2151_, v___y_2147_, v___x_2152_, v___y_2145_, v___y_2144_);
return v___x_2153_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimp___boxed(lean_object* v_x_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
lean_object* v_res_2228_; 
v_res_2228_ = l_Lean_Fmt_fmtConvDSimp(v_x_2225_, v_a_2226_, v_a_2227_);
lean_dec_ref(v_a_2226_);
return v_res_2228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1(){
_start:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2235_ = l_Lean_Fmt_fmtAttribute;
v___x_2236_ = ((lean_object*)(l_Lean_Fmt_fmtConvDSimp___closed__1));
v___x_2237_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___closed__1));
v___x_2238_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvDSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2235_, v___x_2236_, v___x_2237_, v___x_2238_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___boxed(lean_object* v_a_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1();
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimpTrace(lean_object* v_x_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_){
_start:
{
lean_object* v___x_2259_; uint8_t v___x_2260_; 
v___x_2259_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimpTrace___closed__1));
lean_inc(v_x_2256_);
v___x_2260_ = l_Lean_Syntax_isOfKind(v_x_2256_, v___x_2259_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; lean_object* v___x_2262_; 
lean_dec(v_x_2256_);
v___x_2261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
lean_ctor_set(v___x_2262_, 1, v_a_2258_);
return v___x_2262_;
}
else
{
lean_object* v___x_2263_; lean_object* v_cfg_2264_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v___x_2263_ = lean_unsigned_to_nat(1u);
v_cfg_2264_ = l_Lean_Syntax_getArg(v_x_2256_, v___x_2263_);
v___x_2276_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2264_);
v___x_2277_ = l_Lean_Syntax_isOfKind(v_cfg_2264_, v___x_2276_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v___x_2279_; 
lean_dec(v_cfg_2264_);
lean_dec(v_x_2256_);
v___x_2278_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
lean_ctor_set(v___x_2279_, 1, v_a_2258_);
return v___x_2279_;
}
else
{
lean_object* v___x_2280_; lean_object* v_tk_2281_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v_lbTk_x3f_2285_; lean_object* v_args_x3f_2286_; lean_object* v_rbTk_x3f_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___x_2301_; lean_object* v___y_2303_; lean_object* v_only_x3f_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v_disch_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2280_ = lean_unsigned_to_nat(0u);
v_tk_2281_ = l_Lean_Syntax_getArg(v_x_2256_, v___x_2280_);
v___x_2301_ = lean_unsigned_to_nat(2u);
v___x_2339_ = l_Lean_Syntax_getArg(v_x_2256_, v___x_2301_);
v___x_2340_ = l_Lean_Syntax_isNone(v___x_2339_);
if (v___x_2340_ == 0)
{
uint8_t v___x_2341_; 
lean_inc(v___x_2339_);
v___x_2341_ = l_Lean_Syntax_matchesNull(v___x_2339_, v___x_2263_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
lean_dec(v___x_2339_);
lean_dec(v_tk_2281_);
lean_dec(v_cfg_2264_);
lean_dec(v_x_2256_);
v___x_2342_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
lean_ctor_set(v___x_2343_, 1, v_a_2258_);
return v___x_2343_;
}
else
{
lean_object* v_disch_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
v_disch_2344_ = l_Lean_Syntax_getArg(v___x_2339_, v___x_2280_);
lean_dec(v___x_2339_);
v___x_2345_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimp___closed__3));
lean_inc(v_disch_2344_);
v___x_2346_ = l_Lean_Syntax_isOfKind(v_disch_2344_, v___x_2345_);
if (v___x_2346_ == 0)
{
lean_object* v___x_2347_; lean_object* v___x_2348_; 
lean_dec(v_disch_2344_);
lean_dec(v_tk_2281_);
lean_dec(v_cfg_2264_);
lean_dec(v_x_2256_);
v___x_2347_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2348_, 0, v___x_2347_);
lean_ctor_set(v___x_2348_, 1, v_a_2258_);
return v___x_2348_;
}
else
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2349_, 0, v_disch_2344_);
v_disch_2327_ = v___x_2349_;
v___y_2328_ = v_a_2257_;
v___y_2329_ = v_a_2258_;
goto v___jp_2326_;
}
}
}
else
{
lean_object* v___x_2350_; 
lean_dec(v___x_2339_);
v___x_2350_ = lean_box(0);
v_disch_2327_ = v___x_2350_;
v___y_2328_ = v_a_2257_;
v___y_2329_ = v_a_2258_;
goto v___jp_2326_;
}
v___jp_2282_:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2290_ = lean_mk_empty_array_with_capacity(v___x_2263_);
v___x_2291_ = lean_array_push(v___x_2290_, v_tk_2281_);
if (!lean_is_scalar(v_args_x3f_2286_))
{
lean_object* v_val_2293_; lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2300_; 
v_val_2293_ = lean_ctor_get(v_args_x3f_2286_, 0);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_args_x3f_2286_);
if (v_isSharedCheck_2300_ == 0)
{
v___x_2295_ = v_args_x3f_2286_;
v_isShared_2296_ = v_isSharedCheck_2300_;
goto v_resetjp_2294_;
}
else
{
lean_inc(v_val_2293_);
lean_dec(v_args_x3f_2286_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2300_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v___x_2298_; 
if (v_isShared_2296_ == 0)
{
v___x_2298_ = v___x_2295_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_val_2293_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
v___y_2266_ = v___y_2283_;
v___y_2267_ = v___y_2288_;
v___y_2268_ = v_lbTk_x3f_2285_;
v___y_2269_ = v___y_2289_;
v___y_2270_ = v___x_2291_;
v___y_2271_ = v_rbTk_x3f_2287_;
v___y_2272_ = v___y_2284_;
v___y_2273_ = v___x_2298_;
goto v___jp_2265_;
}
}
}
else
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_box(0);
v___y_2266_ = v___y_2283_;
v___y_2267_ = v___y_2288_;
v___y_2268_ = v_lbTk_x3f_2285_;
v___y_2269_ = v___y_2289_;
v___y_2270_ = v___x_2291_;
v___y_2271_ = v_rbTk_x3f_2287_;
v___y_2272_ = v___y_2284_;
v___y_2273_ = v___x_2292_;
goto v___jp_2265_;
}
}
v___jp_2302_:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2307_ = lean_unsigned_to_nat(4u);
v___x_2308_ = l_Lean_Syntax_getArg(v_x_2256_, v___x_2307_);
lean_dec(v_x_2256_);
v___x_2309_ = l_Lean_Syntax_isNone(v___x_2308_);
if (v___x_2309_ == 0)
{
uint8_t v___x_2310_; 
lean_inc(v___x_2308_);
v___x_2310_ = l_Lean_Syntax_matchesNull(v___x_2308_, v___x_2263_);
if (v___x_2310_ == 0)
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_dec(v___x_2308_);
lean_dec(v_only_x3f_2304_);
lean_dec(v___y_2303_);
lean_dec(v_tk_2281_);
lean_dec(v_cfg_2264_);
v___x_2311_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
lean_ctor_set(v___x_2312_, 1, v___y_2306_);
return v___x_2312_;
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; uint8_t v___x_2315_; 
v___x_2313_ = l_Lean_Syntax_getArg(v___x_2308_, v___x_2280_);
lean_dec(v___x_2308_);
v___x_2314_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimpTrace___closed__3));
lean_inc(v___x_2313_);
v___x_2315_ = l_Lean_Syntax_isOfKind(v___x_2313_, v___x_2314_);
if (v___x_2315_ == 0)
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
lean_dec(v___x_2313_);
lean_dec(v_only_x3f_2304_);
lean_dec(v___y_2303_);
lean_dec(v_tk_2281_);
lean_dec(v_cfg_2264_);
v___x_2316_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
lean_ctor_set(v___x_2317_, 1, v___y_2306_);
return v___x_2317_;
}
else
{
lean_object* v_lbTk_x3f_2318_; lean_object* v___x_2319_; lean_object* v_rbTk_x3f_2320_; lean_object* v_args_x3f_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v_lbTk_x3f_2318_ = l_Lean_Syntax_getArg(v___x_2313_, v___x_2280_);
v___x_2319_ = l_Lean_Syntax_getArg(v___x_2313_, v___x_2263_);
v_rbTk_x3f_2320_ = l_Lean_Syntax_getArg(v___x_2313_, v___x_2301_);
lean_dec(v___x_2313_);
v_args_x3f_2321_ = l_Lean_Syntax_getArgs(v___x_2319_);
lean_dec(v___x_2319_);
v___x_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2322_, 0, v_lbTk_x3f_2318_);
v___x_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2323_, 0, v_args_x3f_2321_);
v___x_2324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2324_, 0, v_rbTk_x3f_2320_);
v___y_2283_ = v_only_x3f_2304_;
v___y_2284_ = v___y_2303_;
v_lbTk_x3f_2285_ = v___x_2322_;
v_args_x3f_2286_ = v___x_2323_;
v_rbTk_x3f_2287_ = v___x_2324_;
v___y_2288_ = v___y_2305_;
v___y_2289_ = v___y_2306_;
goto v___jp_2282_;
}
}
}
else
{
lean_object* v___x_2325_; 
lean_dec(v___x_2308_);
v___x_2325_ = lean_box(0);
v___y_2283_ = v_only_x3f_2304_;
v___y_2284_ = v___y_2303_;
v_lbTk_x3f_2285_ = v___x_2325_;
v_args_x3f_2286_ = v___x_2325_;
v_rbTk_x3f_2287_ = v___x_2325_;
v___y_2288_ = v___y_2305_;
v___y_2289_ = v___y_2306_;
goto v___jp_2282_;
}
}
v___jp_2326_:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; 
v___x_2330_ = lean_unsigned_to_nat(3u);
v___x_2331_ = l_Lean_Syntax_getArg(v_x_2256_, v___x_2330_);
v___x_2332_ = l_Lean_Syntax_isNone(v___x_2331_);
if (v___x_2332_ == 0)
{
uint8_t v___x_2333_; 
lean_inc(v___x_2331_);
v___x_2333_ = l_Lean_Syntax_matchesNull(v___x_2331_, v___x_2263_);
if (v___x_2333_ == 0)
{
lean_object* v___x_2334_; lean_object* v___x_2335_; 
lean_dec(v___x_2331_);
lean_dec(v_disch_2327_);
lean_dec(v_tk_2281_);
lean_dec(v_cfg_2264_);
lean_dec(v_x_2256_);
v___x_2334_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2334_);
lean_ctor_set(v___x_2335_, 1, v___y_2329_);
return v___x_2335_;
}
else
{
lean_object* v_only_x3f_2336_; lean_object* v___x_2337_; 
v_only_x3f_2336_ = l_Lean_Syntax_getArg(v___x_2331_, v___x_2280_);
lean_dec(v___x_2331_);
v___x_2337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2337_, 0, v_only_x3f_2336_);
v___y_2303_ = v_disch_2327_;
v_only_x3f_2304_ = v___x_2337_;
v___y_2305_ = v___y_2328_;
v___y_2306_ = v___y_2329_;
goto v___jp_2302_;
}
}
else
{
lean_object* v___x_2338_; 
lean_dec(v___x_2331_);
v___x_2338_ = lean_box(0);
v___y_2303_ = v_disch_2327_;
v_only_x3f_2304_ = v___x_2338_;
v___y_2305_ = v___y_2328_;
v___y_2306_ = v___y_2329_;
goto v___jp_2302_;
}
}
}
v___jp_2265_:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2274_ = lean_box(0);
v___x_2275_ = l_Lean_Fmt_fmtSimpLike(v___y_2270_, v_cfg_2264_, v___y_2272_, v___y_2266_, v___y_2268_, v___y_2273_, v___y_2271_, v___x_2274_, v___y_2267_, v___y_2269_);
return v___x_2275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvSimpTrace___boxed(lean_object* v_x_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Lean_Fmt_fmtConvSimpTrace(v_x_2351_, v_a_2352_, v_a_2353_);
lean_dec_ref(v_a_2352_);
return v_res_2354_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1(){
_start:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2361_ = l_Lean_Fmt_fmtAttribute;
v___x_2362_ = ((lean_object*)(l_Lean_Fmt_fmtConvSimpTrace___closed__1));
v___x_2363_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___closed__1));
v___x_2364_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvSimpTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2361_, v___x_2362_, v___x_2363_, v___x_2364_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___boxed(lean_object* v_a_2367_){
_start:
{
lean_object* v_res_2368_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1();
v_res_2368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2368_, 0, _res.v0);
}
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimpTrace(lean_object* v_x_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_){
_start:
{
lean_object* v___x_2385_; uint8_t v___x_2386_; 
v___x_2385_ = ((lean_object*)(l_Lean_Fmt_fmtConvDSimpTrace___closed__1));
lean_inc(v_x_2382_);
v___x_2386_ = l_Lean_Syntax_isOfKind(v_x_2382_, v___x_2385_);
if (v___x_2386_ == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
lean_dec(v_x_2382_);
v___x_2387_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2387_);
lean_ctor_set(v___x_2388_, 1, v_a_2384_);
return v___x_2388_;
}
else
{
lean_object* v___x_2389_; lean_object* v_cfg_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2389_ = lean_unsigned_to_nat(1u);
v_cfg_2390_ = l_Lean_Syntax_getArg(v_x_2382_, v___x_2389_);
v___x_2391_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2390_);
v___x_2392_ = l_Lean_Syntax_isOfKind(v_cfg_2390_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
lean_dec(v_cfg_2390_);
lean_dec(v_x_2382_);
v___x_2393_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2393_);
lean_ctor_set(v___x_2394_, 1, v_a_2384_);
return v___x_2394_;
}
else
{
lean_object* v___x_2395_; lean_object* v_tk_2396_; lean_object* v___y_2398_; lean_object* v_lbTk_x3f_2399_; lean_object* v_args_x3f_2400_; lean_object* v_rbTk_x3f_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___x_2417_; lean_object* v_only_x3f_2419_; lean_object* v___y_2420_; lean_object* v___y_2421_; lean_object* v___x_2441_; uint8_t v___x_2442_; 
v___x_2395_ = lean_unsigned_to_nat(0u);
v_tk_2396_ = l_Lean_Syntax_getArg(v_x_2382_, v___x_2395_);
v___x_2417_ = lean_unsigned_to_nat(2u);
v___x_2441_ = l_Lean_Syntax_getArg(v_x_2382_, v___x_2417_);
v___x_2442_ = l_Lean_Syntax_isNone(v___x_2441_);
if (v___x_2442_ == 0)
{
uint8_t v___x_2443_; 
lean_inc(v___x_2441_);
v___x_2443_ = l_Lean_Syntax_matchesNull(v___x_2441_, v___x_2389_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
lean_dec(v___x_2441_);
lean_dec(v_tk_2396_);
lean_dec(v_cfg_2390_);
lean_dec(v_x_2382_);
v___x_2444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2444_);
lean_ctor_set(v___x_2445_, 1, v_a_2384_);
return v___x_2445_;
}
else
{
lean_object* v_only_x3f_2446_; lean_object* v___x_2447_; 
v_only_x3f_2446_ = l_Lean_Syntax_getArg(v___x_2441_, v___x_2395_);
lean_dec(v___x_2441_);
v___x_2447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2447_, 0, v_only_x3f_2446_);
v_only_x3f_2419_ = v___x_2447_;
v___y_2420_ = v_a_2383_;
v___y_2421_ = v_a_2384_;
goto v___jp_2418_;
}
}
else
{
lean_object* v___x_2448_; 
lean_dec(v___x_2441_);
v___x_2448_ = lean_box(0);
v_only_x3f_2419_ = v___x_2448_;
v___y_2420_ = v_a_2383_;
v___y_2421_ = v_a_2384_;
goto v___jp_2418_;
}
v___jp_2397_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2404_ = lean_mk_empty_array_with_capacity(v___x_2389_);
v___x_2405_ = lean_array_push(v___x_2404_, v_tk_2396_);
v___x_2406_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_2400_))
{
lean_object* v_val_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2416_; 
v_val_2408_ = lean_ctor_get(v_args_x3f_2400_, 0);
v_isSharedCheck_2416_ = !lean_is_exclusive(v_args_x3f_2400_);
if (v_isSharedCheck_2416_ == 0)
{
v___x_2410_ = v_args_x3f_2400_;
v_isShared_2411_ = v_isSharedCheck_2416_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_val_2408_);
lean_dec(v_args_x3f_2400_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2416_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v___x_2413_; 
if (v_isShared_2411_ == 0)
{
v___x_2413_ = v___x_2410_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v_val_2408_);
v___x_2413_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
lean_object* v___x_2414_; 
v___x_2414_ = l_Lean_Fmt_fmtSimpLike(v___x_2405_, v_cfg_2390_, v___x_2406_, v___y_2398_, v_lbTk_x3f_2399_, v___x_2413_, v_rbTk_x3f_2401_, v___x_2406_, v___y_2402_, v___y_2403_);
return v___x_2414_;
}
}
}
else
{
lean_object* v___x_2407_; 
v___x_2407_ = l_Lean_Fmt_fmtSimpLike(v___x_2405_, v_cfg_2390_, v___x_2406_, v___y_2398_, v_lbTk_x3f_2399_, v___x_2406_, v_rbTk_x3f_2401_, v___x_2406_, v___y_2402_, v___y_2403_);
return v___x_2407_;
}
}
v___jp_2418_:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; uint8_t v___x_2424_; 
v___x_2422_ = lean_unsigned_to_nat(3u);
v___x_2423_ = l_Lean_Syntax_getArg(v_x_2382_, v___x_2422_);
lean_dec(v_x_2382_);
v___x_2424_ = l_Lean_Syntax_isNone(v___x_2423_);
if (v___x_2424_ == 0)
{
uint8_t v___x_2425_; 
lean_inc(v___x_2423_);
v___x_2425_ = l_Lean_Syntax_matchesNull(v___x_2423_, v___x_2389_);
if (v___x_2425_ == 0)
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
lean_dec(v___x_2423_);
lean_dec(v_only_x3f_2419_);
lean_dec(v_tk_2396_);
lean_dec(v_cfg_2390_);
v___x_2426_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
lean_ctor_set(v___x_2427_, 1, v___y_2421_);
return v___x_2427_;
}
else
{
lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
v___x_2428_ = l_Lean_Syntax_getArg(v___x_2423_, v___x_2395_);
lean_dec(v___x_2423_);
v___x_2429_ = ((lean_object*)(l_Lean_Fmt_fmtConvDSimpTrace___closed__3));
lean_inc(v___x_2428_);
v___x_2430_ = l_Lean_Syntax_isOfKind(v___x_2428_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
lean_dec(v___x_2428_);
lean_dec(v_only_x3f_2419_);
lean_dec(v_tk_2396_);
lean_dec(v_cfg_2390_);
v___x_2431_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
lean_ctor_set(v___x_2432_, 1, v___y_2421_);
return v___x_2432_;
}
else
{
lean_object* v_lbTk_x3f_2433_; lean_object* v___x_2434_; lean_object* v_rbTk_x3f_2435_; lean_object* v_args_x3f_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v_lbTk_x3f_2433_ = l_Lean_Syntax_getArg(v___x_2428_, v___x_2395_);
v___x_2434_ = l_Lean_Syntax_getArg(v___x_2428_, v___x_2389_);
v_rbTk_x3f_2435_ = l_Lean_Syntax_getArg(v___x_2428_, v___x_2417_);
lean_dec(v___x_2428_);
v_args_x3f_2436_ = l_Lean_Syntax_getArgs(v___x_2434_);
lean_dec(v___x_2434_);
v___x_2437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2437_, 0, v_lbTk_x3f_2433_);
v___x_2438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2438_, 0, v_args_x3f_2436_);
v___x_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2439_, 0, v_rbTk_x3f_2435_);
v___y_2398_ = v_only_x3f_2419_;
v_lbTk_x3f_2399_ = v___x_2437_;
v_args_x3f_2400_ = v___x_2438_;
v_rbTk_x3f_2401_ = v___x_2439_;
v___y_2402_ = v___y_2420_;
v___y_2403_ = v___y_2421_;
goto v___jp_2397_;
}
}
}
else
{
lean_object* v___x_2440_; 
lean_dec(v___x_2423_);
v___x_2440_ = lean_box(0);
v___y_2398_ = v_only_x3f_2419_;
v_lbTk_x3f_2399_ = v___x_2440_;
v_args_x3f_2400_ = v___x_2440_;
v_rbTk_x3f_2401_ = v___x_2440_;
v___y_2402_ = v___y_2420_;
v___y_2403_ = v___y_2421_;
goto v___jp_2397_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvDSimpTrace___boxed(lean_object* v_x_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_){
_start:
{
lean_object* v_res_2452_; 
v_res_2452_ = l_Lean_Fmt_fmtConvDSimpTrace(v_x_2449_, v_a_2450_, v_a_2451_);
lean_dec_ref(v_a_2450_);
return v_res_2452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1(){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2459_ = l_Lean_Fmt_fmtAttribute;
v___x_2460_ = ((lean_object*)(l_Lean_Fmt_fmtConvDSimpTrace___closed__1));
v___x_2461_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___closed__1));
v___x_2462_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvDSimpTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2459_, v___x_2460_, v___x_2461_, v___x_2462_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___boxed(lean_object* v_a_2465_){
_start:
{
lean_object* v_res_2466_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1();
v_res_2466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2466_, 0, _res.v0);
}
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvPattern(lean_object* v_x_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_){
_start:
{
lean_object* v___x_2477_; uint8_t v___x_2478_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; 
v___x_2477_ = ((lean_object*)(l_Lean_Fmt_fmtConvPattern___closed__1));
lean_inc(v_x_2474_);
v___x_2478_ = l_Lean_Syntax_isOfKind(v_x_2474_, v___x_2477_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
lean_dec(v_x_2474_);
v___x_2508_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
lean_ctor_set(v___x_2509_, 1, v_a_2476_);
return v___x_2509_;
}
else
{
lean_object* v___x_2510_; lean_object* v_patternTk_2511_; lean_object* v_occs_x3f_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___x_2530_; lean_object* v___x_2531_; uint8_t v___x_2532_; 
v___x_2510_ = lean_unsigned_to_nat(0u);
v_patternTk_2511_ = l_Lean_Syntax_getArg(v_x_2474_, v___x_2510_);
v___x_2530_ = lean_unsigned_to_nat(1u);
v___x_2531_ = l_Lean_Syntax_getArg(v_x_2474_, v___x_2530_);
v___x_2532_ = l_Lean_Syntax_isNone(v___x_2531_);
if (v___x_2532_ == 0)
{
uint8_t v___x_2533_; 
lean_inc(v___x_2531_);
v___x_2533_ = l_Lean_Syntax_matchesNull(v___x_2531_, v___x_2530_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
lean_dec(v___x_2531_);
lean_dec(v_patternTk_2511_);
lean_dec(v_x_2474_);
v___x_2534_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
lean_ctor_set(v___x_2535_, 1, v_a_2476_);
return v___x_2535_;
}
else
{
lean_object* v_occs_x3f_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v_occs_x3f_2536_ = l_Lean_Syntax_getArg(v___x_2531_, v___x_2510_);
lean_dec(v___x_2531_);
v___x_2537_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccs___closed__1));
lean_inc(v_occs_x3f_2536_);
v___x_2538_ = l_Lean_Syntax_isOfKind(v_occs_x3f_2536_, v___x_2537_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
lean_dec(v_occs_x3f_2536_);
lean_dec(v_patternTk_2511_);
lean_dec(v_x_2474_);
v___x_2539_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2539_);
lean_ctor_set(v___x_2540_, 1, v_a_2476_);
return v___x_2540_;
}
else
{
lean_object* v___x_2541_; 
v___x_2541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2541_, 0, v_occs_x3f_2536_);
v_occs_x3f_2513_ = v___x_2541_;
v___y_2514_ = v_a_2475_;
v___y_2515_ = v_a_2476_;
goto v___jp_2512_;
}
}
}
else
{
lean_object* v___x_2542_; 
lean_dec(v___x_2531_);
v___x_2542_ = lean_box(0);
v_occs_x3f_2513_ = v___x_2542_;
v___y_2514_ = v_a_2475_;
v___y_2515_ = v_a_2476_;
goto v___jp_2512_;
}
v___jp_2512_:
{
lean_object* v___x_2516_; 
v___x_2516_ = l_Lean_Fmt_fmt(v_patternTk_2511_, v___y_2514_, v___y_2515_);
if (lean_ptr_tag(v___x_2516_) == 0)
{
lean_object* v_a_2517_; lean_object* v_a_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v_a_2517_ = lean_ctor_get(v___x_2516_, 0);
lean_inc(v_a_2517_);
v_a_2518_ = lean_ctor_get(v___x_2516_, 1);
lean_inc(v_a_2518_);
lean_dec_ref_known(v___x_2516_, 2);
v___x_2519_ = lean_unsigned_to_nat(2u);
v___x_2520_ = l_Lean_Syntax_getArg(v_x_2474_, v___x_2519_);
lean_dec(v_x_2474_);
if (!lean_is_scalar(v_occs_x3f_2513_))
{
lean_object* v_val_2522_; lean_object* v___x_2524_; uint8_t v_isShared_2525_; uint8_t v_isSharedCheck_2529_; 
v_val_2522_ = lean_ctor_get(v_occs_x3f_2513_, 0);
v_isSharedCheck_2529_ = !lean_is_exclusive(v_occs_x3f_2513_);
if (v_isSharedCheck_2529_ == 0)
{
v___x_2524_ = v_occs_x3f_2513_;
v_isShared_2525_ = v_isSharedCheck_2529_;
goto v_resetjp_2523_;
}
else
{
lean_inc(v_val_2522_);
lean_dec(v_occs_x3f_2513_);
v___x_2524_ = lean_box(0);
v_isShared_2525_ = v_isSharedCheck_2529_;
goto v_resetjp_2523_;
}
v_resetjp_2523_:
{
lean_object* v___x_2527_; 
if (v_isShared_2525_ == 0)
{
v___x_2527_ = v___x_2524_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v_val_2522_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
v___y_2480_ = v___x_2520_;
v___y_2481_ = v___x_2519_;
v___y_2482_ = v_a_2518_;
v___y_2483_ = v___y_2514_;
v___y_2484_ = v_a_2517_;
v___y_2485_ = v___x_2527_;
goto v___jp_2479_;
}
}
}
else
{
lean_object* v___x_2521_; 
v___x_2521_ = lean_box(0);
v___y_2480_ = v___x_2520_;
v___y_2481_ = v___x_2519_;
v___y_2482_ = v_a_2518_;
v___y_2483_ = v___y_2514_;
v___y_2484_ = v_a_2517_;
v___y_2485_ = v___x_2521_;
goto v___jp_2479_;
}
}
else
{
lean_dec(v_occs_x3f_2513_);
lean_dec(v_x_2474_);
return v___x_2516_;
}
}
}
v___jp_2479_:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Lean_Fmt_fmt_x3f(v___y_2485_, v___y_2483_, v___y_2482_);
if (lean_ptr_tag(v___x_2486_) == 0)
{
lean_object* v_a_2487_; lean_object* v_a_2488_; uint8_t v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; 
v_a_2487_ = lean_ctor_get(v___x_2486_, 0);
lean_inc(v_a_2487_);
v_a_2488_ = lean_ctor_get(v___x_2486_, 1);
lean_inc(v_a_2488_);
lean_dec_ref_known(v___x_2486_, 2);
v___x_2489_ = 0;
v___x_2490_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2490_, 0, v___x_2478_);
lean_ctor_set_uint8(v___x_2490_, 1, v___x_2489_);
lean_ctor_set_uint8(v___x_2490_, 2, v___x_2489_);
lean_ctor_set_uint8(v___x_2490_, 3, v___x_2489_);
v___x_2491_ = l_Lean_Fmt_fmt(v___y_2480_, v___y_2483_, v_a_2488_);
if (lean_ptr_tag(v___x_2491_) == 0)
{
lean_object* v_a_2492_; lean_object* v_a_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2507_; 
v_a_2492_ = lean_ctor_get(v___x_2491_, 0);
v_a_2493_ = lean_ctor_get(v___x_2491_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2491_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2495_ = v___x_2491_;
v_isShared_2496_ = v_isSharedCheck_2507_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_a_2493_);
lean_inc(v_a_2492_);
lean_dec(v___x_2491_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2507_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2505_; 
v___x_2497_ = lean_mk_empty_array_with_capacity(v___y_2481_);
lean_inc_ref(v___x_2497_);
v___x_2498_ = lean_array_push(v___x_2497_, v___y_2484_);
v___x_2499_ = lean_array_push(v___x_2498_, v_a_2487_);
lean_inc_ref(v___x_2490_);
v___x_2500_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2499_, v___x_2490_);
v___x_2501_ = lean_array_push(v___x_2497_, v___x_2500_);
v___x_2502_ = lean_array_push(v___x_2501_, v_a_2492_);
v___x_2503_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2502_, v___x_2490_);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 0, v___x_2503_);
v___x_2505_ = v___x_2495_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_a_2493_);
v___x_2505_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
return v___x_2505_;
}
}
}
else
{
lean_dec_ref_known(v___x_2490_, 0);
lean_dec(v_a_2487_);
lean_dec_ref(v___y_2484_);
return v___x_2491_;
}
}
else
{
lean_dec_ref(v___y_2484_);
lean_dec(v___y_2480_);
return v___x_2486_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvPattern___boxed(lean_object* v_x_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l_Lean_Fmt_fmtConvPattern(v_x_2543_, v_a_2544_, v_a_2545_);
lean_dec_ref(v_a_2544_);
return v_res_2546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1(){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2553_ = l_Lean_Fmt_fmtAttribute;
v___x_2554_ = ((lean_object*)(l_Lean_Fmt_fmtConvPattern___closed__1));
v___x_2555_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___closed__1));
v___x_2556_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2553_, v___x_2554_, v___x_2555_, v___x_2556_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___boxed(lean_object* v_a_2559_){
_start:
{
lean_object* v_res_2560_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1();
v_res_2560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2560_, 0, _res.v0);
}
return v_res_2560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExtractLets(lean_object* v_x_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_){
_start:
{
lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2571_ = ((lean_object*)(l_Lean_Fmt_fmtConvExtractLets___closed__1));
lean_inc(v_x_2568_);
v___x_2572_ = l_Lean_Syntax_isOfKind(v_x_2568_, v___x_2571_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
lean_dec(v_x_2568_);
v___x_2573_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2573_);
lean_ctor_set(v___x_2574_, 1, v_a_2570_);
return v___x_2574_;
}
else
{
lean_object* v___x_2575_; lean_object* v_cfg_2576_; lean_object* v___x_2577_; uint8_t v___x_2578_; 
v___x_2575_ = lean_unsigned_to_nat(1u);
v_cfg_2576_ = l_Lean_Syntax_getArg(v_x_2568_, v___x_2575_);
v___x_2577_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2576_);
v___x_2578_ = l_Lean_Syntax_isOfKind(v_cfg_2576_, v___x_2577_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
lean_dec(v_cfg_2576_);
lean_dec(v_x_2568_);
v___x_2579_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2579_);
lean_ctor_set(v___x_2580_, 1, v_a_2570_);
return v___x_2580_;
}
else
{
lean_object* v___x_2581_; lean_object* v_tk_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v_args_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v___x_2581_ = lean_unsigned_to_nat(0u);
v_tk_2582_ = l_Lean_Syntax_getArg(v_x_2568_, v___x_2581_);
v___x_2583_ = lean_unsigned_to_nat(2u);
v___x_2584_ = l_Lean_Syntax_getArg(v_x_2568_, v___x_2583_);
lean_dec(v_x_2568_);
v_args_2585_ = l_Lean_Syntax_getArgs(v___x_2584_);
lean_dec(v___x_2584_);
v___x_2586_ = lean_box(0);
v___x_2587_ = l_Lean_Fmt_fmtExtractLetsLike___redArg(v_tk_2582_, v_cfg_2576_, v_args_2585_, v___x_2586_, v_a_2569_, v_a_2570_);
return v___x_2587_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvExtractLets___boxed(lean_object* v_x_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l_Lean_Fmt_fmtConvExtractLets(v_x_2588_, v_a_2589_, v_a_2590_);
lean_dec_ref(v_a_2589_);
return v_res_2591_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1(){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2598_ = l_Lean_Fmt_fmtAttribute;
v___x_2599_ = ((lean_object*)(l_Lean_Fmt_fmtConvExtractLets___closed__1));
v___x_2600_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___closed__1));
v___x_2601_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvExtractLets___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2598_, v___x_2599_, v___x_2600_, v___x_2601_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___boxed(lean_object* v_a_2604_){
_start:
{
lean_object* v_res_2605_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1();
v_res_2605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2605_, 0, _res.v0);
}
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvLiftLets(lean_object* v_x_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_){
_start:
{
lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2616_ = ((lean_object*)(l_Lean_Fmt_fmtConvLiftLets___closed__1));
lean_inc(v_x_2613_);
v___x_2617_ = l_Lean_Syntax_isOfKind(v_x_2613_, v___x_2616_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
lean_dec(v_x_2613_);
v___x_2618_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2618_);
lean_ctor_set(v___x_2619_, 1, v_a_2615_);
return v___x_2619_;
}
else
{
lean_object* v___x_2620_; lean_object* v_cfg_2621_; lean_object* v___x_2622_; uint8_t v___x_2623_; 
v___x_2620_ = lean_unsigned_to_nat(1u);
v_cfg_2621_ = l_Lean_Syntax_getArg(v_x_2613_, v___x_2620_);
v___x_2622_ = ((lean_object*)(l_Lean_Fmt_fmtConvRw___closed__3));
lean_inc(v_cfg_2621_);
v___x_2623_ = l_Lean_Syntax_isOfKind(v_cfg_2621_, v___x_2622_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
lean_dec(v_cfg_2621_);
lean_dec(v_x_2613_);
v___x_2624_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2624_);
lean_ctor_set(v___x_2625_, 1, v_a_2615_);
return v___x_2625_;
}
else
{
lean_object* v___x_2626_; lean_object* v_tk_2627_; lean_object* v___x_2628_; 
v___x_2626_ = lean_unsigned_to_nat(0u);
v_tk_2627_ = l_Lean_Syntax_getArg(v_x_2613_, v___x_2626_);
lean_dec(v_x_2613_);
v___x_2628_ = l_Lean_Fmt_fmtLiftLetsLike(v_tk_2627_, v_cfg_2621_, v_a_2614_, v_a_2615_);
return v___x_2628_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvLiftLets___boxed(lean_object* v_x_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_){
_start:
{
lean_object* v_res_2632_; 
v_res_2632_ = l_Lean_Fmt_fmtConvLiftLets(v_x_2629_, v_a_2630_, v_a_2631_);
lean_dec_ref(v_a_2630_);
return v_res_2632_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1(){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; 
v___x_2639_ = l_Lean_Fmt_fmtAttribute;
v___x_2640_ = ((lean_object*)(l_Lean_Fmt_fmtConvLiftLets___closed__1));
v___x_2641_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___closed__1));
v___x_2642_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvLiftLets___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2639_, v___x_2640_, v___x_2641_, v___x_2642_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___boxed(lean_object* v_a_2645_){
_start:
{
lean_object* v_res_2646_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1();
v_res_2646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2646_, 0, _res.v0);
}
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterPattern(lean_object* v_x_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_){
_start:
{
lean_object* v___x_2657_; uint8_t v___x_2658_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; 
v___x_2657_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterPattern___closed__1));
lean_inc(v_x_2654_);
v___x_2658_ = l_Lean_Syntax_isOfKind(v_x_2654_, v___x_2657_);
if (v___x_2658_ == 0)
{
lean_object* v___x_2688_; lean_object* v___x_2689_; 
lean_dec(v_x_2654_);
v___x_2688_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2688_);
lean_ctor_set(v___x_2689_, 1, v_a_2656_);
return v___x_2689_;
}
else
{
lean_object* v___x_2690_; lean_object* v_inTk_2691_; lean_object* v_occs_x3f_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v___x_2712_; 
v___x_2690_ = lean_unsigned_to_nat(0u);
v_inTk_2691_ = l_Lean_Syntax_getArg(v_x_2654_, v___x_2690_);
v___x_2710_ = lean_unsigned_to_nat(1u);
v___x_2711_ = l_Lean_Syntax_getArg(v_x_2654_, v___x_2710_);
v___x_2712_ = l_Lean_Syntax_isNone(v___x_2711_);
if (v___x_2712_ == 0)
{
uint8_t v___x_2713_; 
lean_inc(v___x_2711_);
v___x_2713_ = l_Lean_Syntax_matchesNull(v___x_2711_, v___x_2710_);
if (v___x_2713_ == 0)
{
lean_object* v___x_2714_; lean_object* v___x_2715_; 
lean_dec(v___x_2711_);
lean_dec(v_inTk_2691_);
lean_dec(v_x_2654_);
v___x_2714_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2715_, 0, v___x_2714_);
lean_ctor_set(v___x_2715_, 1, v_a_2656_);
return v___x_2715_;
}
else
{
lean_object* v_occs_x3f_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v_occs_x3f_2716_ = l_Lean_Syntax_getArg(v___x_2711_, v___x_2690_);
lean_dec(v___x_2711_);
v___x_2717_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccs___closed__1));
lean_inc(v_occs_x3f_2716_);
v___x_2718_ = l_Lean_Syntax_isOfKind(v_occs_x3f_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_object* v___x_2719_; lean_object* v___x_2720_; 
lean_dec(v_occs_x3f_2716_);
lean_dec(v_inTk_2691_);
lean_dec(v_x_2654_);
v___x_2719_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2720_, 0, v___x_2719_);
lean_ctor_set(v___x_2720_, 1, v_a_2656_);
return v___x_2720_;
}
else
{
lean_object* v___x_2721_; 
v___x_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2721_, 0, v_occs_x3f_2716_);
v_occs_x3f_2693_ = v___x_2721_;
v___y_2694_ = v_a_2655_;
v___y_2695_ = v_a_2656_;
goto v___jp_2692_;
}
}
}
else
{
lean_object* v___x_2722_; 
lean_dec(v___x_2711_);
v___x_2722_ = lean_box(0);
v_occs_x3f_2693_ = v___x_2722_;
v___y_2694_ = v_a_2655_;
v___y_2695_ = v_a_2656_;
goto v___jp_2692_;
}
v___jp_2692_:
{
lean_object* v___x_2696_; 
v___x_2696_ = l_Lean_Fmt_fmt(v_inTk_2691_, v___y_2694_, v___y_2695_);
if (lean_ptr_tag(v___x_2696_) == 0)
{
lean_object* v_a_2697_; lean_object* v_a_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; 
v_a_2697_ = lean_ctor_get(v___x_2696_, 0);
lean_inc(v_a_2697_);
v_a_2698_ = lean_ctor_get(v___x_2696_, 1);
lean_inc(v_a_2698_);
lean_dec_ref_known(v___x_2696_, 2);
v___x_2699_ = lean_unsigned_to_nat(2u);
v___x_2700_ = l_Lean_Syntax_getArg(v_x_2654_, v___x_2699_);
lean_dec(v_x_2654_);
if (!lean_is_scalar(v_occs_x3f_2693_))
{
lean_object* v_val_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2709_; 
v_val_2702_ = lean_ctor_get(v_occs_x3f_2693_, 0);
v_isSharedCheck_2709_ = !lean_is_exclusive(v_occs_x3f_2693_);
if (v_isSharedCheck_2709_ == 0)
{
v___x_2704_ = v_occs_x3f_2693_;
v_isShared_2705_ = v_isSharedCheck_2709_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_val_2702_);
lean_dec(v_occs_x3f_2693_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2709_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2707_; 
if (v_isShared_2705_ == 0)
{
v___x_2707_ = v___x_2704_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v_val_2702_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
v___y_2660_ = v___x_2700_;
v___y_2661_ = v___y_2694_;
v___y_2662_ = v_a_2698_;
v___y_2663_ = v_a_2697_;
v___y_2664_ = v___x_2699_;
v___y_2665_ = v___x_2707_;
goto v___jp_2659_;
}
}
}
else
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_box(0);
v___y_2660_ = v___x_2700_;
v___y_2661_ = v___y_2694_;
v___y_2662_ = v_a_2698_;
v___y_2663_ = v_a_2697_;
v___y_2664_ = v___x_2699_;
v___y_2665_ = v___x_2701_;
goto v___jp_2659_;
}
}
else
{
lean_dec(v_occs_x3f_2693_);
lean_dec(v_x_2654_);
return v___x_2696_;
}
}
}
v___jp_2659_:
{
lean_object* v___x_2666_; 
v___x_2666_ = l_Lean_Fmt_fmt_x3f(v___y_2665_, v___y_2661_, v___y_2662_);
if (lean_ptr_tag(v___x_2666_) == 0)
{
lean_object* v_a_2667_; lean_object* v_a_2668_; uint8_t v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
v_a_2667_ = lean_ctor_get(v___x_2666_, 0);
lean_inc(v_a_2667_);
v_a_2668_ = lean_ctor_get(v___x_2666_, 1);
lean_inc(v_a_2668_);
lean_dec_ref_known(v___x_2666_, 2);
v___x_2669_ = 0;
v___x_2670_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2670_, 0, v___x_2658_);
lean_ctor_set_uint8(v___x_2670_, 1, v___x_2669_);
lean_ctor_set_uint8(v___x_2670_, 2, v___x_2669_);
lean_ctor_set_uint8(v___x_2670_, 3, v___x_2669_);
v___x_2671_ = l_Lean_Fmt_fmt(v___y_2660_, v___y_2661_, v_a_2668_);
if (lean_ptr_tag(v___x_2671_) == 0)
{
lean_object* v_a_2672_; lean_object* v_a_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2687_; 
v_a_2672_ = lean_ctor_get(v___x_2671_, 0);
v_a_2673_ = lean_ctor_get(v___x_2671_, 1);
v_isSharedCheck_2687_ = !lean_is_exclusive(v___x_2671_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2675_ = v___x_2671_;
v_isShared_2676_ = v_isSharedCheck_2687_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_a_2673_);
lean_inc(v_a_2672_);
lean_dec(v___x_2671_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2687_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2685_; 
v___x_2677_ = lean_mk_empty_array_with_capacity(v___y_2664_);
lean_inc_ref(v___x_2677_);
v___x_2678_ = lean_array_push(v___x_2677_, v___y_2663_);
v___x_2679_ = lean_array_push(v___x_2678_, v_a_2667_);
lean_inc_ref(v___x_2670_);
v___x_2680_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2679_, v___x_2670_);
v___x_2681_ = lean_array_push(v___x_2677_, v___x_2680_);
v___x_2682_ = lean_array_push(v___x_2681_, v_a_2672_);
v___x_2683_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2682_, v___x_2670_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 0, v___x_2683_);
v___x_2685_ = v___x_2675_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___x_2683_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v_a_2673_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
}
else
{
lean_dec_ref_known(v___x_2670_, 0);
lean_dec(v_a_2667_);
lean_dec_ref(v___y_2663_);
return v___x_2671_;
}
}
else
{
lean_dec_ref(v___y_2663_);
lean_dec(v___y_2660_);
return v___x_2666_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterPattern___boxed(lean_object* v_x_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Lean_Fmt_fmtConvEnterPattern(v_x_2723_, v_a_2724_, v_a_2725_);
lean_dec_ref(v_a_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1(){
_start:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2733_ = l_Lean_Fmt_fmtAttribute;
v___x_2734_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterPattern___closed__1));
v___x_2735_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___closed__1));
v___x_2736_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvEnterPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2733_, v___x_2734_, v___x_2735_, v___x_2736_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___boxed(lean_object* v_a_2739_){
_start:
{
lean_object* v_res_2740_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1();
v_res_2740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2740_, 0, _res.v0);
}
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterArg(lean_object* v_x_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
lean_object* v___x_2755_; uint8_t v___x_2756_; 
v___x_2755_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterArg___closed__1));
lean_inc(v_x_2752_);
v___x_2756_ = l_Lean_Syntax_isOfKind(v_x_2752_, v___x_2755_);
if (v___x_2756_ == 0)
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
lean_dec(v_x_2752_);
v___x_2757_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2757_);
lean_ctor_set(v___x_2758_, 1, v_a_2754_);
return v___x_2758_;
}
else
{
lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2759_ = lean_unsigned_to_nat(0u);
v___x_2760_ = l_Lean_Syntax_getArg(v_x_2752_, v___x_2759_);
lean_dec(v_x_2752_);
v___x_2761_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterArg___closed__3));
lean_inc(v___x_2760_);
v___x_2762_ = l_Lean_Syntax_isOfKind(v___x_2760_, v___x_2761_);
if (v___x_2762_ == 0)
{
lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2763_ = ((lean_object*)(l_Lean_Fmt_fmtConvArgArg___closed__3));
lean_inc(v___x_2760_);
v___x_2764_ = l_Lean_Syntax_isOfKind(v___x_2760_, v___x_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; uint8_t v___x_2766_; 
v___x_2765_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterPattern___closed__1));
lean_inc(v___x_2760_);
v___x_2766_ = l_Lean_Syntax_isOfKind(v___x_2760_, v___x_2765_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
lean_dec(v___x_2760_);
v___x_2767_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___x_2767_);
lean_ctor_set(v___x_2768_, 1, v_a_2754_);
return v___x_2768_;
}
else
{
lean_object* v___x_2769_; 
v___x_2769_ = l_Lean_Fmt_fmt(v___x_2760_, v_a_2753_, v_a_2754_);
return v___x_2769_;
}
}
else
{
lean_object* v___x_2770_; 
v___x_2770_ = l_Lean_Fmt_fmt(v___x_2760_, v_a_2753_, v_a_2754_);
return v___x_2770_;
}
}
else
{
lean_object* v___x_2771_; 
v___x_2771_ = l_Lean_Fmt_fmt(v___x_2760_, v_a_2753_, v_a_2754_);
return v___x_2771_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnterArg___boxed(lean_object* v_x_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_){
_start:
{
lean_object* v_res_2775_; 
v_res_2775_ = l_Lean_Fmt_fmtConvEnterArg(v_x_2772_, v_a_2773_, v_a_2774_);
lean_dec_ref(v_a_2773_);
return v_res_2775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1(){
_start:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2782_ = l_Lean_Fmt_fmtAttribute;
v___x_2783_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnterArg___closed__1));
v___x_2784_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___closed__1));
v___x_2785_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvEnterArg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2782_, v___x_2783_, v___x_2784_, v___x_2785_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___boxed(lean_object* v_a_2788_){
_start:
{
lean_object* v_res_2789_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1();
v_res_2789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2789_, 0, _res.v0);
}
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnter(lean_object* v_x_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_){
_start:
{
lean_object* v___x_2801_; uint8_t v___x_2802_; 
v___x_2801_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnter___closed__1));
lean_inc(v_x_2798_);
v___x_2802_ = l_Lean_Syntax_isOfKind(v_x_2798_, v___x_2801_);
if (v___x_2802_ == 0)
{
lean_object* v___x_2803_; lean_object* v___x_2804_; 
lean_dec(v_x_2798_);
v___x_2803_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
lean_ctor_set(v___x_2804_, 1, v_a_2800_);
return v___x_2804_;
}
else
{
lean_object* v___x_2805_; lean_object* v_enterTk_2806_; lean_object* v___x_2807_; 
v___x_2805_ = lean_unsigned_to_nat(0u);
v_enterTk_2806_ = l_Lean_Syntax_getArg(v_x_2798_, v___x_2805_);
v___x_2807_ = l_Lean_Fmt_fmt(v_enterTk_2806_, v_a_2799_, v_a_2800_);
if (lean_ptr_tag(v___x_2807_) == 0)
{
lean_object* v_a_2808_; lean_object* v_a_2809_; lean_object* v___x_2810_; lean_object* v_lbTk_2811_; lean_object* v___x_2812_; 
v_a_2808_ = lean_ctor_get(v___x_2807_, 0);
lean_inc(v_a_2808_);
v_a_2809_ = lean_ctor_get(v___x_2807_, 1);
lean_inc(v_a_2809_);
lean_dec_ref_known(v___x_2807_, 2);
v___x_2810_ = lean_unsigned_to_nat(1u);
v_lbTk_2811_ = l_Lean_Syntax_getArg(v_x_2798_, v___x_2810_);
v___x_2812_ = l_Lean_Fmt_fmt(v_lbTk_2811_, v_a_2799_, v_a_2809_);
if (lean_ptr_tag(v___x_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v_a_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v_args_2817_; lean_object* v___x_2818_; 
v_a_2813_ = lean_ctor_get(v___x_2812_, 0);
lean_inc(v_a_2813_);
v_a_2814_ = lean_ctor_get(v___x_2812_, 1);
lean_inc(v_a_2814_);
lean_dec_ref_known(v___x_2812_, 2);
v___x_2815_ = lean_unsigned_to_nat(2u);
v___x_2816_ = l_Lean_Syntax_getArg(v_x_2798_, v___x_2815_);
v_args_2817_ = l_Lean_Syntax_getArgs(v___x_2816_);
lean_dec(v___x_2816_);
v___x_2818_ = l_Lean_Fmt_fmtTSepArray___redArg(v_args_2817_, v_a_2799_, v_a_2814_);
if (lean_ptr_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v_a_2820_; lean_object* v___x_2821_; lean_object* v_rbTk_2822_; lean_object* v___x_2823_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 0);
lean_inc(v_a_2819_);
v_a_2820_ = lean_ctor_get(v___x_2818_, 1);
lean_inc(v_a_2820_);
lean_dec_ref_known(v___x_2818_, 2);
v___x_2821_ = lean_unsigned_to_nat(3u);
v_rbTk_2822_ = l_Lean_Syntax_getArg(v_x_2798_, v___x_2821_);
lean_dec(v_x_2798_);
v___x_2823_ = l_Lean_Fmt_fmt(v_rbTk_2822_, v_a_2799_, v_a_2820_);
if (lean_ptr_tag(v___x_2823_) == 0)
{
lean_object* v_a_2824_; lean_object* v_a_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2841_; 
v_a_2824_ = lean_ctor_get(v___x_2823_, 0);
v_a_2825_ = lean_ctor_get(v___x_2823_, 1);
v_isSharedCheck_2841_ = !lean_is_exclusive(v___x_2823_);
if (v_isSharedCheck_2841_ == 0)
{
v___x_2827_ = v___x_2823_;
v_isShared_2828_ = v_isSharedCheck_2841_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_a_2825_);
lean_inc(v_a_2824_);
lean_dec(v___x_2823_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2841_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2829_; uint8_t v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2839_; 
v___x_2829_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnter___closed__2));
v___x_2830_ = 0;
v___x_2831_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2831_, 0, v___x_2830_);
lean_ctor_set_uint8(v___x_2831_, 1, v___x_2802_);
v___x_2832_ = l_Lean_Fmt_Layouts_collection(v___x_2829_, v_a_2813_, v_a_2819_, v_a_2824_, v___x_2831_);
lean_dec(v_a_2819_);
v___x_2833_ = lean_mk_empty_array_with_capacity(v___x_2815_);
v___x_2834_ = lean_array_push(v___x_2833_, v_a_2808_);
v___x_2835_ = lean_array_push(v___x_2834_, v___x_2832_);
v___x_2836_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2836_, 0, v___x_2802_);
lean_ctor_set_uint8(v___x_2836_, 1, v___x_2830_);
lean_ctor_set_uint8(v___x_2836_, 2, v___x_2830_);
lean_ctor_set_uint8(v___x_2836_, 3, v___x_2830_);
v___x_2837_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2835_, v___x_2836_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2837_);
v___x_2839_ = v___x_2827_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v___x_2837_);
lean_ctor_set(v_reuseFailAlloc_2840_, 1, v_a_2825_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
}
else
{
lean_dec(v_a_2819_);
lean_dec(v_a_2813_);
lean_dec(v_a_2808_);
return v___x_2823_;
}
}
else
{
lean_object* v_a_2842_; lean_object* v_a_2843_; lean_object* v___x_2845_; uint8_t v_isShared_2846_; uint8_t v_isSharedCheck_2850_; 
lean_dec(v_a_2813_);
lean_dec(v_a_2808_);
lean_dec(v_x_2798_);
v_a_2842_ = lean_ctor_get(v___x_2818_, 0);
v_a_2843_ = lean_ctor_get(v___x_2818_, 1);
v_isSharedCheck_2850_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2845_ = v___x_2818_;
v_isShared_2846_ = v_isSharedCheck_2850_;
goto v_resetjp_2844_;
}
else
{
lean_inc(v_a_2843_);
lean_inc(v_a_2842_);
lean_dec(v___x_2818_);
v___x_2845_ = lean_box(0);
v_isShared_2846_ = v_isSharedCheck_2850_;
goto v_resetjp_2844_;
}
v_resetjp_2844_:
{
lean_object* v___x_2848_; 
if (v_isShared_2846_ == 0)
{
v___x_2848_ = v___x_2845_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v_a_2842_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v_a_2843_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
}
}
else
{
lean_dec(v_a_2808_);
lean_dec(v_x_2798_);
return v___x_2812_;
}
}
else
{
lean_dec(v_x_2798_);
return v___x_2807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvEnter___boxed(lean_object* v_x_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_){
_start:
{
lean_object* v_res_2854_; 
v_res_2854_ = l_Lean_Fmt_fmtConvEnter(v_x_2851_, v_a_2852_, v_a_2853_);
lean_dec_ref(v_a_2852_);
return v_res_2854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1(){
_start:
{
lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; 
v___x_2861_ = l_Lean_Fmt_fmtAttribute;
v___x_2862_ = ((lean_object*)(l_Lean_Fmt_fmtConvEnter___closed__1));
v___x_2863_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___closed__1));
v___x_2864_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvEnter___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2861_, v___x_2862_, v___x_2863_, v___x_2864_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___boxed(lean_object* v_a_2867_){
_start:
{
lean_object* v_res_2868_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1();
v_res_2868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2868_, 0, _res.v0);
}
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2(size_t v_sz_2869_, size_t v_i_2870_, lean_object* v_bs_2871_){
_start:
{
uint8_t v___x_2872_; 
v___x_2872_ = lean_usize_dec_lt(v_i_2870_, v_sz_2869_);
if (v___x_2872_ == 0)
{
return v_bs_2871_;
}
else
{
lean_object* v_v_2873_; lean_object* v_fst_2874_; lean_object* v___x_2875_; lean_object* v_bs_x27_2876_; size_t v___x_2877_; size_t v___x_2878_; lean_object* v___x_2879_; 
v_v_2873_ = lean_array_uget_borrowed(v_bs_2871_, v_i_2870_);
v_fst_2874_ = lean_ctor_get(v_v_2873_, 0);
lean_inc(v_fst_2874_);
v___x_2875_ = lean_unsigned_to_nat(0u);
v_bs_x27_2876_ = lean_array_uset(v_bs_2871_, v_i_2870_, v___x_2875_);
v___x_2877_ = ((size_t)1ULL);
v___x_2878_ = lean_usize_add(v_i_2870_, v___x_2877_);
v___x_2879_ = lean_array_uset(v_bs_x27_2876_, v_i_2870_, v_fst_2874_);
v_i_2870_ = v___x_2878_;
v_bs_2871_ = v___x_2879_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2___boxed(lean_object* v_sz_2881_, lean_object* v_i_2882_, lean_object* v_bs_2883_){
_start:
{
size_t v_sz_boxed_2884_; size_t v_i_boxed_2885_; lean_object* v_res_2886_; 
v_sz_boxed_2884_ = lean_unbox_usize(v_sz_2881_);
lean_dec(v_sz_2881_);
v_i_boxed_2885_ = lean_unbox_usize(v_i_2882_);
lean_dec(v_i_2882_);
v_res_2886_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2(v_sz_boxed_2884_, v_i_boxed_2885_, v_bs_2883_);
return v_res_2886_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1(size_t v_sz_2887_, size_t v_i_2888_, lean_object* v_bs_2889_){
_start:
{
uint8_t v___x_2890_; 
v___x_2890_ = lean_usize_dec_lt(v_i_2888_, v_sz_2887_);
if (v___x_2890_ == 0)
{
return v_bs_2889_;
}
else
{
lean_object* v_v_2891_; lean_object* v_snd_2892_; lean_object* v___x_2893_; lean_object* v_bs_x27_2894_; size_t v___x_2895_; size_t v___x_2896_; lean_object* v___x_2897_; 
v_v_2891_ = lean_array_uget_borrowed(v_bs_2889_, v_i_2888_);
v_snd_2892_ = lean_ctor_get(v_v_2891_, 1);
lean_inc(v_snd_2892_);
v___x_2893_ = lean_unsigned_to_nat(0u);
v_bs_x27_2894_ = lean_array_uset(v_bs_2889_, v_i_2888_, v___x_2893_);
v___x_2895_ = ((size_t)1ULL);
v___x_2896_ = lean_usize_add(v_i_2888_, v___x_2895_);
v___x_2897_ = lean_array_uset(v_bs_x27_2894_, v_i_2888_, v_snd_2892_);
v_i_2888_ = v___x_2896_;
v_bs_2889_ = v___x_2897_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1___boxed(lean_object* v_sz_2899_, lean_object* v_i_2900_, lean_object* v_bs_2901_){
_start:
{
size_t v_sz_boxed_2902_; size_t v_i_boxed_2903_; lean_object* v_res_2904_; 
v_sz_boxed_2902_ = lean_unbox_usize(v_sz_2899_);
lean_dec(v_sz_2899_);
v_i_boxed_2903_ = lean_unbox_usize(v_i_2900_);
lean_dec(v_i_2900_);
v_res_2904_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1(v_sz_boxed_2902_, v_i_boxed_2903_, v_bs_2901_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0(size_t v_sz_2908_, size_t v_i_2909_, lean_object* v_bs_2910_){
_start:
{
uint8_t v___x_2911_; 
v___x_2911_ = lean_usize_dec_lt(v_i_2909_, v_sz_2908_);
if (v___x_2911_ == 0)
{
lean_object* v___x_2912_; 
v___x_2912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2912_, 0, v_bs_2910_);
return v___x_2912_;
}
else
{
lean_object* v_v_2913_; lean_object* v___x_2914_; uint8_t v___x_2915_; 
v_v_2913_ = lean_array_uget(v_bs_2910_, v_i_2909_);
v___x_2914_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___closed__1));
lean_inc(v_v_2913_);
v___x_2915_ = l_Lean_Syntax_isOfKind(v_v_2913_, v___x_2914_);
if (v___x_2915_ == 0)
{
lean_object* v___x_2916_; 
lean_dec(v_v_2913_);
lean_dec_ref(v_bs_2910_);
v___x_2916_ = lean_box(0);
return v___x_2916_;
}
else
{
lean_object* v___x_2917_; lean_object* v_convs_2918_; lean_object* v___x_2919_; uint8_t v___x_2920_; 
v___x_2917_ = lean_unsigned_to_nat(1u);
v_convs_2918_ = l_Lean_Syntax_getArg(v_v_2913_, v___x_2917_);
v___x_2919_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v_convs_2918_);
v___x_2920_ = l_Lean_Syntax_isOfKind(v_convs_2918_, v___x_2919_);
if (v___x_2920_ == 0)
{
lean_object* v___x_2921_; 
lean_dec(v_convs_2918_);
lean_dec(v_v_2913_);
lean_dec_ref(v_bs_2910_);
v___x_2921_ = lean_box(0);
return v___x_2921_;
}
else
{
lean_object* v___x_2922_; lean_object* v_bs_x27_2923_; lean_object* v_barTks_2924_; lean_object* v___x_2925_; size_t v___x_2926_; size_t v___x_2927_; lean_object* v___x_2928_; 
v___x_2922_ = lean_unsigned_to_nat(0u);
v_bs_x27_2923_ = lean_array_uset(v_bs_2910_, v_i_2909_, v___x_2922_);
v_barTks_2924_ = l_Lean_Syntax_getArg(v_v_2913_, v___x_2922_);
lean_dec(v_v_2913_);
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v_barTks_2924_);
lean_ctor_set(v___x_2925_, 1, v_convs_2918_);
v___x_2926_ = ((size_t)1ULL);
v___x_2927_ = lean_usize_add(v_i_2909_, v___x_2926_);
v___x_2928_ = lean_array_uset(v_bs_x27_2923_, v_i_2909_, v___x_2925_);
v_i_2909_ = v___x_2927_;
v_bs_2910_ = v___x_2928_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0___boxed(lean_object* v_sz_2930_, lean_object* v_i_2931_, lean_object* v_bs_2932_){
_start:
{
size_t v_sz_boxed_2933_; size_t v_i_boxed_2934_; lean_object* v_res_2935_; 
v_sz_boxed_2933_ = lean_unbox_usize(v_sz_2930_);
lean_dec(v_sz_2930_);
v_i_boxed_2934_ = lean_unbox_usize(v_i_2931_);
lean_dec(v_i_2931_);
v_res_2935_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0(v_sz_boxed_2933_, v_i_boxed_2934_, v_bs_2932_);
return v_res_2935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFirst(lean_object* v_x_2943_, lean_object* v_a_2944_, lean_object* v_a_2945_){
_start:
{
lean_object* v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = ((lean_object*)(l_Lean_Fmt_fmtConvFirst___closed__1));
lean_inc(v_x_2943_);
v___x_2947_ = l_Lean_Syntax_isOfKind(v_x_2943_, v___x_2946_);
if (v___x_2947_ == 0)
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
lean_dec(v_x_2943_);
v___x_2948_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v_a_2945_);
return v___x_2949_;
}
else
{
lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; size_t v_sz_2953_; size_t v___x_2954_; lean_object* v___x_2955_; 
v___x_2950_ = lean_unsigned_to_nat(1u);
v___x_2951_ = l_Lean_Syntax_getArg(v_x_2943_, v___x_2950_);
v___x_2952_ = l_Lean_Syntax_getArgs(v___x_2951_);
lean_dec(v___x_2951_);
v_sz_2953_ = lean_array_size(v___x_2952_);
v___x_2954_ = ((size_t)0ULL);
v___x_2955_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__0(v_sz_2953_, v___x_2954_, v___x_2952_);
if (!lean_is_scalar(v___x_2955_))
{
lean_object* v_val_2958_; lean_object* v___x_2959_; lean_object* v_firstTk_2960_; size_t v_sz_2961_; lean_object* v_convs_2962_; lean_object* v_barTks_2963_; lean_object* v___x_2964_; 
v_val_2958_ = lean_ctor_get(v___x_2955_, 0);
lean_inc_n(v_val_2958_, 2);
lean_dec_ref_known(v___x_2955_, 1);
v___x_2959_ = lean_unsigned_to_nat(0u);
v_firstTk_2960_ = l_Lean_Syntax_getArg(v_x_2943_, v___x_2959_);
lean_dec(v_x_2943_);
v_sz_2961_ = lean_array_size(v_val_2958_);
v_convs_2962_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__1(v_sz_2961_, v___x_2954_, v_val_2958_);
v_barTks_2963_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConvFirst_spec__2(v_sz_2961_, v___x_2954_, v_val_2958_);
v___x_2964_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_firstTk_2960_, v_barTks_2963_, v_convs_2962_, v_a_2944_, v_a_2945_);
lean_dec_ref(v_convs_2962_);
lean_dec_ref(v_barTks_2963_);
return v___x_2964_;
}
else
{
lean_object* v___x_2956_; lean_object* v___x_2957_; 
lean_dec(v_x_2943_);
v___x_2956_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2956_);
lean_ctor_set(v___x_2957_, 1, v_a_2945_);
return v___x_2957_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvFirst___boxed(lean_object* v_x_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v_res_2968_; 
v_res_2968_ = l_Lean_Fmt_fmtConvFirst(v_x_2965_, v_a_2966_, v_a_2967_);
lean_dec_ref(v_a_2966_);
return v_res_2968_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1(){
_start:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2975_ = l_Lean_Fmt_fmtAttribute;
v___x_2976_ = ((lean_object*)(l_Lean_Fmt_fmtConvFirst___closed__1));
v___x_2977_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___closed__1));
v___x_2978_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvFirst___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2975_, v___x_2976_, v___x_2977_, v___x_2978_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___boxed(lean_object* v_a_2981_){
_start:
{
lean_object* v_res_2982_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1();
v_res_2982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2982_, 0, _res.v0);
}
return v_res_2982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTactic(lean_object* v_x_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_){
_start:
{
lean_object* v___x_2996_; uint8_t v___x_2997_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; uint8_t v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; 
v___x_2996_ = ((lean_object*)(l_Lean_Fmt_fmtConvTactic___closed__1));
lean_inc(v_x_2993_);
v___x_2997_ = l_Lean_Syntax_isOfKind(v_x_2993_, v___x_2996_);
if (v___x_2997_ == 0)
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
lean_dec(v_x_2993_);
v___x_3112_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3112_);
lean_ctor_set(v___x_3113_, 1, v_a_2995_);
return v___x_3113_;
}
else
{
lean_object* v___x_3114_; lean_object* v_convTk_3115_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v_inTk_x3f_3119_; lean_object* v_occs_x3f_3120_; lean_object* v_t_x3f_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v_occs_x3f_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___x_3160_; lean_object* v_atTk_x3f_3162_; lean_object* v_id_x3f_3163_; lean_object* v___y_3164_; lean_object* v___y_3165_; lean_object* v___x_3187_; uint8_t v___x_3188_; 
v___x_3114_ = lean_unsigned_to_nat(0u);
v_convTk_3115_ = l_Lean_Syntax_getArg(v_x_2993_, v___x_3114_);
v___x_3160_ = lean_unsigned_to_nat(1u);
v___x_3187_ = l_Lean_Syntax_getArg(v_x_2993_, v___x_3160_);
v___x_3188_ = l_Lean_Syntax_isNone(v___x_3187_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3189_; uint8_t v___x_3190_; 
v___x_3189_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_3187_);
v___x_3190_ = l_Lean_Syntax_matchesNull(v___x_3187_, v___x_3189_);
if (v___x_3190_ == 0)
{
lean_object* v___x_3191_; lean_object* v___x_3192_; 
lean_dec(v___x_3187_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3191_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
lean_ctor_set(v___x_3192_, 1, v_a_2995_);
return v___x_3192_;
}
else
{
lean_object* v_id_x3f_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
v_id_x3f_3193_ = l_Lean_Syntax_getArg(v___x_3187_, v___x_3160_);
v___x_3194_ = ((lean_object*)(l_Lean_Fmt_fmtConvTactic___closed__3));
lean_inc(v_id_x3f_3193_);
v___x_3195_ = l_Lean_Syntax_isOfKind(v_id_x3f_3193_, v___x_3194_);
if (v___x_3195_ == 0)
{
lean_object* v___x_3196_; lean_object* v___x_3197_; 
lean_dec(v_id_x3f_3193_);
lean_dec(v___x_3187_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3196_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3196_);
lean_ctor_set(v___x_3197_, 1, v_a_2995_);
return v___x_3197_;
}
else
{
lean_object* v_atTk_x3f_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; 
v_atTk_x3f_3198_ = l_Lean_Syntax_getArg(v___x_3187_, v___x_3114_);
lean_dec(v___x_3187_);
v___x_3199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3199_, 0, v_atTk_x3f_3198_);
v___x_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3200_, 0, v_id_x3f_3193_);
v_atTk_x3f_3162_ = v___x_3199_;
v_id_x3f_3163_ = v___x_3200_;
v___y_3164_ = v_a_2994_;
v___y_3165_ = v_a_2995_;
goto v___jp_3161_;
}
}
}
else
{
lean_object* v___x_3201_; 
lean_dec(v___x_3187_);
v___x_3201_ = lean_box(0);
v_atTk_x3f_3162_ = v___x_3201_;
v_id_x3f_3163_ = v___x_3201_;
v___y_3164_ = v_a_2994_;
v___y_3165_ = v_a_2995_;
goto v___jp_3161_;
}
v___jp_3116_:
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; uint8_t v___x_3127_; 
v___x_3124_ = lean_unsigned_to_nat(4u);
v___x_3125_ = l_Lean_Syntax_getArg(v_x_2993_, v___x_3124_);
v___x_3126_ = ((lean_object*)(l_Lean_Fmt_fmtConvSeq___closed__1));
lean_inc(v___x_3125_);
v___x_3127_ = l_Lean_Syntax_isOfKind(v___x_3125_, v___x_3126_);
if (v___x_3127_ == 0)
{
lean_object* v___x_3128_; lean_object* v___x_3129_; 
lean_dec(v___x_3125_);
lean_dec(v_t_x3f_3121_);
lean_dec(v_occs_x3f_3120_);
lean_dec(v_inTk_x3f_3119_);
lean_dec(v___y_3118_);
lean_dec(v___y_3117_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3128_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3129_, 0, v___x_3128_);
lean_ctor_set(v___x_3129_, 1, v___y_3123_);
return v___x_3129_;
}
else
{
lean_object* v___x_3130_; 
v___x_3130_ = l_Lean_Fmt_fmt(v_convTk_3115_, v___y_3122_, v___y_3123_);
if (lean_ptr_tag(v___x_3130_) == 0)
{
lean_object* v_a_3131_; lean_object* v_a_3132_; lean_object* v___x_3133_; 
v_a_3131_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_a_3131_);
v_a_3132_ = lean_ctor_get(v___x_3130_, 1);
lean_inc(v_a_3132_);
lean_dec_ref_known(v___x_3130_, 2);
v___x_3133_ = l_Lean_Fmt_fmt_x3f(v___y_3118_, v___y_3122_, v_a_3132_);
if (lean_ptr_tag(v___x_3133_) == 0)
{
lean_object* v_a_3134_; lean_object* v_a_3135_; lean_object* v___x_3136_; lean_object* v_arrowTk_3137_; 
v_a_3134_ = lean_ctor_get(v___x_3133_, 0);
lean_inc(v_a_3134_);
v_a_3135_ = lean_ctor_get(v___x_3133_, 1);
lean_inc(v_a_3135_);
lean_dec_ref_known(v___x_3133_, 2);
v___x_3136_ = lean_unsigned_to_nat(3u);
v_arrowTk_3137_ = l_Lean_Syntax_getArg(v_x_2993_, v___x_3136_);
lean_dec(v_x_2993_);
if (!lean_is_scalar(v___y_3117_))
{
lean_object* v_val_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3146_; 
v_val_3139_ = lean_ctor_get(v___y_3117_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___y_3117_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_3141_ = v___y_3117_;
v_isShared_3142_ = v_isSharedCheck_3146_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_val_3139_);
lean_dec(v___y_3117_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3146_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
lean_object* v___x_3144_; 
if (v_isShared_3142_ == 0)
{
v___x_3144_ = v___x_3141_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v_val_3139_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
v___y_3082_ = v_a_3135_;
v___y_3083_ = v_arrowTk_3137_;
v___y_3084_ = v_t_x3f_3121_;
v___y_3085_ = v_a_3134_;
v___y_3086_ = v___x_3125_;
v___y_3087_ = v_occs_x3f_3120_;
v___y_3088_ = v___x_3136_;
v___y_3089_ = v_inTk_x3f_3119_;
v___y_3090_ = v_a_3131_;
v___y_3091_ = v___y_3122_;
v___y_3092_ = v___x_3144_;
goto v___jp_3081_;
}
}
}
else
{
lean_object* v___x_3138_; 
v___x_3138_ = lean_box(0);
v___y_3082_ = v_a_3135_;
v___y_3083_ = v_arrowTk_3137_;
v___y_3084_ = v_t_x3f_3121_;
v___y_3085_ = v_a_3134_;
v___y_3086_ = v___x_3125_;
v___y_3087_ = v_occs_x3f_3120_;
v___y_3088_ = v___x_3136_;
v___y_3089_ = v_inTk_x3f_3119_;
v___y_3090_ = v_a_3131_;
v___y_3091_ = v___y_3122_;
v___y_3092_ = v___x_3138_;
goto v___jp_3081_;
}
}
else
{
lean_dec(v_a_3131_);
lean_dec(v___x_3125_);
lean_dec(v_t_x3f_3121_);
lean_dec(v_occs_x3f_3120_);
lean_dec(v_inTk_x3f_3119_);
lean_dec(v___y_3117_);
lean_dec(v_x_2993_);
return v___x_3133_;
}
}
else
{
lean_dec(v___x_3125_);
lean_dec(v_t_x3f_3121_);
lean_dec(v_occs_x3f_3120_);
lean_dec(v_inTk_x3f_3119_);
lean_dec(v___y_3118_);
lean_dec(v___y_3117_);
lean_dec(v_x_2993_);
return v___x_3130_;
}
}
}
v___jp_3147_:
{
lean_object* v_t_x3f_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; 
v_t_x3f_3156_ = l_Lean_Syntax_getArg(v___y_3150_, v___y_3149_);
lean_dec(v___y_3150_);
v___x_3157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___y_3151_);
v___x_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3158_, 0, v_occs_x3f_3153_);
v___x_3159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3159_, 0, v_t_x3f_3156_);
v___y_3117_ = v___y_3148_;
v___y_3118_ = v___y_3152_;
v_inTk_x3f_3119_ = v___x_3157_;
v_occs_x3f_3120_ = v___x_3158_;
v_t_x3f_3121_ = v___x_3159_;
v___y_3122_ = v___y_3154_;
v___y_3123_ = v___y_3155_;
goto v___jp_3116_;
}
v___jp_3161_:
{
lean_object* v___x_3166_; lean_object* v___x_3167_; uint8_t v___x_3168_; 
v___x_3166_ = lean_unsigned_to_nat(2u);
v___x_3167_ = l_Lean_Syntax_getArg(v_x_2993_, v___x_3166_);
v___x_3168_ = l_Lean_Syntax_isNone(v___x_3167_);
if (v___x_3168_ == 0)
{
lean_object* v___x_3169_; uint8_t v___x_3170_; 
v___x_3169_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_3167_);
v___x_3170_ = l_Lean_Syntax_matchesNull(v___x_3167_, v___x_3169_);
if (v___x_3170_ == 0)
{
lean_object* v___x_3171_; lean_object* v___x_3172_; 
lean_dec(v___x_3167_);
lean_dec(v_id_x3f_3163_);
lean_dec(v_atTk_x3f_3162_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3171_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3172_, 0, v___x_3171_);
lean_ctor_set(v___x_3172_, 1, v___y_3165_);
return v___x_3172_;
}
else
{
lean_object* v_inTk_x3f_3173_; lean_object* v___x_3174_; uint8_t v___x_3175_; 
v_inTk_x3f_3173_ = l_Lean_Syntax_getArg(v___x_3167_, v___x_3114_);
v___x_3174_ = l_Lean_Syntax_getArg(v___x_3167_, v___x_3160_);
v___x_3175_ = l_Lean_Syntax_isNone(v___x_3174_);
if (v___x_3175_ == 0)
{
uint8_t v___x_3176_; 
lean_inc(v___x_3174_);
v___x_3176_ = l_Lean_Syntax_matchesNull(v___x_3174_, v___x_3160_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
lean_dec(v___x_3174_);
lean_dec(v_inTk_x3f_3173_);
lean_dec(v___x_3167_);
lean_dec(v_id_x3f_3163_);
lean_dec(v_atTk_x3f_3162_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3177_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3178_, 0, v___x_3177_);
lean_ctor_set(v___x_3178_, 1, v___y_3165_);
return v___x_3178_;
}
else
{
lean_object* v_occs_x3f_3179_; lean_object* v___x_3180_; uint8_t v___x_3181_; 
v_occs_x3f_3179_ = l_Lean_Syntax_getArg(v___x_3174_, v___x_3114_);
lean_dec(v___x_3174_);
v___x_3180_ = ((lean_object*)(l_Lean_Fmt_fmtConvOccs___closed__1));
lean_inc(v_occs_x3f_3179_);
v___x_3181_ = l_Lean_Syntax_isOfKind(v_occs_x3f_3179_, v___x_3180_);
if (v___x_3181_ == 0)
{
lean_object* v___x_3182_; lean_object* v___x_3183_; 
lean_dec(v_occs_x3f_3179_);
lean_dec(v_inTk_x3f_3173_);
lean_dec(v___x_3167_);
lean_dec(v_id_x3f_3163_);
lean_dec(v_atTk_x3f_3162_);
lean_dec(v_convTk_3115_);
lean_dec(v_x_2993_);
v___x_3182_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3182_);
lean_ctor_set(v___x_3183_, 1, v___y_3165_);
return v___x_3183_;
}
else
{
lean_object* v___x_3184_; 
v___x_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3184_, 0, v_occs_x3f_3179_);
v___y_3148_ = v_id_x3f_3163_;
v___y_3149_ = v___x_3166_;
v___y_3150_ = v___x_3167_;
v___y_3151_ = v_inTk_x3f_3173_;
v___y_3152_ = v_atTk_x3f_3162_;
v_occs_x3f_3153_ = v___x_3184_;
v___y_3154_ = v___y_3164_;
v___y_3155_ = v___y_3165_;
goto v___jp_3147_;
}
}
}
else
{
lean_object* v___x_3185_; 
lean_dec(v___x_3174_);
v___x_3185_ = lean_box(0);
v___y_3148_ = v_id_x3f_3163_;
v___y_3149_ = v___x_3166_;
v___y_3150_ = v___x_3167_;
v___y_3151_ = v_inTk_x3f_3173_;
v___y_3152_ = v_atTk_x3f_3162_;
v_occs_x3f_3153_ = v___x_3185_;
v___y_3154_ = v___y_3164_;
v___y_3155_ = v___y_3165_;
goto v___jp_3147_;
}
}
}
else
{
lean_object* v___x_3186_; 
lean_dec(v___x_3167_);
v___x_3186_ = lean_box(0);
v___y_3117_ = v_id_x3f_3163_;
v___y_3118_ = v_atTk_x3f_3162_;
v_inTk_x3f_3119_ = v___x_3186_;
v_occs_x3f_3120_ = v___x_3186_;
v_t_x3f_3121_ = v___x_3186_;
v___y_3122_ = v___y_3164_;
v___y_3123_ = v___y_3165_;
goto v___jp_3116_;
}
}
}
v___jp_2998_:
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Lean_Fmt_fmt_x3f(v___y_3009_, v___y_3008_, v___y_3000_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v_a_3012_; lean_object* v___x_3013_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
v_a_3012_ = lean_ctor_get(v___x_3010_, 1);
lean_inc(v_a_3012_);
lean_dec_ref_known(v___x_3010_, 2);
v___x_3013_ = l_Lean_Fmt_fmt(v___y_2999_, v___y_3008_, v_a_3012_);
if (lean_ptr_tag(v___x_3013_) == 0)
{
lean_object* v_a_3014_; lean_object* v_a_3015_; lean_object* v___x_3016_; 
v_a_3014_ = lean_ctor_get(v___x_3013_, 0);
lean_inc(v_a_3014_);
v_a_3015_ = lean_ctor_get(v___x_3013_, 1);
lean_inc(v_a_3015_);
lean_dec_ref_known(v___x_3013_, 2);
v___x_3016_ = l_Lean_Fmt_fmt(v___y_3005_, v___y_3008_, v_a_3015_);
if (lean_ptr_tag(v___x_3016_) == 0)
{
lean_object* v_a_3017_; lean_object* v_a_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3037_; 
v_a_3017_ = lean_ctor_get(v___x_3016_, 0);
v_a_3018_ = lean_ctor_get(v___x_3016_, 1);
v_isSharedCheck_3037_ = !lean_is_exclusive(v___x_3016_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_3020_ = v___x_3016_;
v_isShared_3021_ = v_isSharedCheck_3037_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_a_3018_);
lean_inc(v_a_3017_);
lean_dec(v___x_3016_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3037_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
uint8_t v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3035_; 
v___x_3022_ = 0;
v___x_3023_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_3003_, v___y_3002_, v___x_3022_);
v___x_3024_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_3001_, v_a_3011_, v___x_3022_);
v___x_3025_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3025_, 0, v___y_3007_);
lean_ctor_set_uint8(v___x_3025_, sizeof(void*)*1, v___x_2997_);
v___x_3026_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3026_, 0, v___x_3023_);
lean_ctor_set_uint8(v___x_3026_, sizeof(void*)*1, v___x_2997_);
v___x_3027_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3027_, 0, v___x_3024_);
lean_ctor_set_uint8(v___x_3027_, sizeof(void*)*1, v___x_2997_);
v___x_3028_ = lean_mk_empty_array_with_capacity(v___y_3006_);
v___x_3029_ = lean_array_push(v___x_3028_, v___x_3025_);
v___x_3030_ = lean_array_push(v___x_3029_, v___x_3026_);
v___x_3031_ = lean_array_push(v___x_3030_, v___x_3027_);
v___x_3032_ = l_Lean_Fmt_Layouts_blocks(v___x_3031_, v___x_2997_);
lean_dec_ref(v___x_3031_);
v___x_3033_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_3032_, v_a_3014_, v_a_3017_, v___y_3004_);
if (v_isShared_3021_ == 0)
{
lean_ctor_set(v___x_3020_, 0, v___x_3033_);
v___x_3035_ = v___x_3020_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3036_; 
v_reuseFailAlloc_3036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3036_, 0, v___x_3033_);
lean_ctor_set(v_reuseFailAlloc_3036_, 1, v_a_3018_);
v___x_3035_ = v_reuseFailAlloc_3036_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
return v___x_3035_;
}
}
}
else
{
lean_dec(v_a_3014_);
lean_dec(v_a_3011_);
lean_dec_ref(v___y_3007_);
lean_dec_ref(v___y_3003_);
lean_dec_ref(v___y_3002_);
lean_dec_ref(v___y_3001_);
return v___x_3016_;
}
}
else
{
lean_dec(v_a_3011_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3005_);
lean_dec_ref(v___y_3003_);
lean_dec_ref(v___y_3002_);
lean_dec_ref(v___y_3001_);
return v___x_3013_;
}
}
else
{
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3005_);
lean_dec_ref(v___y_3003_);
lean_dec_ref(v___y_3002_);
lean_dec_ref(v___y_3001_);
lean_dec(v___y_2999_);
return v___x_3010_;
}
}
v___jp_3038_:
{
lean_object* v___x_3050_; 
v___x_3050_ = l_Lean_Fmt_fmt_x3f(v___y_3049_, v___y_3048_, v___y_3047_);
if (lean_ptr_tag(v___x_3050_) == 0)
{
lean_object* v_a_3051_; lean_object* v_a_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; uint8_t v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v_a_3051_ = lean_ctor_get(v___x_3050_, 0);
lean_inc(v_a_3051_);
v_a_3052_ = lean_ctor_get(v___x_3050_, 1);
lean_inc(v_a_3052_);
lean_dec_ref_known(v___x_3050_, 2);
v___x_3053_ = lean_unsigned_to_nat(2u);
v___x_3054_ = lean_mk_empty_array_with_capacity(v___x_3053_);
v___x_3055_ = lean_array_push(v___x_3054_, v___y_3043_);
v___x_3056_ = lean_array_push(v___x_3055_, v_a_3051_);
v___x_3057_ = 0;
v___x_3058_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3058_, 0, v___x_2997_);
lean_ctor_set_uint8(v___x_3058_, 1, v___x_3057_);
lean_ctor_set_uint8(v___x_3058_, 2, v___x_3057_);
lean_ctor_set_uint8(v___x_3058_, 3, v___x_3057_);
v___x_3059_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3056_, v___x_3058_);
if (!lean_is_scalar(v___y_3041_))
{
lean_object* v_val_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
v_val_3061_ = lean_ctor_get(v___y_3041_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___y_3041_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___y_3041_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_val_3061_);
lean_dec(v___y_3041_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_val_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
v___y_2999_ = v___y_3039_;
v___y_3000_ = v_a_3052_;
v___y_3001_ = v___x_3059_;
v___y_3002_ = v___y_3040_;
v___y_3003_ = v___y_3042_;
v___y_3004_ = v___x_3057_;
v___y_3005_ = v___y_3044_;
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3048_;
v___y_3009_ = v___x_3066_;
goto v___jp_2998_;
}
}
}
else
{
lean_object* v___x_3060_; 
v___x_3060_ = lean_box(0);
v___y_2999_ = v___y_3039_;
v___y_3000_ = v_a_3052_;
v___y_3001_ = v___x_3059_;
v___y_3002_ = v___y_3040_;
v___y_3003_ = v___y_3042_;
v___y_3004_ = v___x_3057_;
v___y_3005_ = v___y_3044_;
v___y_3006_ = v___y_3045_;
v___y_3007_ = v___y_3046_;
v___y_3008_ = v___y_3048_;
v___y_3009_ = v___x_3060_;
goto v___jp_2998_;
}
}
else
{
lean_dec_ref(v___y_3046_);
lean_dec(v___y_3044_);
lean_dec_ref(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
return v___x_3050_;
}
}
v___jp_3069_:
{
lean_object* v___x_3080_; 
v___x_3080_ = lean_box(0);
v___y_3039_ = v___y_3070_;
v___y_3040_ = v___y_3071_;
v___y_3041_ = v___y_3072_;
v___y_3042_ = v___y_3074_;
v___y_3043_ = v___y_3073_;
v___y_3044_ = v___y_3075_;
v___y_3045_ = v___y_3076_;
v___y_3046_ = v___y_3077_;
v___y_3047_ = v___y_3078_;
v___y_3048_ = v___y_3079_;
v___y_3049_ = v___x_3080_;
goto v___jp_3038_;
}
v___jp_3081_:
{
lean_object* v___x_3093_; 
v___x_3093_ = l_Lean_Fmt_fmt_x3f(v___y_3092_, v___y_3091_, v___y_3082_);
if (lean_ptr_tag(v___x_3093_) == 0)
{
lean_object* v_a_3094_; lean_object* v_a_3095_; lean_object* v___x_3096_; 
v_a_3094_ = lean_ctor_get(v___x_3093_, 0);
lean_inc(v_a_3094_);
v_a_3095_ = lean_ctor_get(v___x_3093_, 1);
lean_inc(v_a_3095_);
lean_dec_ref_known(v___x_3093_, 2);
v___x_3096_ = l_Lean_Fmt_fmt_x3f(v___y_3089_, v___y_3091_, v_a_3095_);
if (lean_ptr_tag(v___x_3096_) == 0)
{
if (!lean_is_scalar(v___y_3087_))
{
lean_object* v_val_3099_; 
v_val_3099_ = lean_ctor_get(v___y_3087_, 0);
lean_inc(v_val_3099_);
lean_dec_ref_known(v___y_3087_, 1);
if (!lean_is_scalar(v_val_3099_))
{
lean_object* v_a_3102_; lean_object* v_a_3103_; lean_object* v_val_3104_; lean_object* v___x_3106_; uint8_t v_isShared_3107_; uint8_t v_isSharedCheck_3111_; 
v_a_3102_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_a_3102_);
v_a_3103_ = lean_ctor_get(v___x_3096_, 1);
lean_inc(v_a_3103_);
lean_dec_ref_known(v___x_3096_, 2);
v_val_3104_ = lean_ctor_get(v_val_3099_, 0);
v_isSharedCheck_3111_ = !lean_is_exclusive(v_val_3099_);
if (v_isSharedCheck_3111_ == 0)
{
v___x_3106_ = v_val_3099_;
v_isShared_3107_ = v_isSharedCheck_3111_;
goto v_resetjp_3105_;
}
else
{
lean_inc(v_val_3104_);
lean_dec(v_val_3099_);
v___x_3106_ = lean_box(0);
v_isShared_3107_ = v_isSharedCheck_3111_;
goto v_resetjp_3105_;
}
v_resetjp_3105_:
{
lean_object* v___x_3109_; 
if (v_isShared_3107_ == 0)
{
v___x_3109_ = v___x_3106_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3110_; 
v_reuseFailAlloc_3110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3110_, 0, v_val_3104_);
v___x_3109_ = v_reuseFailAlloc_3110_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
v___y_3039_ = v___y_3083_;
v___y_3040_ = v_a_3094_;
v___y_3041_ = v___y_3084_;
v___y_3042_ = v___y_3085_;
v___y_3043_ = v_a_3102_;
v___y_3044_ = v___y_3086_;
v___y_3045_ = v___y_3088_;
v___y_3046_ = v___y_3090_;
v___y_3047_ = v_a_3103_;
v___y_3048_ = v___y_3091_;
v___y_3049_ = v___x_3109_;
goto v___jp_3038_;
}
}
}
else
{
lean_object* v_a_3100_; lean_object* v_a_3101_; 
v_a_3100_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_a_3100_);
v_a_3101_ = lean_ctor_get(v___x_3096_, 1);
lean_inc(v_a_3101_);
lean_dec_ref_known(v___x_3096_, 2);
v___y_3070_ = v___y_3083_;
v___y_3071_ = v_a_3094_;
v___y_3072_ = v___y_3084_;
v___y_3073_ = v_a_3100_;
v___y_3074_ = v___y_3085_;
v___y_3075_ = v___y_3086_;
v___y_3076_ = v___y_3088_;
v___y_3077_ = v___y_3090_;
v___y_3078_ = v_a_3101_;
v___y_3079_ = v___y_3091_;
goto v___jp_3069_;
}
}
else
{
lean_object* v_a_3097_; lean_object* v_a_3098_; 
v_a_3097_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_a_3097_);
v_a_3098_ = lean_ctor_get(v___x_3096_, 1);
lean_inc(v_a_3098_);
lean_dec_ref_known(v___x_3096_, 2);
v___y_3070_ = v___y_3083_;
v___y_3071_ = v_a_3094_;
v___y_3072_ = v___y_3084_;
v___y_3073_ = v_a_3097_;
v___y_3074_ = v___y_3085_;
v___y_3075_ = v___y_3086_;
v___y_3076_ = v___y_3088_;
v___y_3077_ = v___y_3090_;
v___y_3078_ = v_a_3098_;
v___y_3079_ = v___y_3091_;
goto v___jp_3069_;
}
}
else
{
lean_dec(v_a_3094_);
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3087_);
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v___y_3084_);
lean_dec(v___y_3083_);
return v___x_3096_;
}
}
else
{
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3089_);
lean_dec(v___y_3087_);
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v___y_3084_);
lean_dec(v___y_3083_);
return v___x_3093_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvTactic___boxed(lean_object* v_x_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_){
_start:
{
lean_object* v_res_3205_; 
v_res_3205_ = l_Lean_Fmt_fmtConvTactic(v_x_3202_, v_a_3203_, v_a_3204_);
lean_dec_ref(v_a_3203_);
return v_res_3205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1(){
_start:
{
lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3212_ = l_Lean_Fmt_fmtAttribute;
v___x_3213_ = ((lean_object*)(l_Lean_Fmt_fmtConvTactic___closed__1));
v___x_3214_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___closed__1));
v___x_3215_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3212_, v___x_3213_, v___x_3214_, v___x_3215_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___boxed(lean_object* v_a_3218_){
_start:
{
lean_object* v_res_3219_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1();
v_res_3219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3219_, 0, _res.v0);
}
return v_res_3219_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Tactics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Conv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq1Indented___regBuiltin_Lean_Fmt_fmtConvSeq1Indented__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqBracketed___regBuiltin_Lean_Fmt_fmtConvSeqBracketed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeq___regBuiltin_Lean_Fmt_fmtConvSeq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccsIndexed___regBuiltin_Lean_Fmt_fmtConvOccsIndexed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvOccs___regBuiltin_Lean_Fmt_fmtConvOccs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgArg___regBuiltin_Lean_Fmt_fmtConvArgArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvWithAnnotateState___regBuiltin_Lean_Fmt_fmtConvWithAnnotateState__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvArgTactic___regBuiltin_Lean_Fmt_fmtConvArgTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExt___regBuiltin_Lean_Fmt_fmtConvExt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvChange___regBuiltin_Lean_Fmt_fmtConvChange__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDelta___regBuiltin_Lean_Fmt_fmtConvDelta__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvUnfold___regBuiltin_Lean_Fmt_fmtConvUnfold__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvClear___regBuiltin_Lean_Fmt_fmtConvClear__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvIntro___regBuiltin_Lean_Fmt_fmtConvIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvApply___regBuiltin_Lean_Fmt_fmtConvApply__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTacticCore___regBuiltin_Lean_Fmt_fmtConvNestedTacticCore__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedTactic___regBuiltin_Lean_Fmt_fmtConvNestedTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTacticInTactic___regBuiltin_Lean_Fmt_fmtConvTacticInTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvConvSeq___regBuiltin_Lean_Fmt_fmtConvConvSeq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNestedConv___regBuiltin_Lean_Fmt_fmtConvNestedConv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvParen___regBuiltin_Lean_Fmt_fmtConvParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAllGoals___regBuiltin_Lean_Fmt_fmtConvAllGoals__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvAnyGoals___regBuiltin_Lean_Fmt_fmtConvAnyGoals__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFocus___regBuiltin_Lean_Fmt_fmtConvFocus__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFailIfSuccess___regBuiltin_Lean_Fmt_fmtConvFailIfSuccess__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTry___regBuiltin_Lean_Fmt_fmtConvTry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRepeat___regBuiltin_Lean_Fmt_fmtConvRepeat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase___regBuiltin_Lean_Fmt_fmtConvCase__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvCase_x27___regBuiltin_Lean_Fmt_fmtConvCase_x27__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvNext___regBuiltin_Lean_Fmt_fmtConvNext__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDot___regBuiltin_Lean_Fmt_fmtConvDot__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtConvSeqFocus = _init_l_Lean_Fmt_fmtConvSeqFocus();
lean_mark_persistent(l_Lean_Fmt_fmtConvSeqFocus);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSeqFocus___regBuiltin_Lean_Fmt_fmtConvSeqFocus__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRw___regBuiltin_Lean_Fmt_fmtConvRw__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvErw___regBuiltin_Lean_Fmt_fmtConvErw__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvRewrite___regBuiltin_Lean_Fmt_fmtConvRewrite__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimp___regBuiltin_Lean_Fmt_fmtConvSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimp___regBuiltin_Lean_Fmt_fmtConvDSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvSimpTrace___regBuiltin_Lean_Fmt_fmtConvSimpTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvDSimpTrace___regBuiltin_Lean_Fmt_fmtConvDSimpTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvPattern___regBuiltin_Lean_Fmt_fmtConvPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvExtractLets___regBuiltin_Lean_Fmt_fmtConvExtractLets__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvLiftLets___regBuiltin_Lean_Fmt_fmtConvLiftLets__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterPattern___regBuiltin_Lean_Fmt_fmtConvEnterPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnterArg___regBuiltin_Lean_Fmt_fmtConvEnterArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvEnter___regBuiltin_Lean_Fmt_fmtConvEnter__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvFirst___regBuiltin_Lean_Fmt_fmtConvFirst__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Conv_0__Lean_Fmt_fmtConvTactic___regBuiltin_Lean_Fmt_fmtConvTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Conv(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Conv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Conv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Init_Tactics(uint8_t builtin);
lean_object* initialize_Init_Conv(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Conv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Conv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Conv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Conv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Conv(builtin);
}
#ifdef __cplusplus
}
#endif
