// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Notation
// Imports: public import Lean.Fmt.FmtM.Basic import Lean.Fmt.Formatters.Lean.Parser.Term meta import Init.Notation import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_conditionalFmtAttribute;
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDocCommentWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pipeOperator(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtPrefixOperator(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAppLike(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_deconstructPipeProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtPipeProjLike(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_space;
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_subtype(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPrecParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prec(_)"};
static const lean_object* l_Lean_Fmt_fmtPrecParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPrecParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPrecParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 33, 53, 78, 65, 16, 125, 133)}};
static const lean_object* l_Lean_Fmt_fmtPrecParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPrecParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtPrecParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 23, 96, 194, 116, 151, 106, 26)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtAddPrec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(65) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(66) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtAddPrec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtAddPrec___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtAddPrec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAddPrec___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtAddPrec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtAddPrec___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtAddPrec___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddPrec___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtAddPrec___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddPrec___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtAddPrec___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtAddPrec___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAddPrec;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Syntax"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "addPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 68, 23, 63, 244, 39, 18, 227)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtAddPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(213, 147, 153, 50, 242, 18, 16, 53)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubPrec;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "subPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 162, 64, 41, 156, 201, 248, 85)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtSubPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(181, 164, 15, 20, 212, 241, 147, 68)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAddPrio;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "addPrio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 218, 70, 150, 87, 9, 79, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtAddPrio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 162, 213, 191, 36, 127, 132, 30)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubPrio;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "subPrio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(45, 12, 102, 115, 130, 88, 1, 102)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtSubPrio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(230, 179, 127, 27, 135, 26, 10, 240)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPrioParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prio(_)"};
static const lean_object* l_Lean_Fmt_fmtPrioParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPrioParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPrioParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrioParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 123, 236, 48, 43, 160, 232, 105)}};
static const lean_object* l_Lean_Fmt_fmtPrioParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPrioParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrioParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrioParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtPrioParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(233, 16, 27, 184, 217, 140, 114, 15)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxPostfix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxPostfix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtPostfixOperator___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stx_+"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(219, 88, 43, 6, 184, 140, 229, 35)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtStxPostfix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(170, 69, 57, 156, 243, 19, 247, 54)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stx_*"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 71, 213, 204, 158, 232, 142, 136)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "stx_,*"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 173, 54, 129, 112, 44, 137, 241)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "stx_,+"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 123, 52, 191, 7, 250, 165, 126)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stx_,*,\?"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 140, 12, 208, 120, 186, 89, 209)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stx_,+,\?"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 21, 106, 219, 154, 51, 82, 79)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instInhabitedEndsInIdent_default;
LEAN_EXPORT uint8_t l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instInhabitedEndsInIdent;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3(lean_object*, size_t, size_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__1_value;
static const lean_array_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__2_value;
LEAN_EXPORT uint8_t l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxOptional(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxOptional___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stx_\?"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 110, 207, 78, 164, 149, 1, 207)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtStxOptional"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 233, 190, 231, 149, 123, 152, 185)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtStxNotFollowedBy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stx!_"};
static const lean_object* l_Lean_Fmt_fmtStxNotFollowedBy___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStxNotFollowedBy___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtStxNotFollowedBy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtStxNotFollowedBy___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 84, 127, 174, 33, 34, 118, 100)}};
static const lean_object* l_Lean_Fmt_fmtStxNotFollowedBy___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtStxNotFollowedBy___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxNotFollowedBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxNotFollowedBy___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtStxNotFollowedBy"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 161, 217, 150, 160, 11, 33, 92)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtStxOrelse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtStxOrelse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStxOrelse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtStxOrelse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStxOrelse___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtStxOrelse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtStxOrelse___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtStxOrelse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtStxOrelse___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxOrelse;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stx_<|>_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 97, 122, 56, 37, 186, 212, 102)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtStxOrelse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(127, 198, 189, 168, 61, 31, 178, 21)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNot(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNot___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtPrefixOperator___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 6, .m_data = "term¬_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(222, 122, 71, 36, 131, 84, 176, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermNot"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(192, 238, 38, 156, 84, 28, 178, 219)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "term!_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 176, 120, 218, 62, 77, 52, 243)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "term-_"};
static const lean_object* l_Lean_Fmt_fmtTermNeg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermNeg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 127, 37, 42, 155, 196, 209, 131)}};
static const lean_object* l_Lean_Fmt_fmtTermNeg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtTermNeg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtTermNeg___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermNeg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtTermNeg___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTermNeg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNeg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNeg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermNeg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 94, 222, 132, 49, 133, 117, 86)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermInv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 7, .m_data = "term_⁻¹"};
static const lean_object* l_Lean_Fmt_fmtTermInv___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermInv___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermInv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermInv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 245, 188, 102, 250, 83, 210, 162)}};
static const lean_object* l_Lean_Fmt_fmtTermInv___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermInv___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermInv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermInv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermInv"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 92, 232, 4, 101, 202, 176, 208)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtTermMem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtTermMem___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermMem___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermMem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermMem___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTermMem___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermMem___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermMem___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermMem___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMem;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_∈_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 149, 102, 29, 65, 152, 113, 144)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermMem"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(231, 229, 6, 164, 162, 142, 87, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNotMem;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_∉_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 191, 47, 82, 105, 120, 162, 72)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtTermNotMem"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(54, 94, 80, 244, 134, 5, 22, 42)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtTermLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtTermLe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermLe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermLe___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTermLe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermLe___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermLe___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermLe___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermLe;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_≤_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 3, 61, 112, 38, 138, 106, 121)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtTermLe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(54, 156, 64, 208, 178, 22, 184, 112)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermGe;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_≥_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 65, 30, 214, 7, 203, 184, 211)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtTermGe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(175, 196, 2, 228, 63, 87, 236, 95)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtTermAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(35) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtTermAnd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermAnd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermAnd___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTermAnd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermAnd___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermAnd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermAnd___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermAnd;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_∧_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 224, 85, 99, 168, 124, 84, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermAnd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(45, 2, 175, 216, 163, 119, 254, 112)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtTermOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(30) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)(((size_t)(30) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtTermOr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermOr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermOr___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTermOr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermOr___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermOr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermOr___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermOr;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_∨_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 23, 28, 64, 30, 253, 248, 167)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtTermOr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(58, 151, 151, 159, 205, 196, 223, 78)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_fmtPipeOperator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtPipeOperator___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPipeOperator___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPipeOperator(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPipeOperator___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_<|_"};
static const lean_object* l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 38, 96, 140, 215, 46, 31, 82)}};
static const lean_object* l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft___lam__0(lean_object*);
static const lean_closure_object l_Lean_Fmt_fmtTermPipeLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtTermPipeLeft___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtTermPipeLeft___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeLeft___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtTermPipeLeft"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 30, 177, 165, 27, 148, 58, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_|>_"};
static const lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 176, 95, 176, 96, 75, 16, 99)}};
static const lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_fmtTermPipeRight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtTermPipeRight___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtTermPipeRight___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermPipeRight___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtTermPipeRight"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 41, 209, 221, 217, 187, 123, 40)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermDollar___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_$__"};
static const lean_object* l_Lean_Fmt_fmtTermDollar___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermDollar___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermDollar___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermDollar___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 217, 134, 45, 19, 162, 148, 100)}};
static const lean_object* l_Lean_Fmt_fmtTermDollar___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermDollar___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar___lam__0(lean_object*);
static const lean_closure_object l_Lean_Fmt_fmtTermDollar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtTermDollar___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtTermDollar___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermDollar___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtTermDollar"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 230, 103, 171, 211, 218, 153, 96)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRawNatLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rawNatLit"};
static const lean_object* l_Lean_Fmt_fmtRawNatLit___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRawNatLit___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRawNatLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRawNatLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 17, 27, 214, 55, 10, 193, 23)}};
static const lean_object* l_Lean_Fmt_fmtRawNatLit___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRawNatLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawNatLit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawNatLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtRawNatLit"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 101, 209, 171, 251, 34, 113, 1)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtBinderIdent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtBinderIdent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtBinderIdent___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderIdent___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtBinderIdent___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtBinderIdent___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderIdent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtBinderIdent"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 212, 231, 123, 43, 131, 218, 5)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCaseArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtCaseArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtCaseArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caseArg"};
static const lean_object* l_Lean_Fmt_fmtCaseArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtCaseArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(151, 119, 254, 229, 232, 21, 225, 201)}};
static const lean_object* l_Lean_Fmt_fmtCaseArg___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCaseArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCaseArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCaseArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtCaseArg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 144, 220, 198, 140, 59, 127, 69)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIfThenElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termIfThenElse"};
static const lean_object* l_Lean_Fmt_fmtIfThenElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIfThenElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtIfThenElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIfThenElse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 209, 193, 165, 165, 31, 104, 198)}};
static const lean_object* l_Lean_Fmt_fmtIfThenElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIfThenElse___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtIfThenElse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtIfThenElse___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtIfThenElse___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfThenElse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfThenElse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtIfThenElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 210, 8, 44, 116, 212, 163, 12)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDepIfThenElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "termDepIfThenElse"};
static const lean_object* l_Lean_Fmt_fmtDepIfThenElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDepIfThenElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDepIfThenElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDepIfThenElse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 94, 17, 11, 145, 108, 236, 173)}};
static const lean_object* l_Lean_Fmt_fmtDepIfThenElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDepIfThenElse___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDepIfThenElse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDepIfThenElse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtDepIfThenElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 185, 112, 140, 193, 70, 216, 244)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIfLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "termIfLet"};
static const lean_object* l_Lean_Fmt_fmtIfLet___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIfLet___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtIfLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIfLet___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 66, 194, 161, 28, 240, 193, 192)}};
static const lean_object* l_Lean_Fmt_fmtIfLet___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIfLet___closed__1_value;
static const lean_closure_object l_Lean_Fmt_fmtIfLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtIfLet___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtIfLet___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtIfLet___closed__2_value;
static lean_once_cell_t l_Lean_Fmt_fmtIfLet___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtIfLet___closed__3;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtIfLet"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(202, 151, 98, 35, 31, 34, 94, 216)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBoolIfThenElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "boolIfThenElse"};
static const lean_object* l_Lean_Fmt_fmtBoolIfThenElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBoolIfThenElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBoolIfThenElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtBoolIfThenElse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 230, 17, 23, 40, 101, 10, 159)}};
static const lean_object* l_Lean_Fmt_fmtBoolIfThenElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBoolIfThenElse___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBoolIfThenElse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBoolIfThenElse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtBoolIfThenElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 125, 93, 190, 101, 36, 184, 183)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSubtype___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "term{_:_//_}"};
static const lean_object* l_Lean_Fmt_fmtSubtype___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSubtype___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSubtype___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSubtype___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 133, 82, 74, 101, 189, 164, 87)}};
static const lean_object* l_Lean_Fmt_fmtSubtype___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSubtype___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubtype(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubtype___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtSubtype"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 19, 113, 148, 144, 30, 68, 62)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWithoutExpectedType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "termWithout_expected_type_"};
static const lean_object* l_Lean_Fmt_fmtWithoutExpectedType___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWithoutExpectedType___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithoutExpectedType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWithoutExpectedType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 37, 243, 95, 254, 219, 220, 5)}};
static const lean_object* l_Lean_Fmt_fmtWithoutExpectedType___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWithoutExpectedType___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithoutExpectedType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithoutExpectedType___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtWithoutExpectedType"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 58, 89, 55, 241, 146, 11, 167)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtModCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "modCast"};
static const lean_object* l_Lean_Fmt_fmtModCast___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtModCast___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtModCast___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtModCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtModCast___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtModCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 150, 13, 6, 253, 161, 172, 138)}};
static const lean_object* l_Lean_Fmt_fmtModCast___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtModCast___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtModCast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtModCast___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtModCast"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 118, 183, 42, 248, 103, 187, 239)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIncludeStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "includeStr"};
static const lean_object* l_Lean_Fmt_fmtIncludeStr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIncludeStr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtIncludeStr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtIncludeStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIncludeStr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIncludeStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 248, 250, 99, 174, 199, 105, 129)}};
static const lean_object* l_Lean_Fmt_fmtIncludeStr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIncludeStr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIncludeStr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIncludeStr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtIncludeStr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 13, 202, 166, 208, 107, 120, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWithAnnotateTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "withAnnotateTerm"};
static const lean_object* l_Lean_Fmt_fmtWithAnnotateTerm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWithAnnotateTerm___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithAnnotateTerm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithAnnotateTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithAnnotateTerm___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtWithAnnotateTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 55, 241, 226, 210, 131, 126, 179)}};
static const lean_object* l_Lean_Fmt_fmtWithAnnotateTerm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWithAnnotateTerm___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithAnnotateTerm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithAnnotateTerm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtWithAnnotateTerm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 150, 79, 138, 130, 70, 238, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtByElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "byElab"};
static const lean_object* l_Lean_Fmt_fmtByElab___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtByElab___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtByElab___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtByElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtByElab___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtByElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 97, 248, 220, 225, 122, 28, 239)}};
static const lean_object* l_Lean_Fmt_fmtByElab___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtByElab___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtByElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtByElab___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtByElab"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 111, 54, 23, 117, 75, 14, 156)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeprecated___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeprecated___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeprecated___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 123, 37, 172, 84, 157, 83, 143)}};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDeprecated___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeprecated___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDeprecated___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "deprecatedTypeChanged"};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeprecated___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeprecated___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__4_value),LEAN_SCALAR_PTR_LITERAL(82, 186, 25, 73, 96, 22, 207, 47)}};
static const lean_object* l_Lean_Fmt_fmtDeprecated___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDeprecated___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecated(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecated___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDeprecated"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 117, 29, 81, 215, 213, 246, 85)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeprecatedArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "deprecated_arg"};
static const lean_object* l_Lean_Fmt_fmtDeprecatedArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeprecatedArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeprecatedArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeprecatedArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeprecatedArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDeprecatedArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 53, 92, 118, 242, 48, 253, 4)}};
static const lean_object* l_Lean_Fmt_fmtDeprecatedArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeprecatedArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecatedArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecatedArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtDeprecatedArg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 33, 28, 185, 73, 51, 41, 56)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSuggestFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "suggest_for"};
static const lean_object* l_Lean_Fmt_fmtSuggestFor___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSuggestFor___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSuggestFor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSuggestFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSuggestFor___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSuggestFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 118, 89, 220, 12, 6, 188, 182)}};
static const lean_object* l_Lean_Fmt_fmtSuggestFor___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSuggestFor___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSuggestFor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSuggestFor___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtSuggestFor"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 79, 51, 235, 106, 111, 73, 63)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtUnivOutParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "univ_out_params"};
static const lean_object* l_Lean_Fmt_fmtUnivOutParams___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnivOutParams___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnivOutParams___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnivOutParams___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnivOutParams___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnivOutParams___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 117, 107, 12, 66, 157, 101, 88)}};
static const lean_object* l_Lean_Fmt_fmtUnivOutParams___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnivOutParams___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnivOutParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnivOutParams___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtUnivOutParams"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 115, 40, 62, 133, 16, 201, 76)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCommandCodeAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "command_code_action"};
static const lean_object* l_Lean_Fmt_fmtCommandCodeAction___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCommandCodeAction___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCommandCodeAction___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCommandCodeAction___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCommandCodeAction___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCommandCodeAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 163, 59, 210, 246, 85, 101, 130)}};
static const lean_object* l_Lean_Fmt_fmtCommandCodeAction___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCommandCodeAction___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCommandCodeAction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCommandCodeAction___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtCommandCodeAction"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 161, 149, 71, 36, 97, 164, 133)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "builtin_command_code_action"};
static const lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 158, 252, 78, 187, 139, 222, 168)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "fmtBuiltinCommandCodeAction"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 132, 199, 12, 242, 145, 20, 96)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunDoSeqCmd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunDoSeqCmd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRunCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "runCmd"};
static const lean_object* l_Lean_Fmt_fmtRunCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRunCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRunCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRunCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRunCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRunCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 158, 215, 209, 131, 110, 142, 142)}};
static const lean_object* l_Lean_Fmt_fmtRunCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRunCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtRunCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 97, 100, 135, 220, 167, 181, 2)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRunElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runElab"};
static const lean_object* l_Lean_Fmt_fmtRunElab___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRunElab___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRunElab___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRunElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRunElab___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRunElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 119, 23, 194, 21, 41, 64, 160)}};
static const lean_object* l_Lean_Fmt_fmtRunElab___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRunElab___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunElab___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtRunElab"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 1, 91, 69, 48, 127, 52, 123)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRunMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runMeta"};
static const lean_object* l_Lean_Fmt_fmtRunMeta___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRunMeta___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRunMeta___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRunMeta___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRunMeta___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRunMeta___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 198, 37, 218, 35, 42, 219, 1)}};
static const lean_object* l_Lean_Fmt_fmtRunMeta___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRunMeta___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunMeta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunMeta___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtRunMeta"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(36, 128, 125, 34, 205, 102, 228, 5)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtReduceConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceConfig"};
static const lean_object* l_Lean_Fmt_fmtReduceConfig___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtReduceConfig___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtReduceConfig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtReduceConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtReduceConfig___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtReduceConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(96, 253, 130, 239, 111, 41, 58, 114)}};
static const lean_object* l_Lean_Fmt_fmtReduceConfig___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtReduceConfig___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceConfig___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtReduceCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceCmd"};
static const lean_object* l_Lean_Fmt_fmtReduceCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtReduceCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtReduceCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtReduceCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtReduceCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtReduceCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 70, 101, 28, 121, 166, 124, 59)}};
static const lean_object* l_Lean_Fmt_fmtReduceCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtReduceCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtReduceCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 94, 246, 94, 60, 196, 27, 38)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSetLibrarySuggestions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "setLibrarySuggestionsCmd"};
static const lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSetLibrarySuggestions___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSetLibrarySuggestions___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 118, 147, 72, 144, 22, 225, 39)}};
static const lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtSetLibrarySuggestions"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 44, 155, 129, 57, 14, 111, 180)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "discrTreeKeyCmd"};
static const lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 219, 125, 248, 144, 53, 202, 0)}};
static const lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtDiscrTreeKeyCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 123, 42, 243, 17, 201, 173, 85)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "discrTreeSimpKeyCmd"};
static const lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 149, 220, 6, 67, 233, 242, 209)}};
static const lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtDiscrTreeSimpKeyCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 135, 146, 65, 92, 133, 151, 18)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSeal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "commandSeal__"};
static const lean_object* l_Lean_Fmt_fmtSeal___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSeal___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSeal___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSeal___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSeal___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSeal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSeal___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSeal___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 18, 164, 158, 224, 111, 205, 126)}};
static const lean_object* l_Lean_Fmt_fmtSeal___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSeal___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSeal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSeal___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fmtSeal"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 134, 233, 155, 64, 144, 52, 79)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtUnseal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "commandUnseal__"};
static const lean_object* l_Lean_Fmt_fmtUnseal___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnseal___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnseal___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnseal___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnseal___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnseal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnseal___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnseal___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 104, 124, 98, 239, 195, 9, 203)}};
static const lean_object* l_Lean_Fmt_fmtUnseal___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnseal___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnseal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnseal___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtUnseal"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 246, 7, 235, 46, 17, 86, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTimeCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "timeCmd"};
static const lean_object* l_Lean_Fmt_fmtTimeCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTimeCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimeCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeCmd___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTimeCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 30, 11, 88, 214, 137, 225, 32)}};
static const lean_object* l_Lean_Fmt_fmtTimeCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTimeCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTimeCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 3, 149, 13, 62, 97, 126, 71)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCheckTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "checkTactic"};
static const lean_object* l_Lean_Fmt_fmtCheckTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCheckTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCheckTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckTactic___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCheckTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 196, 193, 73, 233, 22, 219, 16)}};
static const lean_object* l_Lean_Fmt_fmtCheckTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCheckTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtCheckTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 105, 151, 74, 186, 78, 116, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCheckTacticFailure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "checkTacticFailure"};
static const lean_object* l_Lean_Fmt_fmtCheckTacticFailure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCheckTacticFailure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCheckTacticFailure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 178, 39, 246, 220, 9, 15, 154)}};
static const lean_object* l_Lean_Fmt_fmtCheckTacticFailure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCheckTacticFailure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTacticFailure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTacticFailure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtCheckTacticFailure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 34, 85, 93, 90, 123, 37, 227)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCheckSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "checkSimp"};
static const lean_object* l_Lean_Fmt_fmtCheckSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCheckSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckSimp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCheckSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 79, 163, 70, 127, 40, 174, 58)}};
static const lean_object* l_Lean_Fmt_fmtCheckSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCheckSimp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtCheckSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 6, 108, 200, 65, 45, 17, 17)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCheckSimpFailure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "checkSimpFailure"};
static const lean_object* l_Lean_Fmt_fmtCheckSimpFailure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCheckSimpFailure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCheckSimpFailure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 64, 91, 201, 12, 111, 199, 188)}};
static const lean_object* l_Lean_Fmt_fmtCheckSimpFailure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCheckSimpFailure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimpFailure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimpFailure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtCheckSimpFailure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 251, 194, 31, 55, 90, 204, 193)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "guardMsgsFilter"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 187, 182, 29, 56, 60, 165, 253)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "guardMsgsFilterSeverity"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(139, 215, 239, 32, 31, 172, 250, 25)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "guardMsgsFilterAction"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsFilter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__4_value),LEAN_SCALAR_PTR_LITERAL(20, 4, 244, 232, 164, 150, 223, 103)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsFilter___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsFilter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGuardMsgsFilter"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 6, 180, 9, 96, 154, 231, 184)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "guardMsgsWhitespace"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 106, 1, 198, 8, 55, 77, 8)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "guardMsgsWhitespaceArg"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 245, 235, 68, 150, 72, 242, 178)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtGuardMsgsWhitespace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 154, 86, 143, 146, 163, 250, 175)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "guardMsgsOrdering"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 53, 236, 42, 85, 133, 64, 61)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "guardMsgsOrderingArg"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__2_value),LEAN_SCALAR_PTR_LITERAL(126, 165, 201, 178, 250, 91, 17, 12)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGuardMsgsOrdering"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 126, 23, 246, 212, 142, 167, 51)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "guardMsgsPositions"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 241, 109, 166, 211, 83, 245, 15)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "guardMsgsPositionsArg"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsPositions___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__2_value),LEAN_SCALAR_PTR_LITERAL(72, 235, 102, 225, 139, 166, 36, 119)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsPositions___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsPositions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGuardMsgsPositions"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 64, 158, 4, 233, 162, 47, 124)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsSubstring___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "guardMsgsSubstring"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsSubstring___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsSubstring___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 68, 193, 70, 193, 109, 117, 133)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGuardMsgsSubstring"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 122, 159, 9, 136, 203, 224, 116)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpecElt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpecElt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "guardMsgsSpecElt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 108, 205, 157, 13, 129, 29, 60)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGuardMsgsSpecElt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 21, 235, 68, 159, 214, 16, 86)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "guardMsgsSpec"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsSpec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsSpec___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsSpec___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 228, 141, 39, 164, 16, 16, 29)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsSpec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsSpec___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsSpec___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsSpec___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGuardMsgsSpec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 117, 134, 186, 87, 5, 137, 28)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "guardMsgsCmd"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 121, 62, 112, 73, 11, 102, 99)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "/--"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-/"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDocComment"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__5_value),LEAN_SCALAR_PTR_LITERAL(198, 24, 108, 32, 4, 238, 127, 124)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__7_value;
static const lean_string_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__8_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__8_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtGuardMsgsCmd___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGuardMsgsCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 63, 75, 33, 31, 200, 61, 100)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardPanicCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "guardPanicCmd"};
static const lean_object* l_Lean_Fmt_fmtGuardPanicCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardPanicCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardPanicCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardPanicCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardPanicCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGuardPanicCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 189, 140, 114, 132, 102, 231, 43)}};
static const lean_object* l_Lean_Fmt_fmtGuardPanicCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardPanicCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardPanicCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardPanicCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGuardPanicCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 234, 31, 103, 186, 98, 38, 12)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInfoTreesCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "infoTreesCmd"};
static const lean_object* l_Lean_Fmt_fmtInfoTreesCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInfoTreesCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtInfoTreesCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInfoTreesCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInfoTreesCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtInfoTreesCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 96, 116, 19, 43, 63, 104, 107)}};
static const lean_object* l_Lean_Fmt_fmtInfoTreesCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInfoTreesCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfoTreesCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfoTreesCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtInfoTreesCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 85, 240, 203, 152, 168, 239, 42)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecParen(lean_object* v_x_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = ((lean_object*)(l_Lean_Fmt_fmtPrecParen___closed__1));
lean_inc(v_x_4_);
v___x_8_ = l_Lean_Syntax_isOfKind(v_x_4_, v___x_7_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_10_; 
lean_dec(v_x_4_);
v___x_9_ = l_Lean_Fmt_Error_partialFormatter;
v___x_10_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v_a_6_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; lean_object* v_lbTk_12_; lean_object* v___x_13_; 
v___x_11_ = lean_unsigned_to_nat(0u);
v_lbTk_12_ = l_Lean_Syntax_getArg(v_x_4_, v___x_11_);
v___x_13_ = l_Lean_Fmt_fmt(v_lbTk_12_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
v_a_15_ = lean_ctor_get(v___x_13_, 1);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_13_, 2);
v___x_16_ = lean_unsigned_to_nat(1u);
v___x_17_ = l_Lean_Syntax_getArg(v_x_4_, v___x_16_);
v___x_18_ = l_Lean_Fmt_fmt(v___x_17_, v_a_5_, v_a_15_);
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; lean_object* v_a_20_; lean_object* v___x_21_; lean_object* v_rbTk_22_; lean_object* v___x_23_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
v_a_20_ = lean_ctor_get(v___x_18_, 1);
lean_inc(v_a_20_);
lean_dec_ref_known(v___x_18_, 2);
v___x_21_ = lean_unsigned_to_nat(2u);
v_rbTk_22_ = l_Lean_Syntax_getArg(v_x_4_, v___x_21_);
lean_dec(v_x_4_);
v___x_23_ = l_Lean_Fmt_fmt(v_rbTk_22_, v_a_5_, v_a_20_);
if (lean_ptr_tag(v___x_23_) == 0)
{
lean_object* v_a_24_; lean_object* v_a_25_; lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_33_; 
v_a_24_ = lean_ctor_get(v___x_23_, 0);
v_a_25_ = lean_ctor_get(v___x_23_, 1);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_23_);
if (v_isSharedCheck_33_ == 0)
{
v___x_27_ = v___x_23_;
v_isShared_28_ = v_isSharedCheck_33_;
goto v_resetjp_26_;
}
else
{
lean_inc(v_a_25_);
lean_inc(v_a_24_);
lean_dec(v___x_23_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_33_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
lean_object* v___x_29_; lean_object* v___x_31_; 
v___x_29_ = l_Lean_Fmt_Layouts_parens(v_a_14_, v_a_19_, v_a_24_);
if (v_isShared_28_ == 0)
{
lean_ctor_set(v___x_27_, 0, v___x_29_);
v___x_31_ = v___x_27_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_32_, 1, v_a_25_);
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
lean_dec(v_a_19_);
lean_dec(v_a_14_);
return v___x_23_;
}
}
else
{
lean_dec(v_a_14_);
lean_dec(v_x_4_);
return v___x_18_;
}
}
else
{
lean_dec(v_x_4_);
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecParen___boxed(lean_object* v_x_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Fmt_fmtPrecParen(v_x_34_, v_a_35_, v_a_36_);
lean_dec_ref(v_a_35_);
return v_res_37_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1(){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_46_ = l_Lean_Fmt_fmtAttribute;
v___x_47_ = ((lean_object*)(l_Lean_Fmt_fmtPrecParen___closed__1));
v___x_48_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___closed__3));
v___x_49_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrecParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_46_, v___x_47_, v___x_48_, v___x_49_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___boxed(lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1();
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
return v_res_53_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddPrec___closed__2(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_box(0);
v___x_61_ = lean_unsigned_to_nat(16u);
v___x_62_ = lean_mk_array(v___x_61_, v___x_60_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddPrec___closed__3(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_63_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__2, &l_Lean_Fmt_fmtAddPrec___closed__2_once, _init_l_Lean_Fmt_fmtAddPrec___closed__2);
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v___x_63_);
return v___x_65_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddPrec___closed__4(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; lean_object* v___x_69_; 
v___x_66_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_67_ = ((lean_object*)(l_Lean_Fmt_fmtAddPrec___closed__1));
v___x_68_ = 0;
v___x_69_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_69_, 0, v___x_67_);
lean_ctor_set(v___x_69_, 1, v___x_66_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*2, v___x_68_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*2 + 1, v___x_68_);
return v___x_69_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddPrec(void){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__4, &l_Lean_Fmt_fmtAddPrec___closed__4_once, _init_l_Lean_Fmt_fmtAddPrec___closed__4);
return v___x_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1(){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_85_ = l_Lean_Fmt_infixFmtAttribute;
v___x_86_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__3));
v___x_87_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___closed__5));
v___x_88_ = l_Lean_Fmt_fmtAddPrec;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_85_, v___x_86_, v___x_87_, v___x_88_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___boxed(lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1();
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
return v_res_92_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSubPrec(void){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__4, &l_Lean_Fmt_fmtAddPrec___closed__4_once, _init_l_Lean_Fmt_fmtAddPrec___closed__4);
return v___x_93_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1(){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_106_ = l_Lean_Fmt_infixFmtAttribute;
v___x_107_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__1));
v___x_108_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___closed__3));
v___x_109_ = l_Lean_Fmt_fmtSubPrec;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_106_, v___x_107_, v___x_108_, v___x_109_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___boxed(lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1();
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
return v_res_113_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtAddPrio(void){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__4, &l_Lean_Fmt_fmtAddPrec___closed__4_once, _init_l_Lean_Fmt_fmtAddPrec___closed__4);
return v___x_114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1(){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_127_ = l_Lean_Fmt_infixFmtAttribute;
v___x_128_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__1));
v___x_129_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___closed__3));
v___x_130_ = l_Lean_Fmt_fmtAddPrio;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_127_, v___x_128_, v___x_129_, v___x_130_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___boxed(lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1();
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
return v_res_134_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSubPrio(void){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__4, &l_Lean_Fmt_fmtAddPrec___closed__4_once, _init_l_Lean_Fmt_fmtAddPrec___closed__4);
return v___x_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1(){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_148_ = l_Lean_Fmt_infixFmtAttribute;
v___x_149_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__1));
v___x_150_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___closed__3));
v___x_151_ = l_Lean_Fmt_fmtSubPrio;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_148_, v___x_149_, v___x_150_, v___x_151_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___boxed(lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1();
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrioParen(lean_object* v_x_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_162_ = ((lean_object*)(l_Lean_Fmt_fmtPrioParen___closed__1));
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
lean_object* v___x_166_; lean_object* v_lbTk_167_; lean_object* v___x_168_; 
v___x_166_ = lean_unsigned_to_nat(0u);
v_lbTk_167_ = l_Lean_Syntax_getArg(v_x_159_, v___x_166_);
v___x_168_ = l_Lean_Fmt_fmt(v_lbTk_167_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; lean_object* v_a_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v_a_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_169_);
v_a_170_ = lean_ctor_get(v___x_168_, 1);
lean_inc(v_a_170_);
lean_dec_ref_known(v___x_168_, 2);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = l_Lean_Syntax_getArg(v_x_159_, v___x_171_);
v___x_173_ = l_Lean_Fmt_fmt(v___x_172_, v_a_160_, v_a_170_);
if (lean_ptr_tag(v___x_173_) == 0)
{
lean_object* v_a_174_; lean_object* v_a_175_; lean_object* v___x_176_; lean_object* v_rbTk_177_; lean_object* v___x_178_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_174_);
v_a_175_ = lean_ctor_get(v___x_173_, 1);
lean_inc(v_a_175_);
lean_dec_ref_known(v___x_173_, 2);
v___x_176_ = lean_unsigned_to_nat(2u);
v_rbTk_177_ = l_Lean_Syntax_getArg(v_x_159_, v___x_176_);
lean_dec(v_x_159_);
v___x_178_ = l_Lean_Fmt_fmt(v_rbTk_177_, v_a_160_, v_a_175_);
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; lean_object* v_a_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_188_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
v_a_180_ = lean_ctor_get(v___x_178_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_188_ == 0)
{
v___x_182_ = v___x_178_;
v_isShared_183_ = v_isSharedCheck_188_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_a_180_);
lean_inc(v_a_179_);
lean_dec(v___x_178_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_188_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_184_ = l_Lean_Fmt_Layouts_parens(v_a_169_, v_a_174_, v_a_179_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_184_);
v___x_186_ = v___x_182_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_a_180_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
else
{
lean_dec(v_a_174_);
lean_dec(v_a_169_);
return v___x_178_;
}
}
else
{
lean_dec(v_a_169_);
lean_dec(v_x_159_);
return v___x_173_;
}
}
else
{
lean_dec(v_x_159_);
return v___x_168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrioParen___boxed(lean_object* v_x_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Fmt_fmtPrioParen(v_x_189_, v_a_190_, v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1(){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_199_ = l_Lean_Fmt_fmtAttribute;
v___x_200_ = ((lean_object*)(l_Lean_Fmt_fmtPrioParen___closed__1));
v___x_201_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___closed__1));
v___x_202_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrioParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_199_, v___x_200_, v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxPostfix(lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_Fmt_fmtPostfixOperator(v_a_207_, v_a_208_, v_a_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxPostfix___boxed(lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Lean_Fmt_fmtStxPostfix(v_a_211_, v_a_212_, v_a_213_);
lean_dec_ref(v_a_212_);
lean_dec(v_a_211_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1(){
_start:
{
lean_object* v___f_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___f_225_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_226_ = l_Lean_Fmt_fmtAttribute;
v___x_227_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__2));
v___x_228_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_226_, v___x_227_, v___x_228_, v___f_225_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___boxed(lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1();
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3(){
_start:
{
lean_object* v___f_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___f_237_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_238_ = l_Lean_Fmt_fmtAttribute;
v___x_239_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___closed__1));
v___x_240_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_238_, v___x_239_, v___x_240_, v___f_237_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___boxed(lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3();
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5(){
_start:
{
lean_object* v___f_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___f_249_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_250_ = l_Lean_Fmt_fmtAttribute;
v___x_251_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___closed__1));
v___x_252_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_250_, v___x_251_, v___x_252_, v___f_249_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___boxed(lean_object* v_a_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5();
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7(){
_start:
{
lean_object* v___f_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___f_261_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_262_ = l_Lean_Fmt_fmtAttribute;
v___x_263_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___closed__1));
v___x_264_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_262_, v___x_263_, v___x_264_, v___f_261_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___boxed(lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7();
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9(){
_start:
{
lean_object* v___f_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___f_273_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_274_ = l_Lean_Fmt_fmtAttribute;
v___x_275_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___closed__1));
v___x_276_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_274_, v___x_275_, v___x_276_, v___f_273_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___boxed(lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9();
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
return v_res_280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11(){
_start:
{
lean_object* v___f_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___f_285_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__0));
v___x_286_ = l_Lean_Fmt_fmtAttribute;
v___x_287_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___closed__1));
v___x_288_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_286_, v___x_287_, v___x_288_, v___f_285_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___boxed(lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11();
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorIdx___impl(uint8_t v_x_293_){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = lean_box(v_x_293_);
v___x_295_ = lean_obj_tag_nat(v___x_294_);
lean_dec(v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorIdx___impl___boxed(lean_object* v_x_296_){
_start:
{
uint8_t v_x_4__boxed_297_; lean_object* v_res_298_; 
v_x_4__boxed_297_ = lean_unbox(v_x_296_);
v_res_298_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorIdx___impl(v_x_4__boxed_297_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___redArg(lean_object* v_k_299_){
_start:
{
lean_inc(v_k_299_);
return v_k_299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___redArg___boxed(lean_object* v_k_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___redArg(v_k_300_);
lean_dec(v_k_300_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim(lean_object* v_motive_302_, lean_object* v_ctorIdx_303_, uint8_t v_t_304_, lean_object* v_h_305_, lean_object* v_k_306_){
_start:
{
lean_inc(v_k_306_);
return v_k_306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim___boxed(lean_object* v_motive_307_, lean_object* v_ctorIdx_308_, lean_object* v_t_309_, lean_object* v_h_310_, lean_object* v_k_311_){
_start:
{
uint8_t v_t_boxed_312_; lean_object* v_res_313_; 
v_t_boxed_312_ = lean_unbox(v_t_309_);
v_res_313_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_ctorElim(v_motive_307_, v_ctorIdx_308_, v_t_boxed_312_, v_h_310_, v_k_311_);
lean_dec(v_k_311_);
lean_dec(v_ctorIdx_308_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___redArg(lean_object* v_empty_314_){
_start:
{
lean_inc(v_empty_314_);
return v_empty_314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___redArg___boxed(lean_object* v_empty_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___redArg(v_empty_315_);
lean_dec(v_empty_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim(lean_object* v_motive_317_, uint8_t v_t_318_, lean_object* v_h_319_, lean_object* v_empty_320_){
_start:
{
lean_inc(v_empty_320_);
return v_empty_320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim___boxed(lean_object* v_motive_321_, lean_object* v_t_322_, lean_object* v_h_323_, lean_object* v_empty_324_){
_start:
{
uint8_t v_t_boxed_325_; lean_object* v_res_326_; 
v_t_boxed_325_ = lean_unbox(v_t_322_);
v_res_326_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_empty_elim(v_motive_321_, v_t_boxed_325_, v_h_323_, v_empty_324_);
lean_dec(v_empty_324_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___redArg(lean_object* v_endsInNonIdent_327_){
_start:
{
lean_inc(v_endsInNonIdent_327_);
return v_endsInNonIdent_327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___redArg___boxed(lean_object* v_endsInNonIdent_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___redArg(v_endsInNonIdent_328_);
lean_dec(v_endsInNonIdent_328_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim(lean_object* v_motive_330_, uint8_t v_t_331_, lean_object* v_h_332_, lean_object* v_endsInNonIdent_333_){
_start:
{
lean_inc(v_endsInNonIdent_333_);
return v_endsInNonIdent_333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim___boxed(lean_object* v_motive_334_, lean_object* v_t_335_, lean_object* v_h_336_, lean_object* v_endsInNonIdent_337_){
_start:
{
uint8_t v_t_boxed_338_; lean_object* v_res_339_; 
v_t_boxed_338_ = lean_unbox(v_t_335_);
v_res_339_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInNonIdent_elim(v_motive_334_, v_t_boxed_338_, v_h_336_, v_endsInNonIdent_337_);
lean_dec(v_endsInNonIdent_337_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___redArg(lean_object* v_endsInIdent_340_){
_start:
{
lean_inc(v_endsInIdent_340_);
return v_endsInIdent_340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___redArg___boxed(lean_object* v_endsInIdent_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___redArg(v_endsInIdent_341_);
lean_dec(v_endsInIdent_341_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim(lean_object* v_motive_343_, uint8_t v_t_344_, lean_object* v_h_345_, lean_object* v_endsInIdent_346_){
_start:
{
lean_inc(v_endsInIdent_346_);
return v_endsInIdent_346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim___boxed(lean_object* v_motive_347_, lean_object* v_t_348_, lean_object* v_h_349_, lean_object* v_endsInIdent_350_){
_start:
{
uint8_t v_t_boxed_351_; lean_object* v_res_352_; 
v_t_boxed_351_ = lean_unbox(v_t_348_);
v_res_352_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_EndsInIdent_endsInIdent_elim(v_motive_347_, v_t_boxed_351_, v_h_349_, v_endsInIdent_350_);
lean_dec(v_endsInIdent_350_);
return v_res_352_;
}
}
static uint8_t _init_l_Lean_Fmt_instInhabitedEndsInIdent_default(void){
_start:
{
uint8_t v___x_353_; 
v___x_353_ = 0;
return v___x_353_;
}
}
static uint8_t _init_l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instInhabitedEndsInIdent(void){
_start:
{
uint8_t v___x_354_; 
v___x_354_ = 0;
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(uint8_t v_a_355_){
_start:
{
switch(v_a_355_)
{
case 0:
{
lean_object* v___x_356_; 
v___x_356_ = lean_unsigned_to_nat(0u);
return v___x_356_;
}
case 1:
{
lean_object* v___x_357_; 
v___x_357_ = lean_unsigned_to_nat(2u);
return v___x_357_;
}
case 2:
{
lean_object* v___x_358_; 
v___x_358_ = lean_unsigned_to_nat(1u);
return v___x_358_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio___boxed(lean_object* v_a_359_){
_start:
{
uint8_t v_a_34__boxed_360_; lean_object* v_res_361_; 
v_a_34__boxed_360_ = lean_unbox(v_a_359_);
v_res_361_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(v_a_34__boxed_360_);
return v_res_361_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0(uint8_t v_a_362_, uint8_t v_b_363_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(v_b_363_);
v___x_365_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(v_a_362_);
v___x_366_ = lean_nat_dec_le(v___x_364_, v___x_365_);
lean_dec(v___x_365_);
lean_dec(v___x_364_);
if (v___x_366_ == 0)
{
return v_b_363_;
}
else
{
return v_a_362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0___boxed(lean_object* v_a_367_, lean_object* v_b_368_){
_start:
{
uint8_t v_a_boxed_369_; uint8_t v_b_boxed_370_; uint8_t v_res_371_; lean_object* v_r_372_; 
v_a_boxed_369_ = lean_unbox(v_a_367_);
v_b_boxed_370_ = lean_unbox(v_b_368_);
v_res_371_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent___lam__0(v_a_boxed_369_, v_b_boxed_370_);
v_r_372_ = lean_box(v_res_371_);
return v_r_372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1(lean_object* v_as_375_, size_t v_i_376_, size_t v_stop_377_, lean_object* v_b_378_){
_start:
{
lean_object* v___y_380_; uint8_t v___x_384_; 
v___x_384_ = lean_usize_dec_eq(v_i_376_, v_stop_377_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_385_ = lean_array_uget_borrowed(v_as_375_, v_i_376_);
v___x_386_ = lean_unbox(v___x_385_);
if (v___x_386_ == 0)
{
v___y_380_ = v_b_378_;
goto v___jp_379_;
}
else
{
lean_object* v___x_387_; 
lean_inc(v___x_385_);
v___x_387_ = lean_array_push(v_b_378_, v___x_385_);
v___y_380_ = v___x_387_;
goto v___jp_379_;
}
}
else
{
return v_b_378_;
}
v___jp_379_:
{
size_t v___x_381_; size_t v___x_382_; 
v___x_381_ = ((size_t)1ULL);
v___x_382_ = lean_usize_add(v_i_376_, v___x_381_);
v_i_376_ = v___x_382_;
v_b_378_ = v___y_380_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1___boxed(lean_object* v_as_388_, lean_object* v_i_389_, lean_object* v_stop_390_, lean_object* v_b_391_){
_start:
{
size_t v_i_boxed_392_; size_t v_stop_boxed_393_; lean_object* v_res_394_; 
v_i_boxed_392_ = lean_unbox_usize(v_i_389_);
lean_dec(v_i_389_);
v_stop_boxed_393_ = lean_unbox_usize(v_stop_390_);
lean_dec(v_stop_390_);
v_res_394_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1(v_as_388_, v_i_boxed_392_, v_stop_boxed_393_, v_b_391_);
lean_dec_ref(v_as_388_);
return v_res_394_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3(lean_object* v_as_395_, size_t v_i_396_, size_t v_stop_397_, uint8_t v_b_398_){
_start:
{
uint8_t v___y_400_; uint8_t v___x_404_; 
v___x_404_ = lean_usize_dec_eq(v_i_396_, v_stop_397_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; uint8_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_405_ = lean_array_uget_borrowed(v_as_395_, v_i_396_);
v___x_406_ = lean_unbox(v___x_405_);
v___x_407_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(v___x_406_);
v___x_408_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instMaxEndsInIdent_prio(v_b_398_);
v___x_409_ = lean_nat_dec_le(v___x_407_, v___x_408_);
lean_dec(v___x_408_);
lean_dec(v___x_407_);
if (v___x_409_ == 0)
{
uint8_t v___x_410_; 
v___x_410_ = lean_unbox(v___x_405_);
v___y_400_ = v___x_410_;
goto v___jp_399_;
}
else
{
v___y_400_ = v_b_398_;
goto v___jp_399_;
}
}
else
{
return v_b_398_;
}
v___jp_399_:
{
size_t v___x_401_; size_t v___x_402_; 
v___x_401_ = ((size_t)1ULL);
v___x_402_ = lean_usize_add(v_i_396_, v___x_401_);
v_i_396_ = v___x_402_;
v_b_398_ = v___y_400_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3___boxed(lean_object* v_as_411_, lean_object* v_i_412_, lean_object* v_stop_413_, lean_object* v_b_414_){
_start:
{
size_t v_i_boxed_415_; size_t v_stop_boxed_416_; uint8_t v_b_boxed_417_; uint8_t v_res_418_; lean_object* v_r_419_; 
v_i_boxed_415_ = lean_unbox_usize(v_i_412_);
lean_dec(v_i_412_);
v_stop_boxed_416_ = lean_unbox_usize(v_stop_413_);
lean_dec(v_stop_413_);
v_b_boxed_417_ = lean_unbox(v_b_414_);
v_res_418_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3(v_as_411_, v_i_boxed_415_, v_stop_boxed_416_, v_b_boxed_417_);
lean_dec_ref(v_as_411_);
v_r_419_ = lean_box(v_res_418_);
return v_r_419_;
}
}
LEAN_EXPORT uint8_t l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg(lean_object* v_arr_420_){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_array_fget_borrowed(v_arr_420_, v___x_421_);
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = lean_array_get_size(v_arr_420_);
v___x_425_ = lean_nat_dec_lt(v___x_423_, v___x_424_);
if (v___x_425_ == 0)
{
uint8_t v___x_426_; 
v___x_426_ = lean_unbox(v___x_422_);
return v___x_426_;
}
else
{
size_t v___x_427_; size_t v___x_428_; uint8_t v___x_429_; uint8_t v___x_430_; 
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_of_nat(v___x_424_);
v___x_429_ = lean_unbox(v___x_422_);
v___x_430_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2_spec__3(v_arr_420_, v___x_427_, v___x_428_, v___x_429_);
return v___x_430_;
}
}
}
LEAN_EXPORT lean_object* l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg___boxed(lean_object* v_arr_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg(v_arr_431_);
lean_dec_ref(v_arr_431_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT lean_object* l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2(lean_object* v_arr_434_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_435_ = lean_array_get_size(v_arr_434_);
v___x_436_ = lean_unsigned_to_nat(0u);
v___x_437_ = lean_nat_dec_eq(v___x_435_, v___x_436_);
if (v___x_437_ == 0)
{
uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_438_ = l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg(v_arr_434_);
v___x_439_ = lean_box(v___x_438_);
v___x_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
else
{
lean_object* v___x_441_; 
v___x_441_ = lean_box(0);
return v___x_441_;
}
}
}
LEAN_EXPORT lean_object* l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2___boxed(lean_object* v_arr_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2(v_arr_442_);
lean_dec_ref(v_arr_442_);
return v_res_443_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent(lean_object* v_a_449_){
_start:
{
lean_object* v___y_451_; 
switch(lean_obj_tag(v_a_449_))
{
case 0:
{
uint8_t v___x_459_; 
v___x_459_ = 0;
return v___x_459_;
}
case 1:
{
lean_object* v_kind_460_; lean_object* v_args_461_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v_kind_460_ = lean_ctor_get(v_a_449_, 1);
lean_inc(v_kind_460_);
v_args_461_ = lean_ctor_get(v_a_449_, 2);
lean_inc_ref(v_args_461_);
lean_dec_ref_known(v_a_449_, 3);
v___x_462_ = lean_array_get_size(v_args_461_);
v___x_463_ = lean_unsigned_to_nat(0u);
v___x_464_ = lean_nat_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__1));
v___x_466_ = lean_name_eq(v_kind_460_, v___x_465_);
lean_dec(v_kind_460_);
if (v___x_466_ == 0)
{
size_t v_sz_467_; size_t v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v_sz_467_ = lean_array_size(v_args_461_);
v___x_468_ = ((size_t)0ULL);
v___x_469_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0(v_sz_467_, v___x_468_, v_args_461_);
v___x_470_ = lean_array_get_size(v___x_469_);
v___x_471_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___closed__2));
v___x_472_ = lean_nat_dec_lt(v___x_463_, v___x_470_);
if (v___x_472_ == 0)
{
lean_dec_ref(v___x_469_);
v___y_451_ = v___x_471_;
goto v___jp_450_;
}
else
{
size_t v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_usize_of_nat(v___x_470_);
v___x_474_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__1(v___x_469_, v___x_468_, v___x_473_, v___x_471_);
lean_dec_ref(v___x_469_);
v___y_451_ = v___x_474_;
goto v___jp_450_;
}
}
else
{
size_t v_sz_475_; size_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v_sz_475_ = lean_array_size(v_args_461_);
v___x_476_ = ((size_t)0ULL);
v___x_477_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0(v_sz_475_, v___x_476_, v_args_461_);
v___x_478_ = l_Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2(v___x_477_);
lean_dec_ref(v___x_477_);
if (!lean_is_scalar(v___x_478_))
{
lean_object* v_val_480_; uint8_t v___x_481_; 
v_val_480_ = lean_ctor_get(v___x_478_, 0);
lean_inc(v_val_480_);
lean_dec_ref_known(v___x_478_, 1);
v___x_481_ = lean_unbox(v_val_480_);
lean_dec(v_val_480_);
return v___x_481_;
}
else
{
uint8_t v___x_479_; 
v___x_479_ = 0;
return v___x_479_;
}
}
}
else
{
uint8_t v___x_482_; 
lean_dec_ref(v_args_461_);
lean_dec(v_kind_460_);
v___x_482_ = 0;
return v___x_482_;
}
}
case 2:
{
uint8_t v___x_483_; 
lean_dec_ref_known(v_a_449_, 2);
v___x_483_ = 1;
return v___x_483_;
}
case 3:
{
uint8_t v___x_484_; 
lean_dec_ref_known(v_a_449_, 4);
v___x_484_ = 2;
return v___x_484_;
}
default: LEAN_UNREACHABLE();
}
v___jp_450_:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_452_ = lean_array_get_size(v___y_451_);
v___x_453_ = lean_unsigned_to_nat(1u);
v___x_454_ = lean_nat_sub(v___x_452_, v___x_453_);
v___x_455_ = lean_nat_dec_lt(v___x_454_, v___x_452_);
if (v___x_455_ == 0)
{
uint8_t v___x_456_; 
lean_dec(v___x_454_);
lean_dec_ref(v___y_451_);
v___x_456_ = 0;
return v___x_456_;
}
else
{
lean_object* v___x_457_; uint8_t v___x_458_; 
v___x_457_ = lean_array_fget(v___y_451_, v___x_454_);
lean_dec(v___x_454_);
lean_dec_ref(v___y_451_);
v___x_458_ = lean_unbox(v___x_457_);
lean_dec(v___x_457_);
return v___x_458_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0(size_t v_sz_485_, size_t v_i_486_, lean_object* v_bs_487_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = lean_usize_dec_lt(v_i_486_, v_sz_485_);
if (v___x_488_ == 0)
{
return v_bs_487_;
}
else
{
lean_object* v_v_489_; lean_object* v___x_490_; lean_object* v_bs_x27_491_; uint8_t v___x_492_; size_t v___x_493_; size_t v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v_v_489_ = lean_array_uget(v_bs_487_, v_i_486_);
v___x_490_ = lean_unsigned_to_nat(0u);
v_bs_x27_491_ = lean_array_uset(v_bs_487_, v_i_486_, v___x_490_);
v___x_492_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent(v_v_489_);
v___x_493_ = ((size_t)1ULL);
v___x_494_ = lean_usize_add(v_i_486_, v___x_493_);
v___x_495_ = lean_box(v___x_492_);
v___x_496_ = lean_array_uset(v_bs_x27_491_, v_i_486_, v___x_495_);
v_i_486_ = v___x_494_;
v_bs_487_ = v___x_496_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0___boxed(lean_object* v_sz_498_, lean_object* v_i_499_, lean_object* v_bs_500_){
_start:
{
size_t v_sz_boxed_501_; size_t v_i_boxed_502_; lean_object* v_res_503_; 
v_sz_boxed_501_ = lean_unbox_usize(v_sz_498_);
lean_dec(v_sz_498_);
v_i_boxed_502_ = lean_unbox_usize(v_i_499_);
lean_dec(v_i_499_);
v_res_503_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__0(v_sz_boxed_501_, v_i_boxed_502_, v_bs_500_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent___boxed(lean_object* v_a_504_){
_start:
{
uint8_t v_res_505_; lean_object* v_r_506_; 
v_res_505_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent(v_a_504_);
v_r_506_ = lean_box(v_res_505_);
return v_r_506_;
}
}
LEAN_EXPORT uint8_t l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2(lean_object* v_arr_507_, lean_object* v_h_508_){
_start:
{
uint8_t v___x_509_; 
v___x_509_ = l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___redArg(v_arr_507_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2___boxed(lean_object* v_arr_510_, lean_object* v_h_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Array_max___at___00Array_max_x3f___at___00__private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent_spec__2_spec__2(v_arr_510_, v_h_511_);
lean_dec_ref(v_arr_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxOptional(lean_object* v_stx_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_517_ = l_Lean_Syntax_getNumArgs(v_stx_514_);
v___x_518_ = lean_unsigned_to_nat(2u);
v___x_519_ = lean_nat_dec_eq(v___x_517_, v___x_518_);
lean_dec(v___x_517_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = l_Lean_Fmt_Error_partialFormatter;
v___x_521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
lean_ctor_set(v___x_521_, 1, v_a_516_);
return v___x_521_;
}
else
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_unsigned_to_nat(0u);
v___x_523_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_514_, v___x_522_, v_a_516_);
if (lean_ptr_tag(v___x_523_) == 0)
{
lean_object* v_a_524_; lean_object* v_a_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_524_);
v_a_525_ = lean_ctor_get(v___x_523_, 1);
lean_inc(v_a_525_);
lean_dec_ref_known(v___x_523_, 2);
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_514_, v___x_526_, v_a_525_);
if (lean_ptr_tag(v___x_527_) == 0)
{
lean_object* v_a_528_; lean_object* v_a_529_; uint8_t v___x_530_; lean_object* v___x_531_; 
v_a_528_ = lean_ctor_get(v___x_527_, 0);
lean_inc(v_a_528_);
v_a_529_ = lean_ctor_get(v___x_527_, 1);
lean_inc(v_a_529_);
lean_dec_ref_known(v___x_527_, 2);
lean_inc(v_a_524_);
v___x_530_ = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional_endsInIdent(v_a_524_);
v___x_531_ = l_Lean_Fmt_fmt(v_a_524_, v_a_515_, v_a_529_);
if (lean_ptr_tag(v___x_531_) == 0)
{
lean_object* v_a_532_; lean_object* v_a_533_; lean_object* v___x_534_; 
v_a_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_a_532_);
v_a_533_ = lean_ctor_get(v___x_531_, 1);
lean_inc(v_a_533_);
lean_dec_ref_known(v___x_531_, 2);
v___x_534_ = l_Lean_Fmt_fmt(v_a_528_, v_a_515_, v_a_533_);
if (lean_ptr_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_548_; 
v_a_535_ = lean_ctor_get(v___x_534_, 0);
v_a_536_ = lean_ctor_get(v___x_534_, 1);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_548_ == 0)
{
v___x_538_ = v___x_534_;
v_isShared_539_ = v_isSharedCheck_548_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_inc(v_a_535_);
lean_dec(v___x_534_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_548_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
uint8_t v___y_541_; 
if (v___x_530_ == 2)
{
uint8_t v___x_546_; 
v___x_546_ = 1;
v___y_541_ = v___x_546_;
goto v___jp_540_;
}
else
{
uint8_t v___x_547_; 
v___x_547_ = 0;
v___y_541_ = v___x_547_;
goto v___jp_540_;
}
v___jp_540_:
{
lean_object* v___x_542_; lean_object* v___x_544_; 
v___x_542_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_532_, v_a_535_, v___y_541_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 0, v___x_542_);
v___x_544_ = v___x_538_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_542_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_a_536_);
v___x_544_ = v_reuseFailAlloc_545_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
return v___x_544_;
}
}
}
}
else
{
lean_dec(v_a_532_);
return v___x_534_;
}
}
else
{
lean_dec(v_a_528_);
return v___x_531_;
}
}
else
{
lean_object* v_a_549_; lean_object* v_a_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_557_; 
lean_dec(v_a_524_);
v_a_549_ = lean_ctor_get(v___x_527_, 0);
v_a_550_ = lean_ctor_get(v___x_527_, 1);
v_isSharedCheck_557_ = !lean_is_exclusive(v___x_527_);
if (v_isSharedCheck_557_ == 0)
{
v___x_552_ = v___x_527_;
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_a_550_);
lean_inc(v_a_549_);
lean_dec(v___x_527_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_555_; 
if (v_isShared_553_ == 0)
{
v___x_555_ = v___x_552_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_a_549_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_a_550_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
}
else
{
lean_object* v_a_558_; lean_object* v_a_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_566_; 
v_a_558_ = lean_ctor_get(v___x_523_, 0);
v_a_559_ = lean_ctor_get(v___x_523_, 1);
v_isSharedCheck_566_ = !lean_is_exclusive(v___x_523_);
if (v_isSharedCheck_566_ == 0)
{
v___x_561_ = v___x_523_;
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_a_559_);
lean_inc(v_a_558_);
lean_dec(v___x_523_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_564_; 
if (v_isShared_562_ == 0)
{
v___x_564_ = v___x_561_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v_a_558_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v_a_559_);
v___x_564_ = v_reuseFailAlloc_565_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
return v___x_564_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxOptional___boxed(lean_object* v_stx_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Lean_Fmt_fmtStxOptional(v_stx_567_, v_a_568_, v_a_569_);
lean_dec_ref(v_a_568_);
lean_dec(v_stx_567_);
return v_res_570_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1(){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_580_ = l_Lean_Fmt_fmtAttribute;
v___x_581_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__1));
v___x_582_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___closed__3));
v___x_583_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStxOptional___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_580_, v___x_581_, v___x_582_, v___x_583_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___boxed(lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1();
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxNotFollowedBy(lean_object* v_x_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v___x_594_; uint8_t v___x_595_; 
v___x_594_ = ((lean_object*)(l_Lean_Fmt_fmtStxNotFollowedBy___closed__1));
lean_inc(v_x_591_);
v___x_595_ = l_Lean_Syntax_isOfKind(v_x_591_, v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; 
lean_dec(v_x_591_);
v___x_596_ = l_Lean_Fmt_Error_partialFormatter;
v___x_597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
lean_ctor_set(v___x_597_, 1, v_a_593_);
return v___x_597_;
}
else
{
lean_object* v___x_598_; lean_object* v_notTk_599_; lean_object* v___x_600_; 
v___x_598_ = lean_unsigned_to_nat(0u);
v_notTk_599_ = l_Lean_Syntax_getArg(v_x_591_, v___x_598_);
v___x_600_ = l_Lean_Fmt_fmt(v_notTk_599_, v_a_592_, v_a_593_);
if (lean_ptr_tag(v___x_600_) == 0)
{
lean_object* v_a_601_; lean_object* v_a_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_601_);
v_a_602_ = lean_ctor_get(v___x_600_, 1);
lean_inc(v_a_602_);
lean_dec_ref_known(v___x_600_, 2);
v___x_603_ = lean_unsigned_to_nat(1u);
v___x_604_ = l_Lean_Syntax_getArg(v_x_591_, v___x_603_);
lean_dec(v_x_591_);
v___x_605_ = l_Lean_Fmt_fmt(v___x_604_, v_a_592_, v_a_602_);
if (lean_ptr_tag(v___x_605_) == 0)
{
lean_object* v_a_606_; lean_object* v_a_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_616_; 
v_a_606_ = lean_ctor_get(v___x_605_, 0);
v_a_607_ = lean_ctor_get(v___x_605_, 1);
v_isSharedCheck_616_ = !lean_is_exclusive(v___x_605_);
if (v_isSharedCheck_616_ == 0)
{
v___x_609_ = v___x_605_;
v_isShared_610_ = v_isSharedCheck_616_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_a_607_);
lean_inc(v_a_606_);
lean_dec(v___x_605_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_616_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
uint8_t v___x_611_; lean_object* v___x_612_; lean_object* v___x_614_; 
v___x_611_ = 1;
v___x_612_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_601_, v_a_606_, v___x_611_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___x_612_);
v___x_614_ = v___x_609_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_612_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_a_607_);
v___x_614_ = v_reuseFailAlloc_615_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
return v___x_614_;
}
}
}
else
{
lean_dec(v_a_601_);
return v___x_605_;
}
}
else
{
lean_dec(v_x_591_);
return v___x_600_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStxNotFollowedBy___boxed(lean_object* v_x_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Lean_Fmt_fmtStxNotFollowedBy(v_x_617_, v_a_618_, v_a_619_);
lean_dec_ref(v_a_618_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1(){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_627_ = l_Lean_Fmt_fmtAttribute;
v___x_628_ = ((lean_object*)(l_Lean_Fmt_fmtStxNotFollowedBy___closed__1));
v___x_629_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___closed__1));
v___x_630_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStxNotFollowedBy___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_627_, v___x_628_, v___x_629_, v___x_630_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___boxed(lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1();
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
return v_res_634_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtStxOrelse___closed__2(void){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; uint8_t v___x_642_; lean_object* v___x_643_; 
v___x_640_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_641_ = ((lean_object*)(l_Lean_Fmt_fmtStxOrelse___closed__1));
v___x_642_ = 0;
v___x_643_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_640_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*2, v___x_642_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*2 + 1, v___x_642_);
return v___x_643_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtStxOrelse(void){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = lean_obj_once(&l_Lean_Fmt_fmtStxOrelse___closed__2, &l_Lean_Fmt_fmtStxOrelse___closed__2_once, _init_l_Lean_Fmt_fmtStxOrelse___closed__2);
return v___x_644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1(){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_654_ = l_Lean_Fmt_infixFmtAttribute;
v___x_655_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__1));
v___x_656_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___closed__3));
v___x_657_ = l_Lean_Fmt_fmtStxOrelse;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_654_, v___x_655_, v___x_656_, v___x_657_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___boxed(lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1();
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNot(lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_Lean_Fmt_fmtPrefixOperator(v_a_662_, v_a_663_, v_a_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNot___boxed(lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Lean_Fmt_fmtTermNot(v_a_666_, v_a_667_, v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
return v_res_669_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1(){
_start:
{
lean_object* v___f_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___f_680_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__0));
v___x_681_ = l_Lean_Fmt_fmtAttribute;
v___x_682_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__2));
v___x_683_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_681_, v___x_682_, v___x_683_, v___f_680_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___boxed(lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1();
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3(){
_start:
{
lean_object* v___f_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___f_692_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__0));
v___x_693_ = l_Lean_Fmt_fmtAttribute;
v___x_694_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___closed__1));
v___x_695_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_693_, v___x_694_, v___x_695_, v___f_692_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___boxed(lean_object* v_a_698_){
_start:
{
lean_object* v_res_699_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3();
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNeg(lean_object* v_x_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___x_709_; uint8_t v___x_710_; 
v___x_709_ = ((lean_object*)(l_Lean_Fmt_fmtTermNeg___closed__1));
lean_inc(v_x_706_);
v___x_710_ = l_Lean_Syntax_isOfKind(v_x_706_, v___x_709_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; lean_object* v___x_712_; 
lean_dec(v_x_706_);
v___x_711_ = l_Lean_Fmt_Error_partialFormatter;
v___x_712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
lean_ctor_set(v___x_712_, 1, v_a_708_);
return v___x_712_;
}
else
{
lean_object* v___x_713_; lean_object* v_negTk_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_713_ = lean_unsigned_to_nat(0u);
v_negTk_714_ = l_Lean_Syntax_getArg(v_x_706_, v___x_713_);
v___x_715_ = lean_unsigned_to_nat(1u);
v___x_716_ = l_Lean_Syntax_getArg(v_x_706_, v___x_715_);
lean_dec(v_x_706_);
v___x_717_ = ((lean_object*)(l_Lean_Fmt_fmtTermNeg___closed__3));
lean_inc(v___x_716_);
v___x_718_ = l_Lean_Syntax_isOfKind(v___x_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; 
v___x_719_ = l_Lean_Fmt_fmt(v_negTk_714_, v_a_707_, v_a_708_);
if (lean_ptr_tag(v___x_719_) == 0)
{
lean_object* v_a_720_; lean_object* v_a_721_; lean_object* v___x_722_; 
v_a_720_ = lean_ctor_get(v___x_719_, 0);
lean_inc(v_a_720_);
v_a_721_ = lean_ctor_get(v___x_719_, 1);
lean_inc(v_a_721_);
lean_dec_ref_known(v___x_719_, 2);
v___x_722_ = l_Lean_Fmt_fmt(v___x_716_, v_a_707_, v_a_721_);
if (lean_ptr_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; lean_object* v_a_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_733_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
v_a_724_ = lean_ctor_get(v___x_722_, 1);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_733_ == 0)
{
v___x_726_ = v___x_722_;
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_a_724_);
lean_inc(v_a_723_);
lean_dec(v___x_722_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
uint8_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_728_ = 1;
v___x_729_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_720_, v_a_723_, v___x_728_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_729_);
v___x_731_ = v___x_726_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_a_724_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
else
{
lean_dec(v_a_720_);
return v___x_722_;
}
}
else
{
lean_dec(v___x_716_);
return v___x_719_;
}
}
else
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_Fmt_fmt(v_negTk_714_, v_a_707_, v_a_708_);
if (lean_ptr_tag(v___x_734_) == 0)
{
lean_object* v_a_735_; lean_object* v_a_736_; lean_object* v___x_737_; 
v_a_735_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_a_735_);
v_a_736_ = lean_ctor_get(v___x_734_, 1);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_734_, 2);
v___x_737_ = l_Lean_Fmt_fmt(v___x_716_, v_a_707_, v_a_736_);
if (lean_ptr_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v_a_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_748_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
v_a_739_ = lean_ctor_get(v___x_737_, 1);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_748_ == 0)
{
v___x_741_ = v___x_737_;
v_isShared_742_ = v_isSharedCheck_748_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_a_739_);
lean_inc(v_a_738_);
lean_dec(v___x_737_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_748_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
uint8_t v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_743_ = 0;
v___x_744_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_735_, v_a_738_, v___x_743_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_744_);
v___x_746_ = v___x_741_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_a_739_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
else
{
lean_dec(v_a_735_);
return v___x_737_;
}
}
else
{
lean_dec(v___x_716_);
return v___x_734_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermNeg___boxed(lean_object* v_x_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Lean_Fmt_fmtTermNeg(v_x_749_, v_a_750_, v_a_751_);
lean_dec_ref(v_a_750_);
return v_res_752_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1(){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_759_ = l_Lean_Fmt_fmtAttribute;
v___x_760_ = ((lean_object*)(l_Lean_Fmt_fmtTermNeg___closed__1));
v___x_761_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___closed__1));
v___x_762_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermNeg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_759_, v___x_760_, v___x_761_, v___x_762_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___boxed(lean_object* v_a_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1();
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermInv(lean_object* v_x_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = ((lean_object*)(l_Lean_Fmt_fmtTermInv___closed__1));
lean_inc(v_x_770_);
v___x_774_ = l_Lean_Syntax_isOfKind(v_x_770_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___x_776_; 
lean_dec(v_x_770_);
v___x_775_ = l_Lean_Fmt_Error_partialFormatter;
v___x_776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_776_, 0, v___x_775_);
lean_ctor_set(v___x_776_, 1, v_a_772_);
return v___x_776_;
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = lean_unsigned_to_nat(0u);
v___x_778_ = l_Lean_Syntax_getArg(v_x_770_, v___x_777_);
v___x_779_ = l_Lean_Fmt_fmt(v___x_778_, v_a_771_, v_a_772_);
if (lean_ptr_tag(v___x_779_) == 0)
{
lean_object* v_a_780_; lean_object* v_a_781_; lean_object* v___x_782_; lean_object* v_invTk_783_; lean_object* v___x_784_; 
v_a_780_ = lean_ctor_get(v___x_779_, 0);
lean_inc(v_a_780_);
v_a_781_ = lean_ctor_get(v___x_779_, 1);
lean_inc(v_a_781_);
lean_dec_ref_known(v___x_779_, 2);
v___x_782_ = lean_unsigned_to_nat(1u);
v_invTk_783_ = l_Lean_Syntax_getArg(v_x_770_, v___x_782_);
lean_dec(v_x_770_);
v___x_784_ = l_Lean_Fmt_fmt(v_invTk_783_, v_a_771_, v_a_781_);
if (lean_ptr_tag(v___x_784_) == 0)
{
lean_object* v_a_785_; lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_797_; 
v_a_785_ = lean_ctor_get(v___x_784_, 0);
v_a_786_ = lean_ctor_get(v___x_784_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_797_ == 0)
{
v___x_788_ = v___x_784_;
v_isShared_789_ = v_isSharedCheck_797_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_inc(v_a_785_);
lean_dec(v___x_784_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_797_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
uint8_t v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_790_ = 0;
v___x_791_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_780_, v_a_785_, v___x_790_);
v___x_792_ = 0;
v___x_793_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_791_, v___x_792_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 0, v___x_793_);
v___x_795_ = v___x_788_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_a_786_);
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
lean_dec(v_a_780_);
return v___x_784_;
}
}
else
{
lean_dec(v_x_770_);
return v___x_779_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermInv___boxed(lean_object* v_x_798_, lean_object* v_a_799_, lean_object* v_a_800_){
_start:
{
lean_object* v_res_801_; 
v_res_801_ = l_Lean_Fmt_fmtTermInv(v_x_798_, v_a_799_, v_a_800_);
lean_dec_ref(v_a_799_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1(){
_start:
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_808_ = l_Lean_Fmt_fmtAttribute;
v___x_809_ = ((lean_object*)(l_Lean_Fmt_fmtTermInv___closed__1));
v___x_810_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___closed__1));
v___x_811_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermInv___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_808_, v___x_809_, v___x_810_, v___x_811_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___boxed(lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1();
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
return v_res_815_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermMem___closed__2(void){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; lean_object* v___x_823_; 
v___x_820_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_821_ = ((lean_object*)(l_Lean_Fmt_fmtTermMem___closed__1));
v___x_822_ = 0;
v___x_823_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_823_, 0, v___x_821_);
lean_ctor_set(v___x_823_, 1, v___x_820_);
lean_ctor_set_uint8(v___x_823_, sizeof(void*)*2, v___x_822_);
lean_ctor_set_uint8(v___x_823_, sizeof(void*)*2 + 1, v___x_822_);
return v___x_823_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermMem(void){
_start:
{
lean_object* v___x_824_; 
v___x_824_ = lean_obj_once(&l_Lean_Fmt_fmtTermMem___closed__2, &l_Lean_Fmt_fmtTermMem___closed__2_once, _init_l_Lean_Fmt_fmtTermMem___closed__2);
return v___x_824_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1(){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_834_ = l_Lean_Fmt_infixFmtAttribute;
v___x_835_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__1));
v___x_836_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___closed__3));
v___x_837_ = l_Lean_Fmt_fmtTermMem;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_834_, v___x_835_, v___x_836_, v___x_837_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___boxed(lean_object* v_a_840_){
_start:
{
lean_object* v_res_841_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1();
v_res_841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_841_, 0, _res.v0);
}
return v_res_841_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermNotMem(void){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = lean_obj_once(&l_Lean_Fmt_fmtTermMem___closed__2, &l_Lean_Fmt_fmtTermMem___closed__2_once, _init_l_Lean_Fmt_fmtTermMem___closed__2);
return v___x_842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1(){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_852_ = l_Lean_Fmt_infixFmtAttribute;
v___x_853_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__1));
v___x_854_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___closed__3));
v___x_855_ = l_Lean_Fmt_fmtTermNotMem;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_852_, v___x_853_, v___x_854_, v___x_855_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___boxed(lean_object* v_a_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1();
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
return v_res_859_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermLe___closed__2(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; 
v___x_865_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_866_ = ((lean_object*)(l_Lean_Fmt_fmtTermLe___closed__1));
v___x_867_ = 0;
v___x_868_ = 1;
v___x_869_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_869_, 0, v___x_866_);
lean_ctor_set(v___x_869_, 1, v___x_865_);
lean_ctor_set_uint8(v___x_869_, sizeof(void*)*2, v___x_868_);
lean_ctor_set_uint8(v___x_869_, sizeof(void*)*2 + 1, v___x_867_);
return v___x_869_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermLe(void){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = lean_obj_once(&l_Lean_Fmt_fmtTermLe___closed__2, &l_Lean_Fmt_fmtTermLe___closed__2_once, _init_l_Lean_Fmt_fmtTermLe___closed__2);
return v___x_870_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1(){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_880_ = l_Lean_Fmt_infixFmtAttribute;
v___x_881_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__1));
v___x_882_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___closed__3));
v___x_883_ = l_Lean_Fmt_fmtTermLe;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_880_, v___x_881_, v___x_882_, v___x_883_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___boxed(lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1();
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
return v_res_887_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermGe(void){
_start:
{
lean_object* v___x_888_; 
v___x_888_ = lean_obj_once(&l_Lean_Fmt_fmtTermLe___closed__2, &l_Lean_Fmt_fmtTermLe___closed__2_once, _init_l_Lean_Fmt_fmtTermLe___closed__2);
return v___x_888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1(){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_898_ = l_Lean_Fmt_infixFmtAttribute;
v___x_899_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__1));
v___x_900_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___closed__3));
v___x_901_ = l_Lean_Fmt_fmtTermGe;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_898_, v___x_899_, v___x_900_, v___x_901_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___boxed(lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1();
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
return v_res_905_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermAnd___closed__2(void){
_start:
{
lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v___x_913_; lean_object* v___x_914_; 
v___x_911_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_912_ = ((lean_object*)(l_Lean_Fmt_fmtTermAnd___closed__1));
v___x_913_ = 0;
v___x_914_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_914_, 0, v___x_912_);
lean_ctor_set(v___x_914_, 1, v___x_911_);
lean_ctor_set_uint8(v___x_914_, sizeof(void*)*2, v___x_913_);
lean_ctor_set_uint8(v___x_914_, sizeof(void*)*2 + 1, v___x_913_);
return v___x_914_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermAnd(void){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = lean_obj_once(&l_Lean_Fmt_fmtTermAnd___closed__2, &l_Lean_Fmt_fmtTermAnd___closed__2_once, _init_l_Lean_Fmt_fmtTermAnd___closed__2);
return v___x_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1(){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_925_ = l_Lean_Fmt_infixFmtAttribute;
v___x_926_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__1));
v___x_927_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___closed__3));
v___x_928_ = l_Lean_Fmt_fmtTermAnd;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_925_, v___x_926_, v___x_927_, v___x_928_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___boxed(lean_object* v_a_931_){
_start:
{
lean_object* v_res_932_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1();
v_res_932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_932_, 0, _res.v0);
}
return v_res_932_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermOr___closed__2(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; lean_object* v___x_941_; 
v___x_938_ = lean_obj_once(&l_Lean_Fmt_fmtAddPrec___closed__3, &l_Lean_Fmt_fmtAddPrec___closed__3_once, _init_l_Lean_Fmt_fmtAddPrec___closed__3);
v___x_939_ = ((lean_object*)(l_Lean_Fmt_fmtTermOr___closed__1));
v___x_940_ = 0;
v___x_941_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_941_, 0, v___x_939_);
lean_ctor_set(v___x_941_, 1, v___x_938_);
lean_ctor_set_uint8(v___x_941_, sizeof(void*)*2, v___x_940_);
lean_ctor_set_uint8(v___x_941_, sizeof(void*)*2 + 1, v___x_940_);
return v___x_941_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermOr(void){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = lean_obj_once(&l_Lean_Fmt_fmtTermOr___closed__2, &l_Lean_Fmt_fmtTermOr___closed__2_once, _init_l_Lean_Fmt_fmtTermOr___closed__2);
return v___x_942_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1(){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_952_ = l_Lean_Fmt_infixFmtAttribute;
v___x_953_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__1));
v___x_954_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___closed__3));
v___x_955_ = l_Lean_Fmt_fmtTermOr;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_952_, v___x_953_, v___x_954_, v___x_955_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___boxed(lean_object* v_a_958_){
_start:
{
lean_object* v_res_959_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1();
v_res_959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_959_, 0, _res.v0);
}
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg(lean_object* v_deconstruct_x3f_960_, lean_object* v_a_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_fst_964_; lean_object* v_snd_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_1008_; 
v_fst_964_ = lean_ctor_get(v_a_961_, 0);
v_snd_965_ = lean_ctor_get(v_a_961_, 1);
v_isSharedCheck_1008_ = !lean_is_exclusive(v_a_961_);
if (v_isSharedCheck_1008_ == 0)
{
v___x_967_ = v_a_961_;
v_isShared_968_ = v_isSharedCheck_1008_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_snd_965_);
lean_inc(v_fst_964_);
lean_dec(v_a_961_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_1008_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; 
lean_inc_ref(v_deconstruct_x3f_960_);
lean_inc(v_fst_964_);
v___x_969_ = lean_apply_1(v_deconstruct_x3f_960_, v_fst_964_);
if (lean_obj_tag(v___x_969_) == 1)
{
lean_object* v_val_970_; lean_object* v_lhs_971_; lean_object* v_pipeTk_972_; lean_object* v_rhs_973_; lean_object* v___x_974_; 
lean_dec(v_fst_964_);
v_val_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_val_970_);
lean_dec_ref_known(v___x_969_, 1);
v_lhs_971_ = lean_ctor_get(v_val_970_, 0);
lean_inc(v_lhs_971_);
v_pipeTk_972_ = lean_ctor_get(v_val_970_, 1);
lean_inc(v_pipeTk_972_);
v_rhs_973_ = lean_ctor_get(v_val_970_, 2);
lean_inc(v_rhs_973_);
lean_dec(v_val_970_);
v___x_974_ = l_Lean_Fmt_fmt(v_lhs_971_, v___y_962_, v___y_963_);
if (lean_ptr_tag(v___x_974_) == 0)
{
lean_object* v_a_975_; lean_object* v_a_976_; lean_object* v___x_977_; 
v_a_975_ = lean_ctor_get(v___x_974_, 0);
lean_inc(v_a_975_);
v_a_976_ = lean_ctor_get(v___x_974_, 1);
lean_inc(v_a_976_);
lean_dec_ref_known(v___x_974_, 2);
v___x_977_ = l_Lean_Fmt_fmt(v_pipeTk_972_, v___y_962_, v_a_976_);
if (lean_ptr_tag(v___x_977_) == 0)
{
lean_object* v_a_978_; lean_object* v_a_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
v_a_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_a_978_);
v_a_979_ = lean_ctor_get(v___x_977_, 1);
lean_inc(v_a_979_);
lean_dec_ref_known(v___x_977_, 2);
v___x_980_ = lean_array_push(v_snd_965_, v_a_975_);
v___x_981_ = lean_array_push(v___x_980_, v_a_978_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 1, v___x_981_);
lean_ctor_set(v___x_967_, 0, v_rhs_973_);
v___x_983_ = v___x_967_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_rhs_973_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_981_);
v___x_983_ = v_reuseFailAlloc_985_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
v_a_961_ = v___x_983_;
v___y_963_ = v_a_979_;
goto _start;
}
}
else
{
lean_object* v_a_986_; lean_object* v_a_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_994_; 
lean_dec(v_a_975_);
lean_dec(v_rhs_973_);
lean_del_object(v___x_967_);
lean_dec(v_snd_965_);
lean_dec_ref(v_deconstruct_x3f_960_);
v_a_986_ = lean_ctor_get(v___x_977_, 0);
v_a_987_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_994_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_994_ == 0)
{
v___x_989_ = v___x_977_;
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_a_987_);
lean_inc(v_a_986_);
lean_dec(v___x_977_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_992_; 
if (v_isShared_990_ == 0)
{
v___x_992_ = v___x_989_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_a_986_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v_a_987_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
}
}
else
{
lean_object* v_a_995_; lean_object* v_a_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1003_; 
lean_dec(v_rhs_973_);
lean_dec(v_pipeTk_972_);
lean_del_object(v___x_967_);
lean_dec(v_snd_965_);
lean_dec_ref(v_deconstruct_x3f_960_);
v_a_995_ = lean_ctor_get(v___x_974_, 0);
v_a_996_ = lean_ctor_get(v___x_974_, 1);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_974_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_998_ = v___x_974_;
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_a_996_);
lean_inc(v_a_995_);
lean_dec(v___x_974_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1001_; 
if (v_isShared_999_ == 0)
{
v___x_1001_ = v___x_998_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_a_995_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_a_996_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
}
else
{
lean_object* v___x_1005_; 
lean_dec(v___x_969_);
lean_dec_ref(v_deconstruct_x3f_960_);
if (v_isShared_968_ == 0)
{
v___x_1005_ = v___x_967_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v_fst_964_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_snd_965_);
v___x_1005_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1006_; 
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
lean_ctor_set(v___x_1006_, 1, v___y_963_);
return v___x_1006_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg___boxed(lean_object* v_deconstruct_x3f_1009_, lean_object* v_a_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg(v_deconstruct_x3f_1009_, v_a_1010_, v___y_1011_, v___y_1012_);
lean_dec_ref(v___y_1011_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPipeOperator(lean_object* v_deconstruct_x3f_1016_, lean_object* v_stx_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v___x_1020_; lean_object* v_chain_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1020_ = lean_unsigned_to_nat(0u);
v_chain_1021_ = ((lean_object*)(l_Lean_Fmt_fmtPipeOperator___closed__0));
v___x_1022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1022_, 0, v_stx_1017_);
lean_ctor_set(v___x_1022_, 1, v_chain_1021_);
v___x_1023_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg(v_deconstruct_x3f_1016_, v___x_1022_, v_a_1018_, v_a_1019_);
if (lean_ptr_tag(v___x_1023_) == 0)
{
lean_object* v_a_1024_; lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1049_; 
v_a_1024_ = lean_ctor_get(v___x_1023_, 0);
v_a_1025_ = lean_ctor_get(v___x_1023_, 1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1027_ = v___x_1023_;
v_isShared_1028_ = v_isSharedCheck_1049_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_inc(v_a_1024_);
lean_dec(v___x_1023_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1049_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v_fst_1029_; lean_object* v_snd_1030_; lean_object* v___x_1031_; uint8_t v___x_1032_; 
v_fst_1029_ = lean_ctor_get(v_a_1024_, 0);
lean_inc(v_fst_1029_);
v_snd_1030_ = lean_ctor_get(v_a_1024_, 1);
lean_inc(v_snd_1030_);
lean_dec(v_a_1024_);
v___x_1031_ = lean_array_get_size(v_snd_1030_);
v___x_1032_ = lean_nat_dec_eq(v___x_1031_, v___x_1020_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; 
lean_del_object(v___x_1027_);
v___x_1033_ = l_Lean_Fmt_fmt(v_fst_1029_, v_a_1018_, v_a_1025_);
if (lean_ptr_tag(v___x_1033_) == 0)
{
lean_object* v_a_1034_; lean_object* v_a_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1044_; 
v_a_1034_ = lean_ctor_get(v___x_1033_, 0);
v_a_1035_ = lean_ctor_get(v___x_1033_, 1);
v_isSharedCheck_1044_ = !lean_is_exclusive(v___x_1033_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1037_ = v___x_1033_;
v_isShared_1038_ = v_isSharedCheck_1044_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_a_1035_);
lean_inc(v_a_1034_);
lean_dec(v___x_1033_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1044_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1042_; 
v___x_1039_ = lean_array_push(v_snd_1030_, v_a_1034_);
v___x_1040_ = l_Lean_Fmt_Layouts_pipeOperator(v___x_1039_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v___x_1040_);
v___x_1042_ = v___x_1037_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v_a_1035_);
v___x_1042_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
return v___x_1042_;
}
}
}
else
{
lean_dec(v_snd_1030_);
return v___x_1033_;
}
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
lean_dec(v_snd_1030_);
lean_dec(v_fst_1029_);
v___x_1045_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_1028_ == 0)
{
lean_ctor_set_tag(v___x_1027_, 1);
lean_ctor_set(v___x_1027_, 0, v___x_1045_);
v___x_1047_ = v___x_1027_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_a_1025_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
else
{
lean_object* v_a_1050_; lean_object* v_a_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1058_; 
v_a_1050_ = lean_ctor_get(v___x_1023_, 0);
v_a_1051_ = lean_ctor_get(v___x_1023_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1053_ = v___x_1023_;
v_isShared_1054_ = v_isSharedCheck_1058_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_a_1051_);
lean_inc(v_a_1050_);
lean_dec(v___x_1023_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1058_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1056_; 
if (v_isShared_1054_ == 0)
{
v___x_1056_ = v___x_1053_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_a_1050_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_a_1051_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPipeOperator___boxed(lean_object* v_deconstruct_x3f_1059_, lean_object* v_stx_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Lean_Fmt_fmtPipeOperator(v_deconstruct_x3f_1059_, v_stx_1060_, v_a_1061_, v_a_1062_);
lean_dec_ref(v_a_1061_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0(lean_object* v_deconstruct_x3f_1064_, lean_object* v_inst_1065_, lean_object* v_a_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___redArg(v_deconstruct_x3f_1064_, v_a_1066_, v___y_1067_, v___y_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0___boxed(lean_object* v_deconstruct_x3f_1070_, lean_object* v_inst_1071_, lean_object* v_a_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtPipeOperator_spec__0(v_deconstruct_x3f_1070_, v_inst_1071_, v_a_1072_, v___y_1073_, v___y_1074_);
lean_dec_ref(v___y_1073_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft___lam__0(lean_object* v_x_1079_){
_start:
{
lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__1));
lean_inc(v_x_1079_);
v___x_1081_ = l_Lean_Syntax_isOfKind(v_x_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1082_; 
lean_dec(v_x_1079_);
v___x_1082_ = lean_box(0);
return v___x_1082_;
}
else
{
lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v_pipeTk_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = l_Lean_Syntax_getArg(v_x_1079_, v___x_1083_);
v___x_1085_ = lean_unsigned_to_nat(1u);
v_pipeTk_1086_ = l_Lean_Syntax_getArg(v_x_1079_, v___x_1085_);
v___x_1087_ = lean_unsigned_to_nat(2u);
v___x_1088_ = l_Lean_Syntax_getArg(v_x_1079_, v___x_1087_);
lean_dec(v_x_1079_);
v___x_1089_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1084_);
lean_ctor_set(v___x_1089_, 1, v_pipeTk_1086_);
lean_ctor_set(v___x_1089_, 2, v___x_1088_);
v___x_1090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
return v___x_1090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft(lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v___f_1095_; lean_object* v___x_1096_; 
v___f_1095_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeLeft___closed__0));
v___x_1096_ = l_Lean_Fmt_fmtPipeOperator(v___f_1095_, v_a_1092_, v_a_1093_, v_a_1094_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeLeft___boxed(lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l_Lean_Fmt_fmtTermPipeLeft(v_a_1097_, v_a_1098_, v_a_1099_);
lean_dec_ref(v_a_1098_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1(){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1107_ = l_Lean_Fmt_fmtAttribute;
v___x_1108_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeLeft___lam__0___closed__1));
v___x_1109_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___closed__1));
v___x_1110_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermPipeLeft___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1107_, v___x_1108_, v___x_1109_, v___x_1110_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___boxed(lean_object* v_a_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1();
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0(lean_object* v_x_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1121_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__1));
lean_inc(v_x_1118_);
v___x_1122_ = l_Lean_Syntax_isOfKind(v_x_1118_, v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; 
v___x_1123_ = l_Lean_Fmt_deconstructPipeProj(v_x_1118_, v___y_1119_, v___y_1120_);
return v___x_1123_;
}
else
{
lean_object* v___x_1124_; lean_object* v_pipeTk_1125_; lean_object* v___x_1126_; 
v___x_1124_ = lean_unsigned_to_nat(1u);
v_pipeTk_1125_ = l_Lean_Syntax_getArg(v_x_1118_, v___x_1124_);
v___x_1126_ = l_Lean_Fmt_fmt(v_pipeTk_1125_, v___y_1119_, v___y_1120_);
if (lean_ptr_tag(v___x_1126_) == 0)
{
lean_object* v_a_1127_; lean_object* v_a_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v_a_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_a_1127_);
v_a_1128_ = lean_ctor_get(v___x_1126_, 1);
lean_inc(v_a_1128_);
lean_dec_ref_known(v___x_1126_, 2);
v___x_1129_ = lean_unsigned_to_nat(2u);
v___x_1130_ = l_Lean_Syntax_getArg(v_x_1118_, v___x_1129_);
v___x_1131_ = l_Lean_Fmt_fmt(v___x_1130_, v___y_1119_, v_a_1128_);
if (lean_ptr_tag(v___x_1131_) == 0)
{
lean_object* v_a_1132_; lean_object* v_a_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1146_; 
v_a_1132_ = lean_ctor_get(v___x_1131_, 0);
v_a_1133_ = lean_ctor_get(v___x_1131_, 1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v___x_1131_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1135_ = v___x_1131_;
v_isShared_1136_ = v_isSharedCheck_1146_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_a_1133_);
lean_inc(v_a_1132_);
lean_dec(v___x_1131_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1146_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1144_; 
v___x_1137_ = lean_unsigned_to_nat(0u);
v___x_1138_ = l_Lean_Syntax_getArg(v_x_1118_, v___x_1137_);
lean_dec(v_x_1118_);
v___x_1139_ = 2;
v___x_1140_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1127_, v_a_1132_, v___x_1139_);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1138_);
lean_ctor_set(v___x_1141_, 1, v___x_1140_);
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 0, v___x_1142_);
v___x_1144_ = v___x_1135_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_a_1133_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
}
else
{
lean_object* v_a_1147_; lean_object* v_a_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1155_; 
lean_dec(v_a_1127_);
lean_dec(v_x_1118_);
v_a_1147_ = lean_ctor_get(v___x_1131_, 0);
v_a_1148_ = lean_ctor_get(v___x_1131_, 1);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_1131_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1150_ = v___x_1131_;
v_isShared_1151_ = v_isSharedCheck_1155_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_a_1148_);
lean_inc(v_a_1147_);
lean_dec(v___x_1131_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1155_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v___x_1153_; 
if (v_isShared_1151_ == 0)
{
v___x_1153_ = v___x_1150_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_a_1147_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_a_1148_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
else
{
lean_object* v_a_1156_; lean_object* v_a_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1164_; 
lean_dec(v_x_1118_);
v_a_1156_ = lean_ctor_get(v___x_1126_, 0);
v_a_1157_ = lean_ctor_get(v___x_1126_, 1);
v_isSharedCheck_1164_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1164_ == 0)
{
v___x_1159_ = v___x_1126_;
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_a_1157_);
lean_inc(v_a_1156_);
lean_dec(v___x_1126_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1162_; 
if (v_isShared_1160_ == 0)
{
v___x_1162_ = v___x_1159_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_a_1156_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_a_1157_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
return v___x_1162_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___lam__0___boxed(lean_object* v_x_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_Fmt_fmtTermPipeRight___lam__0(v_x_1165_, v___y_1166_, v___y_1167_);
lean_dec_ref(v___y_1166_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight(lean_object* v_stx_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v___f_1173_; lean_object* v___x_1174_; 
v___f_1173_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeRight___closed__0));
v___x_1174_ = l_Lean_Fmt_fmtPipeProjLike(v_stx_1170_, v___f_1173_, v_a_1171_, v_a_1172_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermPipeRight___boxed(lean_object* v_stx_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l_Lean_Fmt_fmtTermPipeRight(v_stx_1175_, v_a_1176_, v_a_1177_);
lean_dec_ref(v_a_1176_);
return v_res_1178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1(){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1185_ = l_Lean_Fmt_fmtAttribute;
v___x_1186_ = ((lean_object*)(l_Lean_Fmt_fmtTermPipeRight___lam__0___closed__1));
v___x_1187_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___closed__1));
v___x_1188_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermPipeRight___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1185_, v___x_1186_, v___x_1187_, v___x_1188_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___boxed(lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1();
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar___lam__0(lean_object* v_x_1196_){
_start:
{
lean_object* v___x_1197_; uint8_t v___x_1198_; 
v___x_1197_ = ((lean_object*)(l_Lean_Fmt_fmtTermDollar___lam__0___closed__1));
lean_inc(v_x_1196_);
v___x_1198_ = l_Lean_Syntax_isOfKind(v_x_1196_, v___x_1197_);
if (v___x_1198_ == 0)
{
lean_object* v___x_1199_; 
lean_dec(v_x_1196_);
v___x_1199_ = lean_box(0);
return v___x_1199_;
}
else
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v_dollarTk_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1200_ = lean_unsigned_to_nat(0u);
v___x_1201_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1200_);
v___x_1202_ = lean_unsigned_to_nat(1u);
v_dollarTk_1203_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1202_);
v___x_1204_ = lean_unsigned_to_nat(2u);
v___x_1205_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1204_);
lean_dec(v_x_1196_);
v___x_1206_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1201_);
lean_ctor_set(v___x_1206_, 1, v_dollarTk_1203_);
lean_ctor_set(v___x_1206_, 2, v___x_1205_);
v___x_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar(lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v___f_1212_; lean_object* v___x_1213_; 
v___f_1212_ = ((lean_object*)(l_Lean_Fmt_fmtTermDollar___closed__0));
v___x_1213_ = l_Lean_Fmt_fmtPipeOperator(v___f_1212_, v_a_1209_, v_a_1210_, v_a_1211_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermDollar___boxed(lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Lean_Fmt_fmtTermDollar(v_a_1214_, v_a_1215_, v_a_1216_);
lean_dec_ref(v_a_1215_);
return v_res_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1(){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1224_ = l_Lean_Fmt_fmtAttribute;
v___x_1225_ = ((lean_object*)(l_Lean_Fmt_fmtTermDollar___lam__0___closed__1));
v___x_1226_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___closed__1));
v___x_1227_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermDollar___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1224_, v___x_1225_, v___x_1226_, v___x_1227_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___boxed(lean_object* v_a_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1();
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawNatLit(lean_object* v_x_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v___x_1238_; uint8_t v___x_1239_; 
v___x_1238_ = ((lean_object*)(l_Lean_Fmt_fmtRawNatLit___closed__1));
lean_inc(v_x_1235_);
v___x_1239_ = l_Lean_Syntax_isOfKind(v_x_1235_, v___x_1238_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
lean_dec(v_x_1235_);
v___x_1240_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
lean_ctor_set(v___x_1241_, 1, v_a_1237_);
return v___x_1241_;
}
else
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v___x_1245_; 
v___x_1242_ = lean_unsigned_to_nat(1u);
v___x_1243_ = l_Lean_Syntax_getArg(v_x_1235_, v___x_1242_);
v___x_1244_ = ((lean_object*)(l_Lean_Fmt_fmtTermNeg___closed__3));
lean_inc(v___x_1243_);
v___x_1245_ = l_Lean_Syntax_isOfKind(v___x_1243_, v___x_1244_);
if (v___x_1245_ == 0)
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
lean_dec(v___x_1243_);
lean_dec(v_x_1235_);
v___x_1246_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
lean_ctor_set(v___x_1247_, 1, v_a_1237_);
return v___x_1247_;
}
else
{
lean_object* v___x_1248_; lean_object* v_natLitTk_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1248_ = lean_unsigned_to_nat(0u);
v_natLitTk_1249_ = l_Lean_Syntax_getArg(v_x_1235_, v___x_1248_);
lean_dec(v_x_1235_);
v___x_1250_ = lean_unsigned_to_nat(2u);
v___x_1251_ = lean_mk_empty_array_with_capacity(v___x_1250_);
v___x_1252_ = lean_array_push(v___x_1251_, v_natLitTk_1249_);
v___x_1253_ = lean_array_push(v___x_1252_, v___x_1243_);
v___x_1254_ = l_Lean_Fmt_fmtAppLike(v___x_1253_, v_a_1236_, v_a_1237_);
return v___x_1254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawNatLit___boxed(lean_object* v_x_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l_Lean_Fmt_fmtRawNatLit(v_x_1255_, v_a_1256_, v_a_1257_);
lean_dec_ref(v_a_1256_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1(){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1265_ = l_Lean_Fmt_fmtAttribute;
v___x_1266_ = ((lean_object*)(l_Lean_Fmt_fmtRawNatLit___closed__1));
v___x_1267_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___closed__1));
v___x_1268_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRawNatLit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1265_, v___x_1266_, v___x_1267_, v___x_1268_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___boxed(lean_object* v_a_1271_){
_start:
{
lean_object* v_res_1272_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1();
v_res_1272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1272_, 0, _res.v0);
}
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderIdent(lean_object* v_x_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1290_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__1));
lean_inc(v_x_1287_);
v___x_1291_ = l_Lean_Syntax_isOfKind(v_x_1287_, v___x_1290_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
lean_dec(v_x_1287_);
v___x_1292_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v_a_1289_);
return v___x_1293_;
}
else
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = l_Lean_Syntax_getArg(v_x_1287_, v___x_1294_);
lean_dec(v_x_1287_);
v___x_1296_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__4));
lean_inc(v___x_1295_);
v___x_1297_ = l_Lean_Syntax_isOfKind(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; uint8_t v___x_1299_; 
v___x_1298_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__6));
lean_inc(v___x_1295_);
v___x_1299_ = l_Lean_Syntax_isOfKind(v___x_1295_, v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
lean_dec(v___x_1295_);
v___x_1300_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v_a_1289_);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; 
v___x_1302_ = l_Lean_Fmt_fmt(v___x_1295_, v_a_1288_, v_a_1289_);
return v___x_1302_;
}
}
else
{
lean_object* v_holeTk_1303_; lean_object* v___x_1304_; 
v_holeTk_1303_ = l_Lean_Syntax_getArg(v___x_1295_, v___x_1294_);
lean_dec(v___x_1295_);
v___x_1304_ = l_Lean_Fmt_fmt(v_holeTk_1303_, v_a_1288_, v_a_1289_);
return v___x_1304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderIdent___boxed(lean_object* v_x_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Lean_Fmt_fmtBinderIdent(v_x_1305_, v_a_1306_, v_a_1307_);
lean_dec_ref(v_a_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1(){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1315_ = l_Lean_Fmt_fmtAttribute;
v___x_1316_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__1));
v___x_1317_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___closed__1));
v___x_1318_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderIdent___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1315_, v___x_1316_, v___x_1317_, v___x_1318_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___boxed(lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1();
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCaseArg(lean_object* v_x_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_){
_start:
{
lean_object* v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = ((lean_object*)(l_Lean_Fmt_fmtCaseArg___closed__2));
lean_inc(v_x_1330_);
v___x_1334_ = l_Lean_Syntax_isOfKind(v_x_1330_, v___x_1333_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
lean_dec(v_x_1330_);
v___x_1335_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
lean_ctor_set(v___x_1336_, 1, v_a_1332_);
return v___x_1336_;
}
else
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1337_ = lean_unsigned_to_nat(0u);
v___x_1338_ = l_Lean_Syntax_getArg(v_x_1330_, v___x_1337_);
v___x_1339_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__1));
lean_inc(v___x_1338_);
v___x_1340_ = l_Lean_Syntax_isOfKind(v___x_1338_, v___x_1339_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
lean_dec(v___x_1338_);
lean_dec(v_x_1330_);
v___x_1341_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1341_);
lean_ctor_set(v___x_1342_, 1, v_a_1332_);
return v___x_1342_;
}
else
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Lean_Fmt_fmt(v___x_1338_, v_a_1331_, v_a_1332_);
if (lean_ptr_tag(v___x_1343_) == 0)
{
lean_object* v_a_1344_; lean_object* v_a_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v_ids_1348_; lean_object* v___x_1349_; 
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_a_1344_);
v_a_1345_ = lean_ctor_get(v___x_1343_, 1);
lean_inc(v_a_1345_);
lean_dec_ref_known(v___x_1343_, 2);
v___x_1346_ = lean_unsigned_to_nat(1u);
v___x_1347_ = l_Lean_Syntax_getArg(v_x_1330_, v___x_1346_);
lean_dec(v_x_1330_);
v_ids_1348_ = l_Lean_Syntax_getArgs(v___x_1347_);
lean_dec(v___x_1347_);
v___x_1349_ = l_Lean_Fmt_fmtArray___redArg(v_ids_1348_, v_a_1331_, v_a_1345_);
if (lean_ptr_tag(v___x_1349_) == 0)
{
lean_object* v_a_1350_; lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1364_; 
v_a_1350_ = lean_ctor_get(v___x_1349_, 0);
v_a_1351_ = lean_ctor_get(v___x_1349_, 1);
v_isSharedCheck_1364_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1353_ = v___x_1349_;
v_isShared_1354_ = v_isSharedCheck_1364_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_inc(v_a_1350_);
lean_dec(v___x_1349_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1364_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; uint8_t v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1362_; 
v___x_1355_ = lean_mk_empty_array_with_capacity(v___x_1346_);
v___x_1356_ = lean_array_push(v___x_1355_, v_a_1344_);
v___x_1357_ = l_Array_append___redArg(v___x_1356_, v_a_1350_);
lean_dec(v_a_1350_);
v___x_1358_ = 0;
v___x_1359_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1359_, 0, v___x_1340_);
lean_ctor_set_uint8(v___x_1359_, 1, v___x_1358_);
lean_ctor_set_uint8(v___x_1359_, 2, v___x_1358_);
lean_ctor_set_uint8(v___x_1359_, 3, v___x_1358_);
v___x_1360_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1357_, v___x_1359_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 0, v___x_1360_);
v___x_1362_ = v___x_1353_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1360_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_a_1351_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
return v___x_1362_;
}
}
}
else
{
lean_object* v_a_1365_; lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1373_; 
lean_dec(v_a_1344_);
v_a_1365_ = lean_ctor_get(v___x_1349_, 0);
v_a_1366_ = lean_ctor_get(v___x_1349_, 1);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1368_ = v___x_1349_;
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_inc(v_a_1365_);
lean_dec(v___x_1349_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_a_1365_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
else
{
lean_dec(v_x_1330_);
return v___x_1343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCaseArg___boxed(lean_object* v_x_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Fmt_fmtCaseArg(v_x_1374_, v_a_1375_, v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1(){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1384_ = l_Lean_Fmt_fmtAttribute;
v___x_1385_ = ((lean_object*)(l_Lean_Fmt_fmtCaseArg___closed__2));
v___x_1386_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___closed__1));
v___x_1387_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCaseArg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1384_, v___x_1385_, v___x_1386_, v___x_1387_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___boxed(lean_object* v_a_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1();
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfThenElse(lean_object* v_x_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v___x_1400_; uint8_t v___x_1401_; 
v___x_1400_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__1));
lean_inc(v_x_1397_);
v___x_1401_ = l_Lean_Syntax_isOfKind(v_x_1397_, v___x_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
lean_dec(v_x_1397_);
v___x_1402_ = lean_box(0);
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v_a_1399_);
return v___x_1403_;
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = lean_unsigned_to_nat(1u);
v___x_1405_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1404_);
v___x_1406_ = l_Lean_Fmt_fmt(v___x_1405_, v_a_1398_, v_a_1399_);
if (lean_ptr_tag(v___x_1406_) == 0)
{
lean_object* v_a_1407_; lean_object* v_a_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1430_; 
v_a_1407_ = lean_ctor_get(v___x_1406_, 0);
v_a_1408_ = lean_ctor_get(v___x_1406_, 1);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1410_ = v___x_1406_;
v_isShared_1411_ = v_isSharedCheck_1430_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_a_1408_);
lean_inc(v_a_1407_);
lean_dec(v___x_1406_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1430_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1412_; lean_object* v_ifTk_1413_; lean_object* v___x_1414_; lean_object* v_thenTk_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v_elseTk_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1428_; 
v___x_1412_ = lean_unsigned_to_nat(0u);
v_ifTk_1413_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1412_);
v___x_1414_ = lean_unsigned_to_nat(2u);
v_thenTk_1415_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1414_);
v___x_1416_ = lean_unsigned_to_nat(3u);
v___x_1417_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1416_);
v___x_1418_ = lean_unsigned_to_nat(4u);
v_elseTk_1419_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1418_);
v___x_1420_ = lean_unsigned_to_nat(5u);
v___x_1421_ = l_Lean_Syntax_getArg(v_x_1397_, v___x_1420_);
lean_dec(v_x_1397_);
v___x_1422_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__2));
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v_elseTk_1419_);
v___x_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1421_);
v___x_1425_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1425_, 0, v_ifTk_1413_);
lean_ctor_set(v___x_1425_, 1, v_a_1407_);
lean_ctor_set(v___x_1425_, 2, v_thenTk_1415_);
lean_ctor_set(v___x_1425_, 3, v___x_1417_);
lean_ctor_set(v___x_1425_, 4, v___x_1422_);
lean_ctor_set(v___x_1425_, 5, v___x_1423_);
lean_ctor_set(v___x_1425_, 6, v___x_1424_);
v___x_1426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 0, v___x_1426_);
v___x_1428_ = v___x_1410_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1429_, 1, v_a_1408_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
else
{
lean_object* v_a_1431_; lean_object* v_a_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1439_; 
lean_dec(v_x_1397_);
v_a_1431_ = lean_ctor_get(v___x_1406_, 0);
v_a_1432_ = lean_ctor_get(v___x_1406_, 1);
v_isSharedCheck_1439_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1439_ == 0)
{
v___x_1434_ = v___x_1406_;
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_a_1432_);
lean_inc(v_a_1431_);
lean_dec(v___x_1406_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1437_; 
if (v_isShared_1435_ == 0)
{
v___x_1437_ = v___x_1434_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v_a_1431_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v_a_1432_);
v___x_1437_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
return v___x_1437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfThenElse___boxed(lean_object* v_x_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_Fmt_fmtIfThenElse(v_x_1440_, v_a_1441_, v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1(){
_start:
{
lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1450_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1451_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__1));
v___x_1452_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___closed__1));
v___x_1453_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIfThenElse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1450_, v___x_1451_, v___x_1452_, v___x_1453_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___boxed(lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1();
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDepIfThenElse(lean_object* v_x_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1464_ = ((lean_object*)(l_Lean_Fmt_fmtDepIfThenElse___closed__1));
lean_inc(v_x_1461_);
v___x_1465_ = l_Lean_Syntax_isOfKind(v_x_1461_, v___x_1464_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
lean_dec(v_x_1461_);
v___x_1466_ = lean_box(0);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v_a_1463_);
return v___x_1467_;
}
else
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1468_ = lean_unsigned_to_nat(1u);
v___x_1469_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1468_);
v___x_1470_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__1));
lean_inc(v___x_1469_);
v___x_1471_ = l_Lean_Syntax_isOfKind(v___x_1469_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_dec(v___x_1469_);
lean_dec(v_x_1461_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v_a_1463_);
return v___x_1473_;
}
else
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Lean_Fmt_fmt(v___x_1469_, v_a_1462_, v_a_1463_);
if (lean_ptr_tag(v___x_1474_) == 0)
{
lean_object* v_a_1475_; lean_object* v_a_1476_; lean_object* v___x_1477_; lean_object* v_colonTk_1478_; lean_object* v___x_1479_; 
v_a_1475_ = lean_ctor_get(v___x_1474_, 0);
lean_inc(v_a_1475_);
v_a_1476_ = lean_ctor_get(v___x_1474_, 1);
lean_inc(v_a_1476_);
lean_dec_ref_known(v___x_1474_, 2);
v___x_1477_ = lean_unsigned_to_nat(2u);
v_colonTk_1478_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1477_);
v___x_1479_ = l_Lean_Fmt_fmt(v_colonTk_1478_, v_a_1462_, v_a_1476_);
if (lean_ptr_tag(v___x_1479_) == 0)
{
lean_object* v_a_1480_; lean_object* v_a_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1480_);
v_a_1481_ = lean_ctor_get(v___x_1479_, 1);
lean_inc(v_a_1481_);
lean_dec_ref_known(v___x_1479_, 2);
v___x_1482_ = lean_unsigned_to_nat(3u);
v___x_1483_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1482_);
v___x_1484_ = l_Lean_Fmt_fmt(v___x_1483_, v_a_1462_, v_a_1481_);
if (lean_ptr_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v_a_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1511_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
v_a_1486_ = lean_ctor_get(v___x_1484_, 1);
v_isSharedCheck_1511_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1488_ = v___x_1484_;
v_isShared_1489_ = v_isSharedCheck_1511_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_a_1486_);
lean_inc(v_a_1485_);
lean_dec(v___x_1484_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1511_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1490_; lean_object* v_ifTk_1491_; lean_object* v___x_1492_; lean_object* v_thenTk_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v_elseTk_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1509_; 
v___x_1490_ = lean_unsigned_to_nat(0u);
v_ifTk_1491_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1490_);
v___x_1492_ = lean_unsigned_to_nat(4u);
v_thenTk_1493_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1492_);
v___x_1494_ = lean_unsigned_to_nat(5u);
v___x_1495_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1494_);
v___x_1496_ = lean_unsigned_to_nat(6u);
v_elseTk_1497_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1496_);
v___x_1498_ = lean_unsigned_to_nat(7u);
v___x_1499_ = l_Lean_Syntax_getArg(v_x_1461_, v___x_1498_);
lean_dec(v_x_1461_);
v___x_1500_ = 0;
v___x_1501_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1501_, 0, v___x_1471_);
lean_ctor_set_uint8(v___x_1501_, 1, v___x_1500_);
lean_ctor_set_uint8(v___x_1501_, 2, v___x_1471_);
lean_ctor_set_uint8(v___x_1501_, 3, v___x_1471_);
v___x_1502_ = l_Lean_Fmt_Layouts_typeAscription(v_a_1475_, v_a_1480_, v_a_1485_, v___x_1501_);
lean_dec_ref_known(v___x_1501_, 0);
v___x_1503_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__2));
v___x_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1504_, 0, v_elseTk_1497_);
v___x_1505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1499_);
v___x_1506_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1506_, 0, v_ifTk_1491_);
lean_ctor_set(v___x_1506_, 1, v___x_1502_);
lean_ctor_set(v___x_1506_, 2, v_thenTk_1493_);
lean_ctor_set(v___x_1506_, 3, v___x_1495_);
lean_ctor_set(v___x_1506_, 4, v___x_1503_);
lean_ctor_set(v___x_1506_, 5, v___x_1504_);
lean_ctor_set(v___x_1506_, 6, v___x_1505_);
v___x_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1506_);
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 0, v___x_1507_);
v___x_1509_ = v___x_1488_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1507_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_a_1486_);
v___x_1509_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
return v___x_1509_;
}
}
}
else
{
lean_object* v_a_1512_; lean_object* v_a_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1520_; 
lean_dec(v_a_1480_);
lean_dec(v_a_1475_);
lean_dec(v_x_1461_);
v_a_1512_ = lean_ctor_get(v___x_1484_, 0);
v_a_1513_ = lean_ctor_get(v___x_1484_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1515_ = v___x_1484_;
v_isShared_1516_ = v_isSharedCheck_1520_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_a_1513_);
lean_inc(v_a_1512_);
lean_dec(v___x_1484_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1520_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v___x_1518_; 
if (v_isShared_1516_ == 0)
{
v___x_1518_ = v___x_1515_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_a_1512_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_a_1513_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
}
}
else
{
lean_object* v_a_1521_; lean_object* v_a_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1529_; 
lean_dec(v_a_1475_);
lean_dec(v_x_1461_);
v_a_1521_ = lean_ctor_get(v___x_1479_, 0);
v_a_1522_ = lean_ctor_get(v___x_1479_, 1);
v_isSharedCheck_1529_ = !lean_is_exclusive(v___x_1479_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1524_ = v___x_1479_;
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_a_1522_);
lean_inc(v_a_1521_);
lean_dec(v___x_1479_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v_a_1521_);
lean_ctor_set(v_reuseFailAlloc_1528_, 1, v_a_1522_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
}
else
{
lean_object* v_a_1530_; lean_object* v_a_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1538_; 
lean_dec(v_x_1461_);
v_a_1530_ = lean_ctor_get(v___x_1474_, 0);
v_a_1531_ = lean_ctor_get(v___x_1474_, 1);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_1474_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1533_ = v___x_1474_;
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_a_1531_);
lean_inc(v_a_1530_);
lean_dec(v___x_1474_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v___x_1536_; 
if (v_isShared_1534_ == 0)
{
v___x_1536_ = v___x_1533_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_a_1530_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_a_1531_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDepIfThenElse___boxed(lean_object* v_x_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l_Lean_Fmt_fmtDepIfThenElse(v_x_1539_, v_a_1540_, v_a_1541_);
lean_dec_ref(v_a_1540_);
return v_res_1542_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1(){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1549_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1550_ = ((lean_object*)(l_Lean_Fmt_fmtDepIfThenElse___closed__1));
v___x_1551_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___closed__1));
v___x_1552_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDepIfThenElse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1549_, v___x_1550_, v___x_1551_, v___x_1552_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___boxed(lean_object* v_a_1555_){
_start:
{
lean_object* v_res_1556_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1();
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___lam__0(lean_object* v___y_1557_){
_start:
{
lean_inc_ref(v___y_1557_);
return v___y_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___lam__0___boxed(lean_object* v___y_1558_){
_start:
{
lean_object* v_res_1559_; 
v_res_1559_ = l_Lean_Fmt_fmtIfLet___lam__0(v___y_1558_);
lean_dec_ref(v___y_1558_);
return v_res_1559_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtIfLet___closed__3(void){
_start:
{
lean_object* v___f_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___f_1564_ = ((lean_object*)(l_Lean_Fmt_fmtIfLet___closed__2));
v___x_1565_ = l_Lean_Fmt_TaggedDoc_space;
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1565_);
lean_ctor_set(v___x_1566_, 1, v___f_1564_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet(lean_object* v_x_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v___x_1570_; uint8_t v___x_1571_; 
v___x_1570_ = ((lean_object*)(l_Lean_Fmt_fmtIfLet___closed__1));
lean_inc(v_x_1567_);
v___x_1571_ = l_Lean_Syntax_isOfKind(v_x_1567_, v___x_1570_);
if (v___x_1571_ == 0)
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_dec(v_x_1567_);
v___x_1572_ = lean_box(0);
v___x_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
lean_ctor_set(v___x_1573_, 1, v_a_1569_);
return v___x_1573_;
}
else
{
lean_object* v___x_1574_; lean_object* v_letTk_1575_; lean_object* v___x_1576_; 
v___x_1574_ = lean_unsigned_to_nat(1u);
v_letTk_1575_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1574_);
v___x_1576_ = l_Lean_Fmt_fmt(v_letTk_1575_, v_a_1568_, v_a_1569_);
if (lean_ptr_tag(v___x_1576_) == 0)
{
lean_object* v_a_1577_; lean_object* v_a_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v_a_1577_ = lean_ctor_get(v___x_1576_, 0);
lean_inc(v_a_1577_);
v_a_1578_ = lean_ctor_get(v___x_1576_, 1);
lean_inc(v_a_1578_);
lean_dec_ref_known(v___x_1576_, 2);
v___x_1579_ = lean_unsigned_to_nat(2u);
v___x_1580_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1579_);
v___x_1581_ = l_Lean_Fmt_fmt(v___x_1580_, v_a_1568_, v_a_1578_);
if (lean_ptr_tag(v___x_1581_) == 0)
{
lean_object* v_a_1582_; lean_object* v_a_1583_; lean_object* v___x_1584_; lean_object* v_colonEqTk_1585_; lean_object* v___x_1586_; 
v_a_1582_ = lean_ctor_get(v___x_1581_, 0);
lean_inc(v_a_1582_);
v_a_1583_ = lean_ctor_get(v___x_1581_, 1);
lean_inc(v_a_1583_);
lean_dec_ref_known(v___x_1581_, 2);
v___x_1584_ = lean_unsigned_to_nat(3u);
v_colonEqTk_1585_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1584_);
v___x_1586_ = l_Lean_Fmt_fmt(v_colonEqTk_1585_, v_a_1568_, v_a_1583_);
if (lean_ptr_tag(v___x_1586_) == 0)
{
lean_object* v_a_1587_; lean_object* v_a_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v_a_1587_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_a_1587_);
v_a_1588_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_a_1588_);
lean_dec_ref_known(v___x_1586_, 2);
v___x_1589_ = lean_unsigned_to_nat(4u);
v___x_1590_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1589_);
v___x_1591_ = l_Lean_Fmt_fmt(v___x_1590_, v_a_1568_, v_a_1588_);
if (lean_ptr_tag(v___x_1591_) == 0)
{
lean_object* v_a_1592_; lean_object* v_a_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1627_; 
v_a_1592_ = lean_ctor_get(v___x_1591_, 0);
v_a_1593_ = lean_ctor_get(v___x_1591_, 1);
v_isSharedCheck_1627_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1627_ == 0)
{
v___x_1595_ = v___x_1591_;
v_isShared_1596_ = v_isSharedCheck_1627_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_a_1593_);
lean_inc(v_a_1592_);
lean_dec(v___x_1591_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1627_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1597_; lean_object* v_ifTk_1598_; lean_object* v___x_1599_; lean_object* v_thenTk_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v_elseTk_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1625_; 
v___x_1597_ = lean_unsigned_to_nat(0u);
v_ifTk_1598_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1597_);
v___x_1599_ = lean_unsigned_to_nat(5u);
v_thenTk_1600_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1599_);
v___x_1601_ = lean_unsigned_to_nat(6u);
v___x_1602_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1601_);
v___x_1603_ = lean_unsigned_to_nat(7u);
v_elseTk_1604_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1603_);
v___x_1605_ = lean_unsigned_to_nat(8u);
v___x_1606_ = l_Lean_Syntax_getArg(v_x_1567_, v___x_1605_);
lean_dec(v_x_1567_);
v___x_1607_ = 0;
v___x_1608_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1582_, v_a_1587_, v_a_1592_, v___x_1607_);
v___x_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1609_, 0, v_a_1577_);
v___x_1610_ = lean_obj_once(&l_Lean_Fmt_fmtIfLet___closed__3, &l_Lean_Fmt_fmtIfLet___closed__3_once, _init_l_Lean_Fmt_fmtIfLet___closed__3);
v___x_1611_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1609_, v___x_1610_);
v___x_1612_ = lean_box(0);
v___x_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1608_);
v___x_1614_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1612_);
lean_ctor_set(v___x_1614_, 1, v___x_1613_);
lean_ctor_set(v___x_1614_, 2, v___x_1612_);
v___x_1615_ = lean_mk_empty_array_with_capacity(v___x_1579_);
v___x_1616_ = lean_array_push(v___x_1615_, v___x_1611_);
v___x_1617_ = lean_array_push(v___x_1616_, v___x_1614_);
v___x_1618_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1617_);
lean_dec_ref(v___x_1617_);
v___x_1619_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__2));
v___x_1620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1620_, 0, v_elseTk_1604_);
v___x_1621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1606_);
v___x_1622_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1622_, 0, v_ifTk_1598_);
lean_ctor_set(v___x_1622_, 1, v___x_1618_);
lean_ctor_set(v___x_1622_, 2, v_thenTk_1600_);
lean_ctor_set(v___x_1622_, 3, v___x_1602_);
lean_ctor_set(v___x_1622_, 4, v___x_1619_);
lean_ctor_set(v___x_1622_, 5, v___x_1620_);
lean_ctor_set(v___x_1622_, 6, v___x_1621_);
v___x_1623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1622_);
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 0, v___x_1623_);
v___x_1625_ = v___x_1595_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_a_1593_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
else
{
lean_object* v_a_1628_; lean_object* v_a_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1636_; 
lean_dec(v_a_1587_);
lean_dec(v_a_1582_);
lean_dec(v_a_1577_);
lean_dec(v_x_1567_);
v_a_1628_ = lean_ctor_get(v___x_1591_, 0);
v_a_1629_ = lean_ctor_get(v___x_1591_, 1);
v_isSharedCheck_1636_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1631_ = v___x_1591_;
v_isShared_1632_ = v_isSharedCheck_1636_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_a_1629_);
lean_inc(v_a_1628_);
lean_dec(v___x_1591_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1636_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v___x_1634_; 
if (v_isShared_1632_ == 0)
{
v___x_1634_ = v___x_1631_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_a_1628_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_a_1629_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
return v___x_1634_;
}
}
}
}
else
{
lean_object* v_a_1637_; lean_object* v_a_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1645_; 
lean_dec(v_a_1582_);
lean_dec(v_a_1577_);
lean_dec(v_x_1567_);
v_a_1637_ = lean_ctor_get(v___x_1586_, 0);
v_a_1638_ = lean_ctor_get(v___x_1586_, 1);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1586_);
if (v_isSharedCheck_1645_ == 0)
{
v___x_1640_ = v___x_1586_;
v_isShared_1641_ = v_isSharedCheck_1645_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_a_1638_);
lean_inc(v_a_1637_);
lean_dec(v___x_1586_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1645_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1643_; 
if (v_isShared_1641_ == 0)
{
v___x_1643_ = v___x_1640_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v_a_1637_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_a_1638_);
v___x_1643_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
return v___x_1643_;
}
}
}
}
else
{
lean_object* v_a_1646_; lean_object* v_a_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1654_; 
lean_dec(v_a_1577_);
lean_dec(v_x_1567_);
v_a_1646_ = lean_ctor_get(v___x_1581_, 0);
v_a_1647_ = lean_ctor_get(v___x_1581_, 1);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1649_ = v___x_1581_;
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_a_1647_);
lean_inc(v_a_1646_);
lean_dec(v___x_1581_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1652_; 
if (v_isShared_1650_ == 0)
{
v___x_1652_ = v___x_1649_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_a_1646_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_a_1647_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
}
else
{
lean_object* v_a_1655_; lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1663_; 
lean_dec(v_x_1567_);
v_a_1655_ = lean_ctor_get(v___x_1576_, 0);
v_a_1656_ = lean_ctor_get(v___x_1576_, 1);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1658_ = v___x_1576_;
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_inc(v_a_1655_);
lean_dec(v___x_1576_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1661_; 
if (v_isShared_1659_ == 0)
{
v___x_1661_ = v___x_1658_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_a_1655_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_a_1656_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIfLet___boxed(lean_object* v_x_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Lean_Fmt_fmtIfLet(v_x_1664_, v_a_1665_, v_a_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1(){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1674_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1675_ = ((lean_object*)(l_Lean_Fmt_fmtIfLet___closed__1));
v___x_1676_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___closed__1));
v___x_1677_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIfLet___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1674_, v___x_1675_, v___x_1676_, v___x_1677_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___boxed(lean_object* v_a_1680_){
_start:
{
lean_object* v_res_1681_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1();
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBoolIfThenElse(lean_object* v_x_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v___x_1688_; uint8_t v___x_1689_; 
v___x_1688_ = ((lean_object*)(l_Lean_Fmt_fmtBoolIfThenElse___closed__1));
lean_inc(v_x_1685_);
v___x_1689_ = l_Lean_Syntax_isOfKind(v_x_1685_, v___x_1688_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
lean_dec(v_x_1685_);
v___x_1690_ = lean_box(0);
v___x_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
lean_ctor_set(v___x_1691_, 1, v_a_1687_);
return v___x_1691_;
}
else
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1692_ = lean_unsigned_to_nat(1u);
v___x_1693_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1692_);
v___x_1694_ = l_Lean_Fmt_fmt(v___x_1693_, v_a_1686_, v_a_1687_);
if (lean_ptr_tag(v___x_1694_) == 0)
{
lean_object* v_a_1695_; lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1718_; 
v_a_1695_ = lean_ctor_get(v___x_1694_, 0);
v_a_1696_ = lean_ctor_get(v___x_1694_, 1);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1698_ = v___x_1694_;
v_isShared_1699_ = v_isSharedCheck_1718_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_inc(v_a_1695_);
lean_dec(v___x_1694_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1718_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1700_; lean_object* v_ifTk_1701_; lean_object* v___x_1702_; lean_object* v_thenTk_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v_elseTk_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1716_; 
v___x_1700_ = lean_unsigned_to_nat(0u);
v_ifTk_1701_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1700_);
v___x_1702_ = lean_unsigned_to_nat(2u);
v_thenTk_1703_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1702_);
v___x_1704_ = lean_unsigned_to_nat(3u);
v___x_1705_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1704_);
v___x_1706_ = lean_unsigned_to_nat(4u);
v_elseTk_1707_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1706_);
v___x_1708_ = lean_unsigned_to_nat(5u);
v___x_1709_ = l_Lean_Syntax_getArg(v_x_1685_, v___x_1708_);
lean_dec(v_x_1685_);
v___x_1710_ = ((lean_object*)(l_Lean_Fmt_fmtIfThenElse___closed__2));
v___x_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1711_, 0, v_elseTk_1707_);
v___x_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1709_);
v___x_1713_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1713_, 0, v_ifTk_1701_);
lean_ctor_set(v___x_1713_, 1, v_a_1695_);
lean_ctor_set(v___x_1713_, 2, v_thenTk_1703_);
lean_ctor_set(v___x_1713_, 3, v___x_1705_);
lean_ctor_set(v___x_1713_, 4, v___x_1710_);
lean_ctor_set(v___x_1713_, 5, v___x_1711_);
lean_ctor_set(v___x_1713_, 6, v___x_1712_);
v___x_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1713_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 0, v___x_1714_);
v___x_1716_ = v___x_1698_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___x_1714_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v_a_1696_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
else
{
lean_object* v_a_1719_; lean_object* v_a_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1727_; 
lean_dec(v_x_1685_);
v_a_1719_ = lean_ctor_get(v___x_1694_, 0);
v_a_1720_ = lean_ctor_get(v___x_1694_, 1);
v_isSharedCheck_1727_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1722_ = v___x_1694_;
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_a_1720_);
lean_inc(v_a_1719_);
lean_dec(v___x_1694_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1727_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1725_; 
if (v_isShared_1723_ == 0)
{
v___x_1725_ = v___x_1722_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_a_1719_);
lean_ctor_set(v_reuseFailAlloc_1726_, 1, v_a_1720_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBoolIfThenElse___boxed(lean_object* v_x_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l_Lean_Fmt_fmtBoolIfThenElse(v_x_1728_, v_a_1729_, v_a_1730_);
lean_dec_ref(v_a_1729_);
return v_res_1731_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1(){
_start:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1738_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1739_ = ((lean_object*)(l_Lean_Fmt_fmtBoolIfThenElse___closed__1));
v___x_1740_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___closed__1));
v___x_1741_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBoolIfThenElse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1738_, v___x_1739_, v___x_1740_, v___x_1741_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___boxed(lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1();
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubtype(lean_object* v_x_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_){
_start:
{
lean_object* v___x_1752_; uint8_t v___x_1753_; 
v___x_1752_ = ((lean_object*)(l_Lean_Fmt_fmtSubtype___closed__1));
lean_inc(v_x_1749_);
v___x_1753_ = l_Lean_Syntax_isOfKind(v_x_1749_, v___x_1752_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
lean_dec(v_x_1749_);
v___x_1754_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1754_);
lean_ctor_set(v___x_1755_, 1, v_a_1751_);
return v___x_1755_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; 
v___x_1756_ = lean_unsigned_to_nat(1u);
v___x_1757_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1756_);
v___x_1758_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__6));
lean_inc(v___x_1757_);
v___x_1759_ = l_Lean_Syntax_isOfKind(v___x_1757_, v___x_1758_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec(v___x_1757_);
lean_dec(v_x_1749_);
v___x_1794_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
lean_ctor_set(v___x_1795_, 1, v_a_1751_);
return v___x_1795_;
}
else
{
lean_object* v___x_1796_; lean_object* v_lbTk_1797_; lean_object* v_colonTk_x3f_1799_; lean_object* v_type_x3f_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1796_ = lean_unsigned_to_nat(0u);
v_lbTk_1797_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1796_);
v___x_1827_ = lean_unsigned_to_nat(2u);
v___x_1828_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1827_);
v___x_1829_ = l_Lean_Syntax_isNone(v___x_1828_);
if (v___x_1829_ == 0)
{
uint8_t v___x_1830_; 
lean_inc(v___x_1828_);
v___x_1830_ = l_Lean_Syntax_matchesNull(v___x_1828_, v___x_1827_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
lean_dec(v___x_1828_);
lean_dec(v_lbTk_1797_);
lean_dec(v___x_1757_);
lean_dec(v_x_1749_);
v___x_1831_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v_a_1751_);
return v___x_1832_;
}
else
{
lean_object* v_colonTk_x3f_1833_; lean_object* v_type_x3f_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v_colonTk_x3f_1833_ = l_Lean_Syntax_getArg(v___x_1828_, v___x_1796_);
v_type_x3f_1834_ = l_Lean_Syntax_getArg(v___x_1828_, v___x_1756_);
lean_dec(v___x_1828_);
v___x_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1835_, 0, v_colonTk_x3f_1833_);
v___x_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1836_, 0, v_type_x3f_1834_);
v_colonTk_x3f_1799_ = v___x_1835_;
v_type_x3f_1800_ = v___x_1836_;
v___y_1801_ = v_a_1750_;
v___y_1802_ = v_a_1751_;
goto v___jp_1798_;
}
}
else
{
lean_object* v___x_1837_; 
lean_dec(v___x_1828_);
v___x_1837_ = lean_box(0);
v_colonTk_x3f_1799_ = v___x_1837_;
v_type_x3f_1800_ = v___x_1837_;
v___y_1801_ = v_a_1750_;
v___y_1802_ = v_a_1751_;
goto v___jp_1798_;
}
v___jp_1798_:
{
lean_object* v___x_1803_; 
v___x_1803_ = l_Lean_Fmt_fmt(v_lbTk_1797_, v___y_1801_, v___y_1802_);
if (lean_ptr_tag(v___x_1803_) == 0)
{
lean_object* v_a_1804_; lean_object* v_a_1805_; lean_object* v___x_1806_; 
v_a_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1804_);
v_a_1805_ = lean_ctor_get(v___x_1803_, 1);
lean_inc(v_a_1805_);
lean_dec_ref_known(v___x_1803_, 2);
v___x_1806_ = l_Lean_Fmt_fmt(v___x_1757_, v___y_1801_, v_a_1805_);
if (lean_ptr_tag(v___x_1806_) == 0)
{
lean_object* v_a_1807_; lean_object* v_a_1808_; lean_object* v___x_1809_; 
v_a_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_a_1807_);
v_a_1808_ = lean_ctor_get(v___x_1806_, 1);
lean_inc(v_a_1808_);
lean_dec_ref_known(v___x_1806_, 2);
v___x_1809_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_1799_, v___y_1801_, v_a_1808_);
if (lean_ptr_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v_a_1811_; lean_object* v___x_1812_; lean_object* v_slashTk_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v_rbTk_1817_; 
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1810_);
v_a_1811_ = lean_ctor_get(v___x_1809_, 1);
lean_inc(v_a_1811_);
lean_dec_ref_known(v___x_1809_, 2);
v___x_1812_ = lean_unsigned_to_nat(3u);
v_slashTk_1813_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1812_);
v___x_1814_ = lean_unsigned_to_nat(4u);
v___x_1815_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1814_);
v___x_1816_ = lean_unsigned_to_nat(5u);
v_rbTk_1817_ = l_Lean_Syntax_getArg(v_x_1749_, v___x_1816_);
lean_dec(v_x_1749_);
if (!lean_is_scalar(v_type_x3f_1800_))
{
lean_object* v_val_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1826_; 
v_val_1819_ = lean_ctor_get(v_type_x3f_1800_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v_type_x3f_1800_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1821_ = v_type_x3f_1800_;
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_val_1819_);
lean_dec(v_type_x3f_1800_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1824_; 
if (v_isShared_1822_ == 0)
{
v___x_1824_ = v___x_1821_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_val_1819_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
v___y_1761_ = v_slashTk_1813_;
v___y_1762_ = v___x_1815_;
v___y_1763_ = v_rbTk_1817_;
v___y_1764_ = v___y_1801_;
v___y_1765_ = v_a_1807_;
v___y_1766_ = v_a_1804_;
v___y_1767_ = v_a_1810_;
v___y_1768_ = v_a_1811_;
v___y_1769_ = v___x_1824_;
goto v___jp_1760_;
}
}
}
else
{
lean_object* v___x_1818_; 
v___x_1818_ = lean_box(0);
v___y_1761_ = v_slashTk_1813_;
v___y_1762_ = v___x_1815_;
v___y_1763_ = v_rbTk_1817_;
v___y_1764_ = v___y_1801_;
v___y_1765_ = v_a_1807_;
v___y_1766_ = v_a_1804_;
v___y_1767_ = v_a_1810_;
v___y_1768_ = v_a_1811_;
v___y_1769_ = v___x_1818_;
goto v___jp_1760_;
}
}
else
{
lean_dec(v_a_1807_);
lean_dec(v_a_1804_);
lean_dec(v_type_x3f_1800_);
lean_dec(v_x_1749_);
return v___x_1809_;
}
}
else
{
lean_dec(v_a_1804_);
lean_dec(v_type_x3f_1800_);
lean_dec(v_colonTk_x3f_1799_);
lean_dec(v_x_1749_);
return v___x_1806_;
}
}
else
{
lean_dec(v_type_x3f_1800_);
lean_dec(v_colonTk_x3f_1799_);
lean_dec(v___x_1757_);
lean_dec(v_x_1749_);
return v___x_1803_;
}
}
}
v___jp_1760_:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_Fmt_fmt_x3f(v___y_1769_, v___y_1764_, v___y_1768_);
if (lean_ptr_tag(v___x_1770_) == 0)
{
lean_object* v_a_1771_; lean_object* v_a_1772_; lean_object* v___x_1773_; 
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
v_a_1772_ = lean_ctor_get(v___x_1770_, 1);
lean_inc(v_a_1772_);
lean_dec_ref_known(v___x_1770_, 2);
v___x_1773_ = l_Lean_Fmt_fmt(v___y_1761_, v___y_1764_, v_a_1772_);
if (lean_ptr_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v_a_1775_; lean_object* v___x_1776_; 
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_a_1774_);
v_a_1775_ = lean_ctor_get(v___x_1773_, 1);
lean_inc(v_a_1775_);
lean_dec_ref_known(v___x_1773_, 2);
v___x_1776_ = l_Lean_Fmt_fmt(v___y_1762_, v___y_1764_, v_a_1775_);
if (lean_ptr_tag(v___x_1776_) == 0)
{
lean_object* v_a_1777_; lean_object* v_a_1778_; lean_object* v___x_1779_; 
v_a_1777_ = lean_ctor_get(v___x_1776_, 0);
lean_inc(v_a_1777_);
v_a_1778_ = lean_ctor_get(v___x_1776_, 1);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___x_1776_, 2);
v___x_1779_ = l_Lean_Fmt_fmt(v___y_1763_, v___y_1764_, v_a_1778_);
if (lean_ptr_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1793_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
v_a_1781_ = lean_ctor_get(v___x_1779_, 1);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1783_ = v___x_1779_;
v_isShared_1784_ = v_isSharedCheck_1793_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_inc(v_a_1780_);
lean_dec(v___x_1779_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1793_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
uint8_t v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1791_; 
v___x_1785_ = 0;
v___x_1786_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1786_, 0, v___x_1759_);
lean_ctor_set_uint8(v___x_1786_, 1, v___x_1785_);
lean_ctor_set_uint8(v___x_1786_, 2, v___x_1759_);
lean_ctor_set_uint8(v___x_1786_, 3, v___x_1759_);
v___x_1787_ = l_Lean_Fmt_Layouts_typeAscription(v___y_1765_, v___y_1767_, v_a_1771_, v___x_1786_);
lean_dec_ref_known(v___x_1786_, 0);
v___x_1788_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1788_, 0, v___x_1785_);
lean_ctor_set_uint8(v___x_1788_, 1, v___x_1759_);
v___x_1789_ = l_Lean_Fmt_Layouts_subtype(v___y_1766_, v___x_1787_, v_a_1774_, v_a_1777_, v_a_1780_, v___x_1788_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 0, v___x_1789_);
v___x_1791_ = v___x_1783_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_a_1781_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
else
{
lean_dec(v_a_1777_);
lean_dec(v_a_1774_);
lean_dec(v_a_1771_);
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
return v___x_1779_;
}
}
else
{
lean_dec(v_a_1774_);
lean_dec(v_a_1771_);
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1763_);
return v___x_1776_;
}
}
else
{
lean_dec(v_a_1771_);
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1763_);
lean_dec(v___y_1762_);
return v___x_1773_;
}
}
else
{
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec(v___y_1761_);
return v___x_1770_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSubtype___boxed(lean_object* v_x_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = l_Lean_Fmt_fmtSubtype(v_x_1838_, v_a_1839_, v_a_1840_);
lean_dec_ref(v_a_1839_);
return v_res_1841_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1(){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1848_ = l_Lean_Fmt_fmtAttribute;
v___x_1849_ = ((lean_object*)(l_Lean_Fmt_fmtSubtype___closed__1));
v___x_1850_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___closed__1));
v___x_1851_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSubtype___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1848_, v___x_1849_, v___x_1850_, v___x_1851_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___boxed(lean_object* v_a_1854_){
_start:
{
lean_object* v_res_1855_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1();
v_res_1855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1855_, 0, _res.v0);
}
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithoutExpectedType(lean_object* v_x_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = ((lean_object*)(l_Lean_Fmt_fmtWithoutExpectedType___closed__1));
lean_inc(v_x_1859_);
v___x_1863_ = l_Lean_Syntax_isOfKind(v_x_1859_, v___x_1862_);
if (v___x_1863_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
lean_dec(v_x_1859_);
v___x_1864_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
lean_ctor_set(v___x_1865_, 1, v_a_1861_);
return v___x_1865_;
}
else
{
lean_object* v___x_1866_; lean_object* v_tk_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1866_ = lean_unsigned_to_nat(0u);
v_tk_1867_ = l_Lean_Syntax_getArg(v_x_1859_, v___x_1866_);
v___x_1868_ = lean_unsigned_to_nat(1u);
v___x_1869_ = l_Lean_Syntax_getArg(v_x_1859_, v___x_1868_);
lean_dec(v_x_1859_);
v___x_1870_ = lean_unsigned_to_nat(2u);
v___x_1871_ = lean_mk_empty_array_with_capacity(v___x_1870_);
v___x_1872_ = lean_array_push(v___x_1871_, v_tk_1867_);
v___x_1873_ = lean_array_push(v___x_1872_, v___x_1869_);
v___x_1874_ = l_Lean_Fmt_fmtAppLike(v___x_1873_, v_a_1860_, v_a_1861_);
return v___x_1874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithoutExpectedType___boxed(lean_object* v_x_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l_Lean_Fmt_fmtWithoutExpectedType(v_x_1875_, v_a_1876_, v_a_1877_);
lean_dec_ref(v_a_1876_);
return v_res_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1(){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1885_ = l_Lean_Fmt_fmtAttribute;
v___x_1886_ = ((lean_object*)(l_Lean_Fmt_fmtWithoutExpectedType___closed__1));
v___x_1887_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___closed__1));
v___x_1888_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtWithoutExpectedType___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1885_, v___x_1886_, v___x_1887_, v___x_1888_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___boxed(lean_object* v_a_1891_){
_start:
{
lean_object* v_res_1892_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1();
v_res_1892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1892_, 0, _res.v0);
}
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtModCast(lean_object* v_x_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = ((lean_object*)(l_Lean_Fmt_fmtModCast___closed__1));
lean_inc(v_x_1897_);
v___x_1901_ = l_Lean_Syntax_isOfKind(v_x_1897_, v___x_1900_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
lean_dec(v_x_1897_);
v___x_1902_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
lean_ctor_set(v___x_1903_, 1, v_a_1899_);
return v___x_1903_;
}
else
{
lean_object* v___x_1904_; lean_object* v_tk_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v_tk_1905_ = l_Lean_Syntax_getArg(v_x_1897_, v___x_1904_);
v___x_1906_ = lean_unsigned_to_nat(1u);
v___x_1907_ = l_Lean_Syntax_getArg(v_x_1897_, v___x_1906_);
lean_dec(v_x_1897_);
v___x_1908_ = lean_unsigned_to_nat(2u);
v___x_1909_ = lean_mk_empty_array_with_capacity(v___x_1908_);
v___x_1910_ = lean_array_push(v___x_1909_, v_tk_1905_);
v___x_1911_ = lean_array_push(v___x_1910_, v___x_1907_);
v___x_1912_ = l_Lean_Fmt_fmtAppLike(v___x_1911_, v_a_1898_, v_a_1899_);
return v___x_1912_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtModCast___boxed(lean_object* v_x_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Lean_Fmt_fmtModCast(v_x_1913_, v_a_1914_, v_a_1915_);
lean_dec_ref(v_a_1914_);
return v_res_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1(){
_start:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1923_ = l_Lean_Fmt_fmtAttribute;
v___x_1924_ = ((lean_object*)(l_Lean_Fmt_fmtModCast___closed__1));
v___x_1925_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___closed__1));
v___x_1926_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtModCast___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1923_, v___x_1924_, v___x_1925_, v___x_1926_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___boxed(lean_object* v_a_1929_){
_start:
{
lean_object* v_res_1930_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1();
v_res_1930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1930_, 0, _res.v0);
}
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIncludeStr(lean_object* v_x_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1938_ = ((lean_object*)(l_Lean_Fmt_fmtIncludeStr___closed__1));
lean_inc(v_x_1935_);
v___x_1939_ = l_Lean_Syntax_isOfKind(v_x_1935_, v___x_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
lean_dec(v_x_1935_);
v___x_1940_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
lean_ctor_set(v___x_1941_, 1, v_a_1937_);
return v___x_1941_;
}
else
{
lean_object* v___x_1942_; lean_object* v_tk_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
v___x_1942_ = lean_unsigned_to_nat(0u);
v_tk_1943_ = l_Lean_Syntax_getArg(v_x_1935_, v___x_1942_);
v___x_1944_ = lean_unsigned_to_nat(1u);
v___x_1945_ = l_Lean_Syntax_getArg(v_x_1935_, v___x_1944_);
lean_dec(v_x_1935_);
v___x_1946_ = lean_unsigned_to_nat(2u);
v___x_1947_ = lean_mk_empty_array_with_capacity(v___x_1946_);
v___x_1948_ = lean_array_push(v___x_1947_, v_tk_1943_);
v___x_1949_ = lean_array_push(v___x_1948_, v___x_1945_);
v___x_1950_ = l_Lean_Fmt_fmtAppLike(v___x_1949_, v_a_1936_, v_a_1937_);
return v___x_1950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIncludeStr___boxed(lean_object* v_x_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_Fmt_fmtIncludeStr(v_x_1951_, v_a_1952_, v_a_1953_);
lean_dec_ref(v_a_1952_);
return v_res_1954_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1(){
_start:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1961_ = l_Lean_Fmt_fmtAttribute;
v___x_1962_ = ((lean_object*)(l_Lean_Fmt_fmtIncludeStr___closed__1));
v___x_1963_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___closed__1));
v___x_1964_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIncludeStr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1961_, v___x_1962_, v___x_1963_, v___x_1964_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___boxed(lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1();
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithAnnotateTerm(lean_object* v_x_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_){
_start:
{
lean_object* v___x_1976_; uint8_t v___x_1977_; 
v___x_1976_ = ((lean_object*)(l_Lean_Fmt_fmtWithAnnotateTerm___closed__1));
lean_inc(v_x_1973_);
v___x_1977_ = l_Lean_Syntax_isOfKind(v_x_1973_, v___x_1976_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; lean_object* v___x_1979_; 
lean_dec(v_x_1973_);
v___x_1978_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1979_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1978_);
lean_ctor_set(v___x_1979_, 1, v_a_1975_);
return v___x_1979_;
}
else
{
lean_object* v___x_1980_; lean_object* v_withAnnotateTermTk_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1980_ = lean_unsigned_to_nat(0u);
v_withAnnotateTermTk_1981_ = l_Lean_Syntax_getArg(v_x_1973_, v___x_1980_);
v___x_1982_ = lean_unsigned_to_nat(1u);
v___x_1983_ = l_Lean_Syntax_getArg(v_x_1973_, v___x_1982_);
v___x_1984_ = lean_unsigned_to_nat(2u);
v___x_1985_ = l_Lean_Syntax_getArg(v_x_1973_, v___x_1984_);
lean_dec(v_x_1973_);
v___x_1986_ = lean_unsigned_to_nat(3u);
v___x_1987_ = lean_mk_empty_array_with_capacity(v___x_1986_);
v___x_1988_ = lean_array_push(v___x_1987_, v_withAnnotateTermTk_1981_);
v___x_1989_ = lean_array_push(v___x_1988_, v___x_1983_);
v___x_1990_ = lean_array_push(v___x_1989_, v___x_1985_);
v___x_1991_ = l_Lean_Fmt_fmtAppLike(v___x_1990_, v_a_1974_, v_a_1975_);
return v___x_1991_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithAnnotateTerm___boxed(lean_object* v_x_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v_res_1995_; 
v_res_1995_ = l_Lean_Fmt_fmtWithAnnotateTerm(v_x_1992_, v_a_1993_, v_a_1994_);
lean_dec_ref(v_a_1993_);
return v_res_1995_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1(){
_start:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2002_ = l_Lean_Fmt_fmtAttribute;
v___x_2003_ = ((lean_object*)(l_Lean_Fmt_fmtWithAnnotateTerm___closed__1));
v___x_2004_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___closed__1));
v___x_2005_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtWithAnnotateTerm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2002_, v___x_2003_, v___x_2004_, v___x_2005_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___boxed(lean_object* v_a_2008_){
_start:
{
lean_object* v_res_2009_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1();
v_res_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2009_, 0, _res.v0);
}
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtByElab(lean_object* v_x_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_){
_start:
{
lean_object* v___x_2017_; uint8_t v___x_2018_; 
v___x_2017_ = ((lean_object*)(l_Lean_Fmt_fmtByElab___closed__1));
lean_inc(v_x_2014_);
v___x_2018_ = l_Lean_Syntax_isOfKind(v_x_2014_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_dec(v_x_2014_);
v___x_2019_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2019_);
lean_ctor_set(v___x_2020_, 1, v_a_2016_);
return v___x_2020_;
}
else
{
lean_object* v___x_2021_; lean_object* v_tk_2022_; lean_object* v___x_2023_; 
v___x_2021_ = lean_unsigned_to_nat(0u);
v_tk_2022_ = l_Lean_Syntax_getArg(v_x_2014_, v___x_2021_);
v___x_2023_ = l_Lean_Fmt_fmt(v_tk_2022_, v_a_2015_, v_a_2016_);
if (lean_ptr_tag(v___x_2023_) == 0)
{
lean_object* v_a_2024_; lean_object* v_a_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v_a_2024_ = lean_ctor_get(v___x_2023_, 0);
lean_inc(v_a_2024_);
v_a_2025_ = lean_ctor_get(v___x_2023_, 1);
lean_inc(v_a_2025_);
lean_dec_ref_known(v___x_2023_, 2);
v___x_2026_ = lean_unsigned_to_nat(1u);
v___x_2027_ = l_Lean_Syntax_getArg(v_x_2014_, v___x_2026_);
lean_dec(v_x_2014_);
v___x_2028_ = l_Lean_Fmt_fmt(v___x_2027_, v_a_2015_, v_a_2025_);
if (lean_ptr_tag(v___x_2028_) == 0)
{
lean_object* v_a_2029_; lean_object* v_a_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2039_; 
v_a_2029_ = lean_ctor_get(v___x_2028_, 0);
v_a_2030_ = lean_ctor_get(v___x_2028_, 1);
v_isSharedCheck_2039_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2039_ == 0)
{
v___x_2032_ = v___x_2028_;
v_isShared_2033_ = v_isSharedCheck_2039_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_a_2030_);
lean_inc(v_a_2029_);
lean_dec(v___x_2028_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2039_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
uint8_t v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2037_; 
v___x_2034_ = 1;
v___x_2035_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_2024_, v_a_2029_, v___x_2034_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 0, v___x_2035_);
v___x_2037_ = v___x_2032_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v___x_2035_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v_a_2030_);
v___x_2037_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
return v___x_2037_;
}
}
}
else
{
lean_dec(v_a_2024_);
return v___x_2028_;
}
}
else
{
lean_dec(v_x_2014_);
return v___x_2023_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtByElab___boxed(lean_object* v_x_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Lean_Fmt_fmtByElab(v_x_2040_, v_a_2041_, v_a_2042_);
lean_dec_ref(v_a_2041_);
return v_res_2043_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1(){
_start:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2050_ = l_Lean_Fmt_fmtAttribute;
v___x_2051_ = ((lean_object*)(l_Lean_Fmt_fmtByElab___closed__1));
v___x_2052_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___closed__1));
v___x_2053_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtByElab___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2050_, v___x_2051_, v___x_2052_, v___x_2053_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___boxed(lean_object* v_a_2056_){
_start:
{
lean_object* v_res_2057_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1();
v_res_2057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2057_, 0, _res.v0);
}
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecated(lean_object* v_x_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v___x_2072_; uint8_t v___x_2073_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2133_; lean_object* v___y_2134_; lean_object* v___y_2135_; lean_object* v___y_2136_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___y_2166_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v___y_2169_; 
v___x_2072_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__1));
lean_inc(v_x_2069_);
v___x_2073_ = l_Lean_Syntax_isOfKind(v_x_2069_, v___x_2072_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
lean_dec(v_x_2069_);
v___x_2184_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2184_);
lean_ctor_set(v___x_2185_, 1, v_a_2071_);
return v___x_2185_;
}
else
{
lean_object* v___x_2186_; lean_object* v_tk_2187_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v_lbTk_x3f_2192_; lean_object* v_sinceTk_x3f_2193_; lean_object* v_colonEqTk_x3f_2194_; lean_object* v_since_x3f_2195_; lean_object* v_rbTk_x3f_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___x_2213_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v_typeChanged_x3f_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v_msg_x3f_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v_id_x3f_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___x_2280_; uint8_t v___x_2281_; 
v___x_2186_ = lean_unsigned_to_nat(0u);
v_tk_2187_ = l_Lean_Syntax_getArg(v_x_2069_, v___x_2186_);
v___x_2213_ = lean_unsigned_to_nat(1u);
v___x_2280_ = l_Lean_Syntax_getArg(v_x_2069_, v___x_2213_);
v___x_2281_ = l_Lean_Syntax_isNone(v___x_2280_);
if (v___x_2281_ == 0)
{
uint8_t v___x_2282_; 
lean_inc(v___x_2280_);
v___x_2282_ = l_Lean_Syntax_matchesNull(v___x_2280_, v___x_2213_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; lean_object* v___x_2284_; 
lean_dec(v___x_2280_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2283_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
lean_ctor_set(v___x_2284_, 1, v_a_2071_);
return v___x_2284_;
}
else
{
lean_object* v_id_x3f_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v_id_x3f_2285_ = l_Lean_Syntax_getArg(v___x_2280_, v___x_2186_);
lean_dec(v___x_2280_);
v___x_2286_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__6));
lean_inc(v_id_x3f_2285_);
v___x_2287_ = l_Lean_Syntax_isOfKind(v_id_x3f_2285_, v___x_2286_);
if (v___x_2287_ == 0)
{
lean_object* v___x_2288_; lean_object* v___x_2289_; 
lean_dec(v_id_x3f_2285_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2288_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2288_);
lean_ctor_set(v___x_2289_, 1, v_a_2071_);
return v___x_2289_;
}
else
{
lean_object* v___x_2290_; 
v___x_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2290_, 0, v_id_x3f_2285_);
v_id_x3f_2264_ = v___x_2290_;
v___y_2265_ = v_a_2070_;
v___y_2266_ = v_a_2071_;
goto v___jp_2263_;
}
}
}
else
{
lean_object* v___x_2291_; 
lean_dec(v___x_2280_);
v___x_2291_ = lean_box(0);
v_id_x3f_2264_ = v___x_2291_;
v___y_2265_ = v_a_2070_;
v___y_2266_ = v_a_2071_;
goto v___jp_2263_;
}
v___jp_2188_:
{
lean_object* v___x_2199_; 
v___x_2199_ = l_Lean_Fmt_fmt(v_tk_2187_, v___y_2197_, v___y_2198_);
if (lean_ptr_tag(v___x_2199_) == 0)
{
if (!lean_is_scalar(v___y_2189_))
{
lean_object* v_a_2203_; lean_object* v_a_2204_; lean_object* v_val_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
v_a_2203_ = lean_ctor_get(v___x_2199_, 0);
lean_inc(v_a_2203_);
v_a_2204_ = lean_ctor_get(v___x_2199_, 1);
lean_inc(v_a_2204_);
lean_dec_ref_known(v___x_2199_, 2);
v_val_2205_ = lean_ctor_get(v___y_2189_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v___y_2189_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2207_ = v___y_2189_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_val_2205_);
lean_dec(v___y_2189_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_val_2205_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
v___y_2159_ = v_colonEqTk_x3f_2194_;
v___y_2160_ = v_a_2204_;
v___y_2161_ = v___y_2190_;
v___y_2162_ = v_since_x3f_2195_;
v___y_2163_ = v_lbTk_x3f_2192_;
v___y_2164_ = v_sinceTk_x3f_2193_;
v___y_2165_ = v_a_2203_;
v___y_2166_ = v___y_2197_;
v___y_2167_ = v_rbTk_x3f_2196_;
v___y_2168_ = v___y_2191_;
v___y_2169_ = v___x_2210_;
goto v___jp_2158_;
}
}
}
else
{
lean_object* v_a_2200_; lean_object* v_a_2201_; lean_object* v___x_2202_; 
v_a_2200_ = lean_ctor_get(v___x_2199_, 0);
lean_inc(v_a_2200_);
v_a_2201_ = lean_ctor_get(v___x_2199_, 1);
lean_inc(v_a_2201_);
lean_dec_ref_known(v___x_2199_, 2);
v___x_2202_ = lean_box(0);
v___y_2159_ = v_colonEqTk_x3f_2194_;
v___y_2160_ = v_a_2201_;
v___y_2161_ = v___y_2190_;
v___y_2162_ = v_since_x3f_2195_;
v___y_2163_ = v_lbTk_x3f_2192_;
v___y_2164_ = v_sinceTk_x3f_2193_;
v___y_2165_ = v_a_2200_;
v___y_2166_ = v___y_2197_;
v___y_2167_ = v_rbTk_x3f_2196_;
v___y_2168_ = v___y_2191_;
v___y_2169_ = v___x_2202_;
goto v___jp_2158_;
}
}
else
{
lean_dec(v_rbTk_x3f_2196_);
lean_dec(v_since_x3f_2195_);
lean_dec(v_colonEqTk_x3f_2194_);
lean_dec(v_sinceTk_x3f_2193_);
lean_dec(v_lbTk_x3f_2192_);
lean_dec(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec(v___y_2189_);
return v___x_2199_;
}
}
v___jp_2214_:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2222_ = lean_unsigned_to_nat(4u);
v___x_2223_ = l_Lean_Syntax_getArg(v_x_2069_, v___x_2222_);
lean_dec(v_x_2069_);
v___x_2224_ = l_Lean_Syntax_isNone(v___x_2223_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2225_; uint8_t v___x_2226_; 
v___x_2225_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2223_);
v___x_2226_ = l_Lean_Syntax_matchesNull(v___x_2223_, v___x_2225_);
if (v___x_2226_ == 0)
{
lean_object* v___x_2227_; lean_object* v___x_2228_; 
lean_dec(v___x_2223_);
lean_dec(v_typeChanged_x3f_2219_);
lean_dec(v___y_2218_);
lean_dec(v___y_2216_);
lean_dec(v_tk_2187_);
v___x_2227_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2227_);
lean_ctor_set(v___x_2228_, 1, v___y_2221_);
return v___x_2228_;
}
else
{
lean_object* v_since_x3f_2229_; lean_object* v___x_2230_; uint8_t v___x_2231_; 
v_since_x3f_2229_ = l_Lean_Syntax_getArg(v___x_2223_, v___y_2215_);
v___x_2230_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__3));
lean_inc(v_since_x3f_2229_);
v___x_2231_ = l_Lean_Syntax_isOfKind(v_since_x3f_2229_, v___x_2230_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; lean_object* v___x_2233_; 
lean_dec(v_since_x3f_2229_);
lean_dec(v___x_2223_);
lean_dec(v_typeChanged_x3f_2219_);
lean_dec(v___y_2218_);
lean_dec(v___y_2216_);
lean_dec(v_tk_2187_);
v___x_2232_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2232_);
lean_ctor_set(v___x_2233_, 1, v___y_2221_);
return v___x_2233_;
}
else
{
lean_object* v_lbTk_x3f_2234_; lean_object* v_sinceTk_x3f_2235_; lean_object* v_colonEqTk_x3f_2236_; lean_object* v_rbTk_x3f_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v_lbTk_x3f_2234_ = l_Lean_Syntax_getArg(v___x_2223_, v___x_2186_);
v_sinceTk_x3f_2235_ = l_Lean_Syntax_getArg(v___x_2223_, v___x_2213_);
v_colonEqTk_x3f_2236_ = l_Lean_Syntax_getArg(v___x_2223_, v___y_2217_);
v_rbTk_x3f_2237_ = l_Lean_Syntax_getArg(v___x_2223_, v___x_2222_);
lean_dec(v___x_2223_);
v___x_2238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2238_, 0, v_lbTk_x3f_2234_);
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v_sinceTk_x3f_2235_);
v___x_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2240_, 0, v_colonEqTk_x3f_2236_);
v___x_2241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2241_, 0, v_since_x3f_2229_);
v___x_2242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2242_, 0, v_rbTk_x3f_2237_);
v___y_2189_ = v___y_2216_;
v___y_2190_ = v___y_2218_;
v___y_2191_ = v_typeChanged_x3f_2219_;
v_lbTk_x3f_2192_ = v___x_2238_;
v_sinceTk_x3f_2193_ = v___x_2239_;
v_colonEqTk_x3f_2194_ = v___x_2240_;
v_since_x3f_2195_ = v___x_2241_;
v_rbTk_x3f_2196_ = v___x_2242_;
v___y_2197_ = v___y_2220_;
v___y_2198_ = v___y_2221_;
goto v___jp_2188_;
}
}
}
else
{
lean_object* v___x_2243_; 
lean_dec(v___x_2223_);
v___x_2243_ = lean_box(0);
v___y_2189_ = v___y_2216_;
v___y_2190_ = v___y_2218_;
v___y_2191_ = v_typeChanged_x3f_2219_;
v_lbTk_x3f_2192_ = v___x_2243_;
v_sinceTk_x3f_2193_ = v___x_2243_;
v_colonEqTk_x3f_2194_ = v___x_2243_;
v_since_x3f_2195_ = v___x_2243_;
v_rbTk_x3f_2196_ = v___x_2243_;
v___y_2197_ = v___y_2220_;
v___y_2198_ = v___y_2221_;
goto v___jp_2188_;
}
}
v___jp_2244_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; uint8_t v___x_2252_; 
v___x_2250_ = lean_unsigned_to_nat(3u);
v___x_2251_ = l_Lean_Syntax_getArg(v_x_2069_, v___x_2250_);
v___x_2252_ = l_Lean_Syntax_isNone(v___x_2251_);
if (v___x_2252_ == 0)
{
uint8_t v___x_2253_; 
lean_inc(v___x_2251_);
v___x_2253_ = l_Lean_Syntax_matchesNull(v___x_2251_, v___x_2213_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2255_; 
lean_dec(v___x_2251_);
lean_dec(v_msg_x3f_2247_);
lean_dec(v___y_2245_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2254_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
lean_ctor_set(v___x_2255_, 1, v___y_2249_);
return v___x_2255_;
}
else
{
lean_object* v_typeChanged_x3f_2256_; lean_object* v___x_2257_; uint8_t v___x_2258_; 
v_typeChanged_x3f_2256_ = l_Lean_Syntax_getArg(v___x_2251_, v___x_2186_);
lean_dec(v___x_2251_);
v___x_2257_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__5));
lean_inc(v_typeChanged_x3f_2256_);
v___x_2258_ = l_Lean_Syntax_isOfKind(v_typeChanged_x3f_2256_, v___x_2257_);
if (v___x_2258_ == 0)
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
lean_dec(v_typeChanged_x3f_2256_);
lean_dec(v_msg_x3f_2247_);
lean_dec(v___y_2245_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2259_);
lean_ctor_set(v___x_2260_, 1, v___y_2249_);
return v___x_2260_;
}
else
{
lean_object* v___x_2261_; 
v___x_2261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2261_, 0, v_typeChanged_x3f_2256_);
v___y_2215_ = v___x_2250_;
v___y_2216_ = v___y_2245_;
v___y_2217_ = v___y_2246_;
v___y_2218_ = v_msg_x3f_2247_;
v_typeChanged_x3f_2219_ = v___x_2261_;
v___y_2220_ = v___y_2248_;
v___y_2221_ = v___y_2249_;
goto v___jp_2214_;
}
}
}
else
{
lean_object* v___x_2262_; 
lean_dec(v___x_2251_);
v___x_2262_ = lean_box(0);
v___y_2215_ = v___x_2250_;
v___y_2216_ = v___y_2245_;
v___y_2217_ = v___y_2246_;
v___y_2218_ = v_msg_x3f_2247_;
v_typeChanged_x3f_2219_ = v___x_2262_;
v___y_2220_ = v___y_2248_;
v___y_2221_ = v___y_2249_;
goto v___jp_2214_;
}
}
v___jp_2263_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2267_ = lean_unsigned_to_nat(2u);
v___x_2268_ = l_Lean_Syntax_getArg(v_x_2069_, v___x_2267_);
v___x_2269_ = l_Lean_Syntax_isNone(v___x_2268_);
if (v___x_2269_ == 0)
{
uint8_t v___x_2270_; 
lean_inc(v___x_2268_);
v___x_2270_ = l_Lean_Syntax_matchesNull(v___x_2268_, v___x_2213_);
if (v___x_2270_ == 0)
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_dec(v___x_2268_);
lean_dec(v_id_x3f_2264_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2271_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2271_);
lean_ctor_set(v___x_2272_, 1, v___y_2266_);
return v___x_2272_;
}
else
{
lean_object* v_msg_x3f_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v_msg_x3f_2273_ = l_Lean_Syntax_getArg(v___x_2268_, v___x_2186_);
lean_dec(v___x_2268_);
v___x_2274_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__3));
lean_inc(v_msg_x3f_2273_);
v___x_2275_ = l_Lean_Syntax_isOfKind(v_msg_x3f_2273_, v___x_2274_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; lean_object* v___x_2277_; 
lean_dec(v_msg_x3f_2273_);
lean_dec(v_id_x3f_2264_);
lean_dec(v_tk_2187_);
lean_dec(v_x_2069_);
v___x_2276_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2276_);
lean_ctor_set(v___x_2277_, 1, v___y_2266_);
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; 
v___x_2278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2278_, 0, v_msg_x3f_2273_);
v___y_2245_ = v_id_x3f_2264_;
v___y_2246_ = v___x_2267_;
v_msg_x3f_2247_ = v___x_2278_;
v___y_2248_ = v___y_2265_;
v___y_2249_ = v___y_2266_;
goto v___jp_2244_;
}
}
}
else
{
lean_object* v___x_2279_; 
lean_dec(v___x_2268_);
v___x_2279_ = lean_box(0);
v___y_2245_ = v_id_x3f_2264_;
v___y_2246_ = v___x_2267_;
v_msg_x3f_2247_ = v___x_2279_;
v___y_2248_ = v___y_2265_;
v___y_2249_ = v___y_2266_;
goto v___jp_2244_;
}
}
}
v___jp_2074_:
{
lean_object* v___x_2086_; 
v___x_2086_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2082_, v___y_2081_, v___y_2078_, v___y_2085_, v___y_2084_, v___y_2080_, v___y_2083_);
if (lean_ptr_tag(v___x_2086_) == 0)
{
lean_object* v_a_2087_; lean_object* v_a_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2105_; 
v_a_2087_ = lean_ctor_get(v___x_2086_, 0);
v_a_2088_ = lean_ctor_get(v___x_2086_, 1);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___x_2086_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2090_ = v___x_2086_;
v_isShared_2091_ = v_isSharedCheck_2105_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_a_2088_);
lean_inc(v_a_2087_);
lean_dec(v___x_2086_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2105_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; uint8_t v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2103_; 
v___x_2092_ = lean_unsigned_to_nat(5u);
v___x_2093_ = lean_mk_empty_array_with_capacity(v___x_2092_);
v___x_2094_ = lean_array_push(v___x_2093_, v___y_2079_);
v___x_2095_ = lean_array_push(v___x_2094_, v___y_2075_);
v___x_2096_ = lean_array_push(v___x_2095_, v___y_2077_);
v___x_2097_ = lean_array_push(v___x_2096_, v___y_2076_);
v___x_2098_ = lean_array_push(v___x_2097_, v_a_2087_);
v___x_2099_ = 0;
v___x_2100_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2100_, 0, v___x_2073_);
lean_ctor_set_uint8(v___x_2100_, 1, v___x_2099_);
lean_ctor_set_uint8(v___x_2100_, 2, v___x_2099_);
lean_ctor_set_uint8(v___x_2100_, 3, v___x_2099_);
v___x_2101_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2098_, v___x_2100_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 0, v___x_2101_);
v___x_2103_ = v___x_2090_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v_a_2088_);
v___x_2103_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
return v___x_2103_;
}
}
}
else
{
lean_dec_ref(v___y_2079_);
lean_dec_ref(v___y_2077_);
lean_dec_ref(v___y_2076_);
lean_dec_ref(v___y_2075_);
return v___x_2086_;
}
}
v___jp_2106_:
{
lean_object* v___x_2118_; 
v___x_2118_ = l_Lean_Fmt_fmt_x3f(v___y_2117_, v___y_2115_, v___y_2114_);
if (lean_ptr_tag(v___x_2118_) == 0)
{
if (!lean_is_scalar(v___y_2110_))
{
lean_object* v_a_2122_; lean_object* v_a_2123_; lean_object* v_val_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2131_; 
v_a_2122_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2122_);
v_a_2123_ = lean_ctor_get(v___x_2118_, 1);
lean_inc(v_a_2123_);
lean_dec_ref_known(v___x_2118_, 2);
v_val_2124_ = lean_ctor_get(v___y_2110_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___y_2110_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2126_ = v___y_2110_;
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_val_2124_);
lean_dec(v___y_2110_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___x_2129_; 
if (v_isShared_2127_ == 0)
{
v___x_2129_ = v___x_2126_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_val_2124_);
v___x_2129_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
v___y_2075_ = v___y_2107_;
v___y_2076_ = v_a_2122_;
v___y_2077_ = v___y_2108_;
v___y_2078_ = v___y_2109_;
v___y_2079_ = v___y_2113_;
v___y_2080_ = v___y_2115_;
v___y_2081_ = v___y_2112_;
v___y_2082_ = v___y_2111_;
v___y_2083_ = v_a_2123_;
v___y_2084_ = v___y_2116_;
v___y_2085_ = v___x_2129_;
goto v___jp_2074_;
}
}
}
else
{
lean_object* v_a_2119_; lean_object* v_a_2120_; lean_object* v___x_2121_; 
v_a_2119_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2119_);
v_a_2120_ = lean_ctor_get(v___x_2118_, 1);
lean_inc(v_a_2120_);
lean_dec_ref_known(v___x_2118_, 2);
v___x_2121_ = lean_box(0);
v___y_2075_ = v___y_2107_;
v___y_2076_ = v_a_2119_;
v___y_2077_ = v___y_2108_;
v___y_2078_ = v___y_2109_;
v___y_2079_ = v___y_2113_;
v___y_2080_ = v___y_2115_;
v___y_2081_ = v___y_2112_;
v___y_2082_ = v___y_2111_;
v___y_2083_ = v_a_2120_;
v___y_2084_ = v___y_2116_;
v___y_2085_ = v___x_2121_;
goto v___jp_2074_;
}
}
else
{
lean_dec(v___y_2116_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
lean_dec_ref(v___y_2107_);
return v___x_2118_;
}
}
v___jp_2132_:
{
lean_object* v___x_2144_; 
v___x_2144_ = l_Lean_Fmt_fmt_x3f(v___y_2143_, v___y_2140_, v___y_2135_);
if (lean_ptr_tag(v___x_2144_) == 0)
{
if (!lean_is_scalar(v___y_2142_))
{
lean_object* v_a_2148_; lean_object* v_a_2149_; lean_object* v_val_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2157_; 
v_a_2148_ = lean_ctor_get(v___x_2144_, 0);
lean_inc(v_a_2148_);
v_a_2149_ = lean_ctor_get(v___x_2144_, 1);
lean_inc(v_a_2149_);
lean_dec_ref_known(v___x_2144_, 2);
v_val_2150_ = lean_ctor_get(v___y_2142_, 0);
v_isSharedCheck_2157_ = !lean_is_exclusive(v___y_2142_);
if (v_isSharedCheck_2157_ == 0)
{
v___x_2152_ = v___y_2142_;
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
else
{
lean_inc(v_val_2150_);
lean_dec(v___y_2142_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v___x_2155_; 
if (v_isShared_2153_ == 0)
{
v___x_2155_ = v___x_2152_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v_val_2150_);
v___x_2155_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
v___y_2107_ = v___y_2133_;
v___y_2108_ = v_a_2148_;
v___y_2109_ = v___y_2134_;
v___y_2110_ = v___y_2139_;
v___y_2111_ = v___y_2138_;
v___y_2112_ = v___y_2137_;
v___y_2113_ = v___y_2136_;
v___y_2114_ = v_a_2149_;
v___y_2115_ = v___y_2140_;
v___y_2116_ = v___y_2141_;
v___y_2117_ = v___x_2155_;
goto v___jp_2106_;
}
}
}
else
{
lean_object* v_a_2145_; lean_object* v_a_2146_; lean_object* v___x_2147_; 
v_a_2145_ = lean_ctor_get(v___x_2144_, 0);
lean_inc(v_a_2145_);
v_a_2146_ = lean_ctor_get(v___x_2144_, 1);
lean_inc(v_a_2146_);
lean_dec_ref_known(v___x_2144_, 2);
v___x_2147_ = lean_box(0);
v___y_2107_ = v___y_2133_;
v___y_2108_ = v_a_2145_;
v___y_2109_ = v___y_2134_;
v___y_2110_ = v___y_2139_;
v___y_2111_ = v___y_2138_;
v___y_2112_ = v___y_2137_;
v___y_2113_ = v___y_2136_;
v___y_2114_ = v_a_2146_;
v___y_2115_ = v___y_2140_;
v___y_2116_ = v___y_2141_;
v___y_2117_ = v___x_2147_;
goto v___jp_2106_;
}
}
else
{
lean_dec(v___y_2142_);
lean_dec(v___y_2141_);
lean_dec(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
return v___x_2144_;
}
}
v___jp_2158_:
{
lean_object* v___x_2170_; 
v___x_2170_ = l_Lean_Fmt_fmt_x3f(v___y_2169_, v___y_2166_, v___y_2160_);
if (lean_ptr_tag(v___x_2170_) == 0)
{
if (!lean_is_scalar(v___y_2161_))
{
lean_object* v_a_2174_; lean_object* v_a_2175_; lean_object* v_val_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2183_; 
v_a_2174_ = lean_ctor_get(v___x_2170_, 0);
lean_inc(v_a_2174_);
v_a_2175_ = lean_ctor_get(v___x_2170_, 1);
lean_inc(v_a_2175_);
lean_dec_ref_known(v___x_2170_, 2);
v_val_2176_ = lean_ctor_get(v___y_2161_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___y_2161_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2178_ = v___y_2161_;
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_val_2176_);
lean_dec(v___y_2161_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2181_; 
if (v_isShared_2179_ == 0)
{
v___x_2181_ = v___x_2178_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_val_2176_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
v___y_2133_ = v_a_2174_;
v___y_2134_ = v___y_2159_;
v___y_2135_ = v_a_2175_;
v___y_2136_ = v___y_2165_;
v___y_2137_ = v___y_2164_;
v___y_2138_ = v___y_2163_;
v___y_2139_ = v___y_2162_;
v___y_2140_ = v___y_2166_;
v___y_2141_ = v___y_2167_;
v___y_2142_ = v___y_2168_;
v___y_2143_ = v___x_2181_;
goto v___jp_2132_;
}
}
}
else
{
lean_object* v_a_2171_; lean_object* v_a_2172_; lean_object* v___x_2173_; 
v_a_2171_ = lean_ctor_get(v___x_2170_, 0);
lean_inc(v_a_2171_);
v_a_2172_ = lean_ctor_get(v___x_2170_, 1);
lean_inc(v_a_2172_);
lean_dec_ref_known(v___x_2170_, 2);
v___x_2173_ = lean_box(0);
v___y_2133_ = v_a_2171_;
v___y_2134_ = v___y_2159_;
v___y_2135_ = v_a_2172_;
v___y_2136_ = v___y_2165_;
v___y_2137_ = v___y_2164_;
v___y_2138_ = v___y_2163_;
v___y_2139_ = v___y_2162_;
v___y_2140_ = v___y_2166_;
v___y_2141_ = v___y_2167_;
v___y_2142_ = v___y_2168_;
v___y_2143_ = v___x_2173_;
goto v___jp_2132_;
}
}
else
{
lean_dec(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec(v___y_2159_);
return v___x_2170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecated___boxed(lean_object* v_x_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
v_res_2295_ = l_Lean_Fmt_fmtDeprecated(v_x_2292_, v_a_2293_, v_a_2294_);
lean_dec_ref(v_a_2293_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1(){
_start:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2302_ = l_Lean_Fmt_fmtAttribute;
v___x_2303_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__1));
v___x_2304_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___closed__1));
v___x_2305_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeprecated___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2302_, v___x_2303_, v___x_2304_, v___x_2305_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___boxed(lean_object* v_a_2308_){
_start:
{
lean_object* v_res_2309_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1();
v_res_2309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2309_, 0, _res.v0);
}
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecatedArg(lean_object* v_x_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v___x_2317_; uint8_t v___x_2318_; 
v___x_2317_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecatedArg___closed__1));
lean_inc(v_x_2314_);
v___x_2318_ = l_Lean_Syntax_isOfKind(v_x_2314_, v___x_2317_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
lean_dec(v_x_2314_);
v___x_2319_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2320_, 0, v___x_2319_);
lean_ctor_set(v___x_2320_, 1, v_a_2316_);
return v___x_2320_;
}
else
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2394_; 
v___x_2321_ = lean_unsigned_to_nat(1u);
v___x_2322_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2321_);
v___x_2323_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__6));
lean_inc(v___x_2322_);
v___x_2324_ = l_Lean_Syntax_isOfKind(v___x_2322_, v___x_2323_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
lean_dec(v___x_2322_);
lean_dec(v_x_2314_);
v___x_2409_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2409_);
lean_ctor_set(v___x_2410_, 1, v_a_2316_);
return v___x_2410_;
}
else
{
lean_object* v___x_2411_; lean_object* v_tk_2412_; lean_object* v___y_2414_; lean_object* v___y_2415_; lean_object* v_lbTk_x3f_2416_; lean_object* v_sinceTk_x3f_2417_; lean_object* v_colonEqTk_x3f_2418_; lean_object* v_since_x3f_2419_; lean_object* v_rbTk_x3f_2420_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___x_2440_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v_msg_x3f_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v_new_x3f_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v___x_2486_; uint8_t v___x_2487_; 
v___x_2411_ = lean_unsigned_to_nat(0u);
v_tk_2412_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2411_);
v___x_2440_ = lean_unsigned_to_nat(2u);
v___x_2486_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2440_);
v___x_2487_ = l_Lean_Syntax_isNone(v___x_2486_);
if (v___x_2487_ == 0)
{
uint8_t v___x_2488_; 
lean_inc(v___x_2486_);
v___x_2488_ = l_Lean_Syntax_matchesNull(v___x_2486_, v___x_2321_);
if (v___x_2488_ == 0)
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
lean_dec(v___x_2486_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
lean_dec(v_x_2314_);
v___x_2489_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2489_);
lean_ctor_set(v___x_2490_, 1, v_a_2316_);
return v___x_2490_;
}
else
{
lean_object* v_new_x3f_2491_; uint8_t v___x_2492_; 
v_new_x3f_2491_ = l_Lean_Syntax_getArg(v___x_2486_, v___x_2411_);
lean_dec(v___x_2486_);
lean_inc(v_new_x3f_2491_);
v___x_2492_ = l_Lean_Syntax_isOfKind(v_new_x3f_2491_, v___x_2323_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
lean_dec(v_new_x3f_2491_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
lean_dec(v_x_2314_);
v___x_2493_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2493_);
lean_ctor_set(v___x_2494_, 1, v_a_2316_);
return v___x_2494_;
}
else
{
lean_object* v___x_2495_; 
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v_new_x3f_2491_);
v_new_x3f_2470_ = v___x_2495_;
v___y_2471_ = v_a_2315_;
v___y_2472_ = v_a_2316_;
goto v___jp_2469_;
}
}
}
else
{
lean_object* v___x_2496_; 
lean_dec(v___x_2486_);
v___x_2496_ = lean_box(0);
v_new_x3f_2470_ = v___x_2496_;
v___y_2471_ = v_a_2315_;
v___y_2472_ = v_a_2316_;
goto v___jp_2469_;
}
v___jp_2413_:
{
lean_object* v___x_2423_; 
v___x_2423_ = l_Lean_Fmt_fmt(v_tk_2412_, v___y_2421_, v___y_2422_);
if (lean_ptr_tag(v___x_2423_) == 0)
{
lean_object* v_a_2424_; lean_object* v_a_2425_; lean_object* v___x_2426_; 
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2424_);
v_a_2425_ = lean_ctor_get(v___x_2423_, 1);
lean_inc(v_a_2425_);
lean_dec_ref_known(v___x_2423_, 2);
v___x_2426_ = l_Lean_Fmt_fmt(v___x_2322_, v___y_2421_, v_a_2425_);
if (lean_ptr_tag(v___x_2426_) == 0)
{
if (!lean_is_scalar(v___y_2415_))
{
lean_object* v_a_2430_; lean_object* v_a_2431_; lean_object* v_val_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2439_; 
v_a_2430_ = lean_ctor_get(v___x_2426_, 0);
lean_inc(v_a_2430_);
v_a_2431_ = lean_ctor_get(v___x_2426_, 1);
lean_inc(v_a_2431_);
lean_dec_ref_known(v___x_2426_, 2);
v_val_2432_ = lean_ctor_get(v___y_2415_, 0);
v_isSharedCheck_2439_ = !lean_is_exclusive(v___y_2415_);
if (v_isSharedCheck_2439_ == 0)
{
v___x_2434_ = v___y_2415_;
v_isShared_2435_ = v_isSharedCheck_2439_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_val_2432_);
lean_dec(v___y_2415_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2439_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2437_; 
if (v_isShared_2435_ == 0)
{
v___x_2437_ = v___x_2434_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_val_2432_);
v___x_2437_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
v___y_2384_ = v_rbTk_x3f_2420_;
v___y_2385_ = v_a_2431_;
v___y_2386_ = v_since_x3f_2419_;
v___y_2387_ = v_sinceTk_x3f_2417_;
v___y_2388_ = v_lbTk_x3f_2416_;
v___y_2389_ = v___y_2421_;
v___y_2390_ = v___y_2414_;
v___y_2391_ = v_a_2424_;
v___y_2392_ = v_colonEqTk_x3f_2418_;
v___y_2393_ = v_a_2430_;
v___y_2394_ = v___x_2437_;
goto v___jp_2383_;
}
}
}
else
{
lean_object* v_a_2427_; lean_object* v_a_2428_; lean_object* v___x_2429_; 
v_a_2427_ = lean_ctor_get(v___x_2426_, 0);
lean_inc(v_a_2427_);
v_a_2428_ = lean_ctor_get(v___x_2426_, 1);
lean_inc(v_a_2428_);
lean_dec_ref_known(v___x_2426_, 2);
v___x_2429_ = lean_box(0);
v___y_2384_ = v_rbTk_x3f_2420_;
v___y_2385_ = v_a_2428_;
v___y_2386_ = v_since_x3f_2419_;
v___y_2387_ = v_sinceTk_x3f_2417_;
v___y_2388_ = v_lbTk_x3f_2416_;
v___y_2389_ = v___y_2421_;
v___y_2390_ = v___y_2414_;
v___y_2391_ = v_a_2424_;
v___y_2392_ = v_colonEqTk_x3f_2418_;
v___y_2393_ = v_a_2427_;
v___y_2394_ = v___x_2429_;
goto v___jp_2383_;
}
}
else
{
lean_dec(v_a_2424_);
lean_dec(v_rbTk_x3f_2420_);
lean_dec(v_since_x3f_2419_);
lean_dec(v_colonEqTk_x3f_2418_);
lean_dec(v_sinceTk_x3f_2417_);
lean_dec(v_lbTk_x3f_2416_);
lean_dec(v___y_2415_);
lean_dec(v___y_2414_);
return v___x_2426_;
}
}
else
{
lean_dec(v_rbTk_x3f_2420_);
lean_dec(v_since_x3f_2419_);
lean_dec(v_colonEqTk_x3f_2418_);
lean_dec(v_sinceTk_x3f_2417_);
lean_dec(v_lbTk_x3f_2416_);
lean_dec(v___y_2415_);
lean_dec(v___y_2414_);
lean_dec(v___x_2322_);
return v___x_2423_;
}
}
v___jp_2441_:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2447_ = lean_unsigned_to_nat(4u);
v___x_2448_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2447_);
lean_dec(v_x_2314_);
v___x_2449_ = l_Lean_Syntax_isNone(v___x_2448_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; uint8_t v___x_2451_; 
v___x_2450_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2448_);
v___x_2451_ = l_Lean_Syntax_matchesNull(v___x_2448_, v___x_2450_);
if (v___x_2451_ == 0)
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
lean_dec(v___x_2448_);
lean_dec(v_msg_x3f_2444_);
lean_dec(v___y_2443_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
v___x_2452_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2452_);
lean_ctor_set(v___x_2453_, 1, v___y_2446_);
return v___x_2453_;
}
else
{
lean_object* v_since_x3f_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; 
v_since_x3f_2454_ = l_Lean_Syntax_getArg(v___x_2448_, v___y_2442_);
v___x_2455_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__3));
lean_inc(v_since_x3f_2454_);
v___x_2456_ = l_Lean_Syntax_isOfKind(v_since_x3f_2454_, v___x_2455_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
lean_dec(v_since_x3f_2454_);
lean_dec(v___x_2448_);
lean_dec(v_msg_x3f_2444_);
lean_dec(v___y_2443_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
v___x_2457_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2457_);
lean_ctor_set(v___x_2458_, 1, v___y_2446_);
return v___x_2458_;
}
else
{
lean_object* v_lbTk_x3f_2459_; lean_object* v_sinceTk_x3f_2460_; lean_object* v_colonEqTk_x3f_2461_; lean_object* v_rbTk_x3f_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; 
v_lbTk_x3f_2459_ = l_Lean_Syntax_getArg(v___x_2448_, v___x_2411_);
v_sinceTk_x3f_2460_ = l_Lean_Syntax_getArg(v___x_2448_, v___x_2321_);
v_colonEqTk_x3f_2461_ = l_Lean_Syntax_getArg(v___x_2448_, v___x_2440_);
v_rbTk_x3f_2462_ = l_Lean_Syntax_getArg(v___x_2448_, v___x_2447_);
lean_dec(v___x_2448_);
v___x_2463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2463_, 0, v_lbTk_x3f_2459_);
v___x_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2464_, 0, v_sinceTk_x3f_2460_);
v___x_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2465_, 0, v_colonEqTk_x3f_2461_);
v___x_2466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2466_, 0, v_since_x3f_2454_);
v___x_2467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2467_, 0, v_rbTk_x3f_2462_);
v___y_2414_ = v_msg_x3f_2444_;
v___y_2415_ = v___y_2443_;
v_lbTk_x3f_2416_ = v___x_2463_;
v_sinceTk_x3f_2417_ = v___x_2464_;
v_colonEqTk_x3f_2418_ = v___x_2465_;
v_since_x3f_2419_ = v___x_2466_;
v_rbTk_x3f_2420_ = v___x_2467_;
v___y_2421_ = v___y_2445_;
v___y_2422_ = v___y_2446_;
goto v___jp_2413_;
}
}
}
else
{
lean_object* v___x_2468_; 
lean_dec(v___x_2448_);
v___x_2468_ = lean_box(0);
v___y_2414_ = v_msg_x3f_2444_;
v___y_2415_ = v___y_2443_;
v_lbTk_x3f_2416_ = v___x_2468_;
v_sinceTk_x3f_2417_ = v___x_2468_;
v_colonEqTk_x3f_2418_ = v___x_2468_;
v_since_x3f_2419_ = v___x_2468_;
v_rbTk_x3f_2420_ = v___x_2468_;
v___y_2421_ = v___y_2445_;
v___y_2422_ = v___y_2446_;
goto v___jp_2413_;
}
}
v___jp_2469_:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; uint8_t v___x_2475_; 
v___x_2473_ = lean_unsigned_to_nat(3u);
v___x_2474_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2473_);
v___x_2475_ = l_Lean_Syntax_isNone(v___x_2474_);
if (v___x_2475_ == 0)
{
uint8_t v___x_2476_; 
lean_inc(v___x_2474_);
v___x_2476_ = l_Lean_Syntax_matchesNull(v___x_2474_, v___x_2321_);
if (v___x_2476_ == 0)
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
lean_dec(v___x_2474_);
lean_dec(v_new_x3f_2470_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
lean_dec(v_x_2314_);
v___x_2477_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
lean_ctor_set(v___x_2478_, 1, v___y_2472_);
return v___x_2478_;
}
else
{
lean_object* v_msg_x3f_2479_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
v_msg_x3f_2479_ = l_Lean_Syntax_getArg(v___x_2474_, v___x_2411_);
lean_dec(v___x_2474_);
v___x_2480_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecated___closed__3));
lean_inc(v_msg_x3f_2479_);
v___x_2481_ = l_Lean_Syntax_isOfKind(v_msg_x3f_2479_, v___x_2480_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
lean_dec(v_msg_x3f_2479_);
lean_dec(v_new_x3f_2470_);
lean_dec(v_tk_2412_);
lean_dec(v___x_2322_);
lean_dec(v_x_2314_);
v___x_2482_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2482_);
lean_ctor_set(v___x_2483_, 1, v___y_2472_);
return v___x_2483_;
}
else
{
lean_object* v___x_2484_; 
v___x_2484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2484_, 0, v_msg_x3f_2479_);
v___y_2442_ = v___x_2473_;
v___y_2443_ = v_new_x3f_2470_;
v_msg_x3f_2444_ = v___x_2484_;
v___y_2445_ = v___y_2471_;
v___y_2446_ = v___y_2472_;
goto v___jp_2441_;
}
}
}
else
{
lean_object* v___x_2485_; 
lean_dec(v___x_2474_);
v___x_2485_ = lean_box(0);
v___y_2442_ = v___x_2473_;
v___y_2443_ = v_new_x3f_2470_;
v_msg_x3f_2444_ = v___x_2485_;
v___y_2445_ = v___y_2471_;
v___y_2446_ = v___y_2472_;
goto v___jp_2441_;
}
}
}
v___jp_2325_:
{
lean_object* v___x_2337_; 
v___x_2337_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2332_, v___y_2330_, v___y_2334_, v___y_2336_, v___y_2327_, v___y_2331_, v___y_2326_);
if (lean_ptr_tag(v___x_2337_) == 0)
{
lean_object* v_a_2338_; lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2356_; 
v_a_2338_ = lean_ctor_get(v___x_2337_, 0);
v_a_2339_ = lean_ctor_get(v___x_2337_, 1);
v_isSharedCheck_2356_ = !lean_is_exclusive(v___x_2337_);
if (v_isSharedCheck_2356_ == 0)
{
v___x_2341_ = v___x_2337_;
v_isShared_2342_ = v_isSharedCheck_2356_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_inc(v_a_2338_);
lean_dec(v___x_2337_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2356_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2354_; 
v___x_2343_ = lean_unsigned_to_nat(5u);
v___x_2344_ = lean_mk_empty_array_with_capacity(v___x_2343_);
v___x_2345_ = lean_array_push(v___x_2344_, v___y_2333_);
v___x_2346_ = lean_array_push(v___x_2345_, v___y_2335_);
v___x_2347_ = lean_array_push(v___x_2346_, v___y_2328_);
v___x_2348_ = lean_array_push(v___x_2347_, v___y_2329_);
v___x_2349_ = lean_array_push(v___x_2348_, v_a_2338_);
v___x_2350_ = 0;
v___x_2351_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2351_, 0, v___x_2324_);
lean_ctor_set_uint8(v___x_2351_, 1, v___x_2350_);
lean_ctor_set_uint8(v___x_2351_, 2, v___x_2350_);
lean_ctor_set_uint8(v___x_2351_, 3, v___x_2350_);
v___x_2352_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2349_, v___x_2351_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v___x_2352_);
v___x_2354_ = v___x_2341_;
goto v_reusejp_2353_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v___x_2352_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v_a_2339_);
v___x_2354_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2353_;
}
v_reusejp_2353_:
{
return v___x_2354_;
}
}
}
else
{
lean_dec_ref(v___y_2335_);
lean_dec_ref(v___y_2333_);
lean_dec_ref(v___y_2329_);
lean_dec_ref(v___y_2328_);
return v___x_2337_;
}
}
v___jp_2357_:
{
lean_object* v___x_2369_; 
v___x_2369_ = l_Lean_Fmt_fmt_x3f(v___y_2368_, v___y_2363_, v___y_2366_);
if (lean_ptr_tag(v___x_2369_) == 0)
{
if (!lean_is_scalar(v___y_2360_))
{
lean_object* v_a_2373_; lean_object* v_a_2374_; lean_object* v_val_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2382_; 
v_a_2373_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2373_);
v_a_2374_ = lean_ctor_get(v___x_2369_, 1);
lean_inc(v_a_2374_);
lean_dec_ref_known(v___x_2369_, 2);
v_val_2375_ = lean_ctor_get(v___y_2360_, 0);
v_isSharedCheck_2382_ = !lean_is_exclusive(v___y_2360_);
if (v_isSharedCheck_2382_ == 0)
{
v___x_2377_ = v___y_2360_;
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_val_2375_);
lean_dec(v___y_2360_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2380_; 
if (v_isShared_2378_ == 0)
{
v___x_2380_ = v___x_2377_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_val_2375_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
v___y_2326_ = v_a_2374_;
v___y_2327_ = v___y_2358_;
v___y_2328_ = v___y_2359_;
v___y_2329_ = v_a_2373_;
v___y_2330_ = v___y_2361_;
v___y_2331_ = v___y_2363_;
v___y_2332_ = v___y_2362_;
v___y_2333_ = v___y_2365_;
v___y_2334_ = v___y_2364_;
v___y_2335_ = v___y_2367_;
v___y_2336_ = v___x_2380_;
goto v___jp_2325_;
}
}
}
else
{
lean_object* v_a_2370_; lean_object* v_a_2371_; lean_object* v___x_2372_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2370_);
v_a_2371_ = lean_ctor_get(v___x_2369_, 1);
lean_inc(v_a_2371_);
lean_dec_ref_known(v___x_2369_, 2);
v___x_2372_ = lean_box(0);
v___y_2326_ = v_a_2371_;
v___y_2327_ = v___y_2358_;
v___y_2328_ = v___y_2359_;
v___y_2329_ = v_a_2370_;
v___y_2330_ = v___y_2361_;
v___y_2331_ = v___y_2363_;
v___y_2332_ = v___y_2362_;
v___y_2333_ = v___y_2365_;
v___y_2334_ = v___y_2364_;
v___y_2335_ = v___y_2367_;
v___y_2336_ = v___x_2372_;
goto v___jp_2325_;
}
}
else
{
lean_dec_ref(v___y_2367_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec(v___y_2362_);
lean_dec(v___y_2361_);
lean_dec(v___y_2360_);
lean_dec_ref(v___y_2359_);
lean_dec(v___y_2358_);
return v___x_2369_;
}
}
v___jp_2383_:
{
lean_object* v___x_2395_; 
v___x_2395_ = l_Lean_Fmt_fmt_x3f(v___y_2394_, v___y_2389_, v___y_2385_);
if (lean_ptr_tag(v___x_2395_) == 0)
{
if (!lean_is_scalar(v___y_2390_))
{
lean_object* v_a_2399_; lean_object* v_a_2400_; lean_object* v_val_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2408_; 
v_a_2399_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2399_);
v_a_2400_ = lean_ctor_get(v___x_2395_, 1);
lean_inc(v_a_2400_);
lean_dec_ref_known(v___x_2395_, 2);
v_val_2401_ = lean_ctor_get(v___y_2390_, 0);
v_isSharedCheck_2408_ = !lean_is_exclusive(v___y_2390_);
if (v_isSharedCheck_2408_ == 0)
{
v___x_2403_ = v___y_2390_;
v_isShared_2404_ = v_isSharedCheck_2408_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_val_2401_);
lean_dec(v___y_2390_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2408_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2406_; 
if (v_isShared_2404_ == 0)
{
v___x_2406_ = v___x_2403_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v_val_2401_);
v___x_2406_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
v___y_2358_ = v___y_2384_;
v___y_2359_ = v_a_2399_;
v___y_2360_ = v___y_2386_;
v___y_2361_ = v___y_2387_;
v___y_2362_ = v___y_2388_;
v___y_2363_ = v___y_2389_;
v___y_2364_ = v___y_2392_;
v___y_2365_ = v___y_2391_;
v___y_2366_ = v_a_2400_;
v___y_2367_ = v___y_2393_;
v___y_2368_ = v___x_2406_;
goto v___jp_2357_;
}
}
}
else
{
lean_object* v_a_2396_; lean_object* v_a_2397_; lean_object* v___x_2398_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2396_);
v_a_2397_ = lean_ctor_get(v___x_2395_, 1);
lean_inc(v_a_2397_);
lean_dec_ref_known(v___x_2395_, 2);
v___x_2398_ = lean_box(0);
v___y_2358_ = v___y_2384_;
v___y_2359_ = v_a_2396_;
v___y_2360_ = v___y_2386_;
v___y_2361_ = v___y_2387_;
v___y_2362_ = v___y_2388_;
v___y_2363_ = v___y_2389_;
v___y_2364_ = v___y_2392_;
v___y_2365_ = v___y_2391_;
v___y_2366_ = v_a_2397_;
v___y_2367_ = v___y_2393_;
v___y_2368_ = v___x_2398_;
goto v___jp_2357_;
}
}
else
{
lean_dec_ref(v___y_2393_);
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
lean_dec(v___y_2388_);
lean_dec(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec(v___y_2384_);
return v___x_2395_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeprecatedArg___boxed(lean_object* v_x_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Lean_Fmt_fmtDeprecatedArg(v_x_2497_, v_a_2498_, v_a_2499_);
lean_dec_ref(v_a_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1(){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2507_ = l_Lean_Fmt_fmtAttribute;
v___x_2508_ = ((lean_object*)(l_Lean_Fmt_fmtDeprecatedArg___closed__1));
v___x_2509_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___closed__1));
v___x_2510_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeprecatedArg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2507_, v___x_2508_, v___x_2509_, v___x_2510_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___boxed(lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1();
v_res_2514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2514_, 0, _res.v0);
}
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSuggestFor(lean_object* v_x_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_){
_start:
{
lean_object* v___x_2522_; uint8_t v___x_2523_; 
v___x_2522_ = ((lean_object*)(l_Lean_Fmt_fmtSuggestFor___closed__1));
lean_inc(v_x_2519_);
v___x_2523_ = l_Lean_Syntax_isOfKind(v_x_2519_, v___x_2522_);
if (v___x_2523_ == 0)
{
lean_object* v___x_2524_; lean_object* v___x_2525_; 
lean_dec(v_x_2519_);
v___x_2524_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
lean_ctor_set(v___x_2525_, 1, v_a_2521_);
return v___x_2525_;
}
else
{
lean_object* v___x_2526_; lean_object* v_tk_2527_; lean_object* v___x_2528_; 
v___x_2526_ = lean_unsigned_to_nat(0u);
v_tk_2527_ = l_Lean_Syntax_getArg(v_x_2519_, v___x_2526_);
v___x_2528_ = l_Lean_Fmt_fmt(v_tk_2527_, v_a_2520_, v_a_2521_);
if (lean_ptr_tag(v___x_2528_) == 0)
{
lean_object* v_a_2529_; lean_object* v_a_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v_ids_2533_; lean_object* v___x_2534_; 
v_a_2529_ = lean_ctor_get(v___x_2528_, 0);
lean_inc(v_a_2529_);
v_a_2530_ = lean_ctor_get(v___x_2528_, 1);
lean_inc(v_a_2530_);
lean_dec_ref_known(v___x_2528_, 2);
v___x_2531_ = lean_unsigned_to_nat(1u);
v___x_2532_ = l_Lean_Syntax_getArg(v_x_2519_, v___x_2531_);
lean_dec(v_x_2519_);
v_ids_2533_ = l_Lean_Syntax_getArgs(v___x_2532_);
lean_dec(v___x_2532_);
v___x_2534_ = l_Lean_Fmt_fmtArray___redArg(v_ids_2533_, v_a_2520_, v_a_2530_);
if (lean_ptr_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v_a_2536_; lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2549_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
v_a_2536_ = lean_ctor_get(v___x_2534_, 1);
v_isSharedCheck_2549_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2549_ == 0)
{
v___x_2538_ = v___x_2534_;
v_isShared_2539_ = v_isSharedCheck_2549_;
goto v_resetjp_2537_;
}
else
{
lean_inc(v_a_2536_);
lean_inc(v_a_2535_);
lean_dec(v___x_2534_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2549_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; uint8_t v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2547_; 
v___x_2540_ = lean_mk_empty_array_with_capacity(v___x_2531_);
v___x_2541_ = lean_array_push(v___x_2540_, v_a_2529_);
v___x_2542_ = l_Array_append___redArg(v___x_2541_, v_a_2535_);
lean_dec(v_a_2535_);
v___x_2543_ = 0;
v___x_2544_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2544_, 0, v___x_2523_);
lean_ctor_set_uint8(v___x_2544_, 1, v___x_2543_);
lean_ctor_set_uint8(v___x_2544_, 2, v___x_2543_);
lean_ctor_set_uint8(v___x_2544_, 3, v___x_2543_);
v___x_2545_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2542_, v___x_2544_);
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 0, v___x_2545_);
v___x_2547_ = v___x_2538_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v_a_2536_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
return v___x_2547_;
}
}
}
else
{
lean_object* v_a_2550_; lean_object* v_a_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2558_; 
lean_dec(v_a_2529_);
v_a_2550_ = lean_ctor_get(v___x_2534_, 0);
v_a_2551_ = lean_ctor_get(v___x_2534_, 1);
v_isSharedCheck_2558_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2553_ = v___x_2534_;
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_a_2551_);
lean_inc(v_a_2550_);
lean_dec(v___x_2534_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2556_; 
if (v_isShared_2554_ == 0)
{
v___x_2556_ = v___x_2553_;
goto v_reusejp_2555_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_a_2550_);
lean_ctor_set(v_reuseFailAlloc_2557_, 1, v_a_2551_);
v___x_2556_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2555_;
}
v_reusejp_2555_:
{
return v___x_2556_;
}
}
}
}
else
{
lean_dec(v_x_2519_);
return v___x_2528_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSuggestFor___boxed(lean_object* v_x_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_){
_start:
{
lean_object* v_res_2562_; 
v_res_2562_ = l_Lean_Fmt_fmtSuggestFor(v_x_2559_, v_a_2560_, v_a_2561_);
lean_dec_ref(v_a_2560_);
return v_res_2562_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1(){
_start:
{
lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2569_ = l_Lean_Fmt_fmtAttribute;
v___x_2570_ = ((lean_object*)(l_Lean_Fmt_fmtSuggestFor___closed__1));
v___x_2571_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___closed__1));
v___x_2572_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSuggestFor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2569_, v___x_2570_, v___x_2571_, v___x_2572_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___boxed(lean_object* v_a_2575_){
_start:
{
lean_object* v_res_2576_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1();
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
return v_res_2576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnivOutParams(lean_object* v_x_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v___x_2584_; uint8_t v___x_2585_; 
v___x_2584_ = ((lean_object*)(l_Lean_Fmt_fmtUnivOutParams___closed__1));
lean_inc(v_x_2581_);
v___x_2585_ = l_Lean_Syntax_isOfKind(v_x_2581_, v___x_2584_);
if (v___x_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v___x_2587_; 
lean_dec(v_x_2581_);
v___x_2586_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
lean_ctor_set(v___x_2587_, 1, v_a_2583_);
return v___x_2587_;
}
else
{
lean_object* v___x_2588_; lean_object* v_tk_2589_; lean_object* v___x_2590_; 
v___x_2588_ = lean_unsigned_to_nat(0u);
v_tk_2589_ = l_Lean_Syntax_getArg(v_x_2581_, v___x_2588_);
v___x_2590_ = l_Lean_Fmt_fmt(v_tk_2589_, v_a_2582_, v_a_2583_);
if (lean_ptr_tag(v___x_2590_) == 0)
{
lean_object* v_a_2591_; lean_object* v_a_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v_ids_2595_; lean_object* v___x_2596_; 
v_a_2591_ = lean_ctor_get(v___x_2590_, 0);
lean_inc(v_a_2591_);
v_a_2592_ = lean_ctor_get(v___x_2590_, 1);
lean_inc(v_a_2592_);
lean_dec_ref_known(v___x_2590_, 2);
v___x_2593_ = lean_unsigned_to_nat(1u);
v___x_2594_ = l_Lean_Syntax_getArg(v_x_2581_, v___x_2593_);
lean_dec(v_x_2581_);
v_ids_2595_ = l_Lean_Syntax_getArgs(v___x_2594_);
lean_dec(v___x_2594_);
v___x_2596_ = l_Lean_Fmt_fmtArray___redArg(v_ids_2595_, v_a_2582_, v_a_2592_);
if (lean_ptr_tag(v___x_2596_) == 0)
{
lean_object* v_a_2597_; lean_object* v_a_2598_; lean_object* v___x_2600_; uint8_t v_isShared_2601_; uint8_t v_isSharedCheck_2611_; 
v_a_2597_ = lean_ctor_get(v___x_2596_, 0);
v_a_2598_ = lean_ctor_get(v___x_2596_, 1);
v_isSharedCheck_2611_ = !lean_is_exclusive(v___x_2596_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2600_ = v___x_2596_;
v_isShared_2601_ = v_isSharedCheck_2611_;
goto v_resetjp_2599_;
}
else
{
lean_inc(v_a_2598_);
lean_inc(v_a_2597_);
lean_dec(v___x_2596_);
v___x_2600_ = lean_box(0);
v_isShared_2601_ = v_isSharedCheck_2611_;
goto v_resetjp_2599_;
}
v_resetjp_2599_:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2609_; 
v___x_2602_ = lean_mk_empty_array_with_capacity(v___x_2593_);
v___x_2603_ = lean_array_push(v___x_2602_, v_a_2591_);
v___x_2604_ = l_Array_append___redArg(v___x_2603_, v_a_2597_);
lean_dec(v_a_2597_);
v___x_2605_ = 0;
v___x_2606_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2606_, 0, v___x_2585_);
lean_ctor_set_uint8(v___x_2606_, 1, v___x_2605_);
lean_ctor_set_uint8(v___x_2606_, 2, v___x_2605_);
lean_ctor_set_uint8(v___x_2606_, 3, v___x_2605_);
v___x_2607_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2604_, v___x_2606_);
if (v_isShared_2601_ == 0)
{
lean_ctor_set(v___x_2600_, 0, v___x_2607_);
v___x_2609_ = v___x_2600_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v___x_2607_);
lean_ctor_set(v_reuseFailAlloc_2610_, 1, v_a_2598_);
v___x_2609_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
return v___x_2609_;
}
}
}
else
{
lean_object* v_a_2612_; lean_object* v_a_2613_; lean_object* v___x_2615_; uint8_t v_isShared_2616_; uint8_t v_isSharedCheck_2620_; 
lean_dec(v_a_2591_);
v_a_2612_ = lean_ctor_get(v___x_2596_, 0);
v_a_2613_ = lean_ctor_get(v___x_2596_, 1);
v_isSharedCheck_2620_ = !lean_is_exclusive(v___x_2596_);
if (v_isSharedCheck_2620_ == 0)
{
v___x_2615_ = v___x_2596_;
v_isShared_2616_ = v_isSharedCheck_2620_;
goto v_resetjp_2614_;
}
else
{
lean_inc(v_a_2613_);
lean_inc(v_a_2612_);
lean_dec(v___x_2596_);
v___x_2615_ = lean_box(0);
v_isShared_2616_ = v_isSharedCheck_2620_;
goto v_resetjp_2614_;
}
v_resetjp_2614_:
{
lean_object* v___x_2618_; 
if (v_isShared_2616_ == 0)
{
v___x_2618_ = v___x_2615_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2619_, 0, v_a_2612_);
lean_ctor_set(v_reuseFailAlloc_2619_, 1, v_a_2613_);
v___x_2618_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
return v___x_2618_;
}
}
}
}
else
{
lean_dec(v_x_2581_);
return v___x_2590_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnivOutParams___boxed(lean_object* v_x_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Lean_Fmt_fmtUnivOutParams(v_x_2621_, v_a_2622_, v_a_2623_);
lean_dec_ref(v_a_2622_);
return v_res_2624_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1(){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v___x_2631_ = l_Lean_Fmt_fmtAttribute;
v___x_2632_ = ((lean_object*)(l_Lean_Fmt_fmtUnivOutParams___closed__1));
v___x_2633_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___closed__1));
v___x_2634_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnivOutParams___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2631_, v___x_2632_, v___x_2633_, v___x_2634_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___boxed(lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1();
v_res_2638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2638_, 0, _res.v0);
}
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCommandCodeAction(lean_object* v_x_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v___x_2646_; uint8_t v___x_2647_; 
v___x_2646_ = ((lean_object*)(l_Lean_Fmt_fmtCommandCodeAction___closed__1));
lean_inc(v_x_2643_);
v___x_2647_ = l_Lean_Syntax_isOfKind(v_x_2643_, v___x_2646_);
if (v___x_2647_ == 0)
{
lean_object* v___x_2648_; lean_object* v___x_2649_; 
lean_dec(v_x_2643_);
v___x_2648_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2649_, 0, v___x_2648_);
lean_ctor_set(v___x_2649_, 1, v_a_2645_);
return v___x_2649_;
}
else
{
lean_object* v___x_2650_; lean_object* v_tk_2651_; lean_object* v___x_2652_; 
v___x_2650_ = lean_unsigned_to_nat(0u);
v_tk_2651_ = l_Lean_Syntax_getArg(v_x_2643_, v___x_2650_);
v___x_2652_ = l_Lean_Fmt_fmt(v_tk_2651_, v_a_2644_, v_a_2645_);
if (lean_ptr_tag(v___x_2652_) == 0)
{
lean_object* v_a_2653_; lean_object* v_a_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v_ids_2657_; lean_object* v___x_2658_; 
v_a_2653_ = lean_ctor_get(v___x_2652_, 0);
lean_inc(v_a_2653_);
v_a_2654_ = lean_ctor_get(v___x_2652_, 1);
lean_inc(v_a_2654_);
lean_dec_ref_known(v___x_2652_, 2);
v___x_2655_ = lean_unsigned_to_nat(1u);
v___x_2656_ = l_Lean_Syntax_getArg(v_x_2643_, v___x_2655_);
lean_dec(v_x_2643_);
v_ids_2657_ = l_Lean_Syntax_getArgs(v___x_2656_);
lean_dec(v___x_2656_);
v___x_2658_ = l_Lean_Fmt_fmtArray___redArg(v_ids_2657_, v_a_2644_, v_a_2654_);
if (lean_ptr_tag(v___x_2658_) == 0)
{
lean_object* v_a_2659_; lean_object* v_a_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2673_; 
v_a_2659_ = lean_ctor_get(v___x_2658_, 0);
v_a_2660_ = lean_ctor_get(v___x_2658_, 1);
v_isSharedCheck_2673_ = !lean_is_exclusive(v___x_2658_);
if (v_isSharedCheck_2673_ == 0)
{
v___x_2662_ = v___x_2658_;
v_isShared_2663_ = v_isSharedCheck_2673_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_a_2660_);
lean_inc(v_a_2659_);
lean_dec(v___x_2658_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2673_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2671_; 
v___x_2664_ = lean_mk_empty_array_with_capacity(v___x_2655_);
v___x_2665_ = lean_array_push(v___x_2664_, v_a_2653_);
v___x_2666_ = l_Array_append___redArg(v___x_2665_, v_a_2659_);
lean_dec(v_a_2659_);
v___x_2667_ = 0;
v___x_2668_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2668_, 0, v___x_2647_);
lean_ctor_set_uint8(v___x_2668_, 1, v___x_2667_);
lean_ctor_set_uint8(v___x_2668_, 2, v___x_2667_);
lean_ctor_set_uint8(v___x_2668_, 3, v___x_2667_);
v___x_2669_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2666_, v___x_2668_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 0, v___x_2669_);
v___x_2671_ = v___x_2662_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2669_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_a_2660_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
}
else
{
lean_object* v_a_2674_; lean_object* v_a_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2682_; 
lean_dec(v_a_2653_);
v_a_2674_ = lean_ctor_get(v___x_2658_, 0);
v_a_2675_ = lean_ctor_get(v___x_2658_, 1);
v_isSharedCheck_2682_ = !lean_is_exclusive(v___x_2658_);
if (v_isSharedCheck_2682_ == 0)
{
v___x_2677_ = v___x_2658_;
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_a_2675_);
lean_inc(v_a_2674_);
lean_dec(v___x_2658_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2680_; 
if (v_isShared_2678_ == 0)
{
v___x_2680_ = v___x_2677_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v_a_2674_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v_a_2675_);
v___x_2680_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
return v___x_2680_;
}
}
}
}
else
{
lean_dec(v_x_2643_);
return v___x_2652_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCommandCodeAction___boxed(lean_object* v_x_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l_Lean_Fmt_fmtCommandCodeAction(v_x_2683_, v_a_2684_, v_a_2685_);
lean_dec_ref(v_a_2684_);
return v_res_2686_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1(){
_start:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
v___x_2693_ = l_Lean_Fmt_fmtAttribute;
v___x_2694_ = ((lean_object*)(l_Lean_Fmt_fmtCommandCodeAction___closed__1));
v___x_2695_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___closed__1));
v___x_2696_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCommandCodeAction___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2693_, v___x_2694_, v___x_2695_, v___x_2696_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___boxed(lean_object* v_a_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1();
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction(lean_object* v_x_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_){
_start:
{
lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2708_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1));
lean_inc(v_x_2705_);
v___x_2709_ = l_Lean_Syntax_isOfKind(v_x_2705_, v___x_2708_);
if (v___x_2709_ == 0)
{
lean_object* v___x_2710_; lean_object* v___x_2711_; 
lean_dec(v_x_2705_);
v___x_2710_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2710_);
lean_ctor_set(v___x_2711_, 1, v_a_2707_);
return v___x_2711_;
}
else
{
lean_object* v___x_2712_; lean_object* v_tk_2713_; lean_object* v___x_2714_; 
v___x_2712_ = lean_unsigned_to_nat(0u);
v_tk_2713_ = l_Lean_Syntax_getArg(v_x_2705_, v___x_2712_);
v___x_2714_ = l_Lean_Fmt_fmt(v_tk_2713_, v_a_2706_, v_a_2707_);
if (lean_ptr_tag(v___x_2714_) == 0)
{
lean_object* v_a_2715_; lean_object* v_a_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v_ids_2719_; lean_object* v___x_2720_; 
v_a_2715_ = lean_ctor_get(v___x_2714_, 0);
lean_inc(v_a_2715_);
v_a_2716_ = lean_ctor_get(v___x_2714_, 1);
lean_inc(v_a_2716_);
lean_dec_ref_known(v___x_2714_, 2);
v___x_2717_ = lean_unsigned_to_nat(1u);
v___x_2718_ = l_Lean_Syntax_getArg(v_x_2705_, v___x_2717_);
lean_dec(v_x_2705_);
v_ids_2719_ = l_Lean_Syntax_getArgs(v___x_2718_);
lean_dec(v___x_2718_);
v___x_2720_ = l_Lean_Fmt_fmtArray___redArg(v_ids_2719_, v_a_2706_, v_a_2716_);
if (lean_ptr_tag(v___x_2720_) == 0)
{
lean_object* v_a_2721_; lean_object* v_a_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2735_; 
v_a_2721_ = lean_ctor_get(v___x_2720_, 0);
v_a_2722_ = lean_ctor_get(v___x_2720_, 1);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2724_ = v___x_2720_;
v_isShared_2725_ = v_isSharedCheck_2735_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_a_2722_);
lean_inc(v_a_2721_);
lean_dec(v___x_2720_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2735_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2733_; 
v___x_2726_ = lean_mk_empty_array_with_capacity(v___x_2717_);
v___x_2727_ = lean_array_push(v___x_2726_, v_a_2715_);
v___x_2728_ = l_Array_append___redArg(v___x_2727_, v_a_2721_);
lean_dec(v_a_2721_);
v___x_2729_ = 0;
v___x_2730_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2730_, 0, v___x_2709_);
lean_ctor_set_uint8(v___x_2730_, 1, v___x_2729_);
lean_ctor_set_uint8(v___x_2730_, 2, v___x_2729_);
lean_ctor_set_uint8(v___x_2730_, 3, v___x_2729_);
v___x_2731_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2728_, v___x_2730_);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 0, v___x_2731_);
v___x_2733_ = v___x_2724_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v_a_2722_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
else
{
lean_object* v_a_2736_; lean_object* v_a_2737_; lean_object* v___x_2739_; uint8_t v_isShared_2740_; uint8_t v_isSharedCheck_2744_; 
lean_dec(v_a_2715_);
v_a_2736_ = lean_ctor_get(v___x_2720_, 0);
v_a_2737_ = lean_ctor_get(v___x_2720_, 1);
v_isSharedCheck_2744_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2744_ == 0)
{
v___x_2739_ = v___x_2720_;
v_isShared_2740_ = v_isSharedCheck_2744_;
goto v_resetjp_2738_;
}
else
{
lean_inc(v_a_2737_);
lean_inc(v_a_2736_);
lean_dec(v___x_2720_);
v___x_2739_ = lean_box(0);
v_isShared_2740_ = v_isSharedCheck_2744_;
goto v_resetjp_2738_;
}
v_resetjp_2738_:
{
lean_object* v___x_2742_; 
if (v_isShared_2740_ == 0)
{
v___x_2742_ = v___x_2739_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2743_; 
v_reuseFailAlloc_2743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2743_, 0, v_a_2736_);
lean_ctor_set(v_reuseFailAlloc_2743_, 1, v_a_2737_);
v___x_2742_ = v_reuseFailAlloc_2743_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
return v___x_2742_;
}
}
}
}
else
{
lean_dec(v_x_2705_);
return v___x_2714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCommandCodeAction___boxed(lean_object* v_x_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_){
_start:
{
lean_object* v_res_2748_; 
v_res_2748_ = l_Lean_Fmt_fmtBuiltinCommandCodeAction(v_x_2745_, v_a_2746_, v_a_2747_);
lean_dec_ref(v_a_2746_);
return v_res_2748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1(){
_start:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2755_ = l_Lean_Fmt_fmtAttribute;
v___x_2756_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCommandCodeAction___closed__1));
v___x_2757_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___closed__1));
v___x_2758_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinCommandCodeAction___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2755_, v___x_2756_, v___x_2757_, v___x_2758_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___boxed(lean_object* v_a_2761_){
_start:
{
lean_object* v_res_2762_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1();
v_res_2762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2762_, 0, _res.v0);
}
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunDoSeqCmd(lean_object* v_tk_2763_, lean_object* v_doSeq_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_){
_start:
{
lean_object* v___x_2767_; 
v___x_2767_ = l_Lean_Fmt_fmt(v_tk_2763_, v_a_2765_, v_a_2766_);
if (lean_ptr_tag(v___x_2767_) == 0)
{
lean_object* v_a_2768_; lean_object* v_a_2769_; lean_object* v___x_2770_; 
v_a_2768_ = lean_ctor_get(v___x_2767_, 0);
lean_inc(v_a_2768_);
v_a_2769_ = lean_ctor_get(v___x_2767_, 1);
lean_inc(v_a_2769_);
lean_dec_ref_known(v___x_2767_, 2);
v___x_2770_ = l_Lean_Fmt_fmt(v_doSeq_2764_, v_a_2765_, v_a_2769_);
if (lean_ptr_tag(v___x_2770_) == 0)
{
lean_object* v_a_2771_; lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2781_; 
v_a_2771_ = lean_ctor_get(v___x_2770_, 0);
v_a_2772_ = lean_ctor_get(v___x_2770_, 1);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2770_);
if (v_isSharedCheck_2781_ == 0)
{
v___x_2774_ = v___x_2770_;
v_isShared_2775_ = v_isSharedCheck_2781_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_inc(v_a_2771_);
lean_dec(v___x_2770_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2781_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
uint8_t v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2779_; 
v___x_2776_ = 1;
v___x_2777_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_2768_, v_a_2771_, v___x_2776_);
if (v_isShared_2775_ == 0)
{
lean_ctor_set(v___x_2774_, 0, v___x_2777_);
v___x_2779_ = v___x_2774_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v___x_2777_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v_a_2772_);
v___x_2779_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
return v___x_2779_;
}
}
}
else
{
lean_dec(v_a_2768_);
return v___x_2770_;
}
}
else
{
lean_dec(v_doSeq_2764_);
return v___x_2767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunDoSeqCmd___boxed(lean_object* v_tk_2782_, lean_object* v_doSeq_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_){
_start:
{
lean_object* v_res_2786_; 
v_res_2786_ = l_Lean_Fmt_fmtRunDoSeqCmd(v_tk_2782_, v_doSeq_2783_, v_a_2784_, v_a_2785_);
lean_dec_ref(v_a_2784_);
return v_res_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunCmd(lean_object* v_x_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_){
_start:
{
lean_object* v___x_2794_; uint8_t v___x_2795_; 
v___x_2794_ = ((lean_object*)(l_Lean_Fmt_fmtRunCmd___closed__1));
lean_inc(v_x_2791_);
v___x_2795_ = l_Lean_Syntax_isOfKind(v_x_2791_, v___x_2794_);
if (v___x_2795_ == 0)
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
lean_dec(v_x_2791_);
v___x_2796_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2797_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
lean_ctor_set(v___x_2797_, 1, v_a_2793_);
return v___x_2797_;
}
else
{
lean_object* v___x_2798_; lean_object* v_tk_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
v___x_2798_ = lean_unsigned_to_nat(0u);
v_tk_2799_ = l_Lean_Syntax_getArg(v_x_2791_, v___x_2798_);
v___x_2800_ = lean_unsigned_to_nat(1u);
v___x_2801_ = l_Lean_Syntax_getArg(v_x_2791_, v___x_2800_);
lean_dec(v_x_2791_);
v___x_2802_ = l_Lean_Fmt_fmtRunDoSeqCmd(v_tk_2799_, v___x_2801_, v_a_2792_, v_a_2793_);
return v___x_2802_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunCmd___boxed(lean_object* v_x_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Lean_Fmt_fmtRunCmd(v_x_2803_, v_a_2804_, v_a_2805_);
lean_dec_ref(v_a_2804_);
return v_res_2806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1(){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2813_ = l_Lean_Fmt_fmtAttribute;
v___x_2814_ = ((lean_object*)(l_Lean_Fmt_fmtRunCmd___closed__1));
v___x_2815_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___closed__1));
v___x_2816_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRunCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2813_, v___x_2814_, v___x_2815_, v___x_2816_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___boxed(lean_object* v_a_2819_){
_start:
{
lean_object* v_res_2820_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1();
v_res_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2820_, 0, _res.v0);
}
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunElab(lean_object* v_x_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v___x_2828_; uint8_t v___x_2829_; 
v___x_2828_ = ((lean_object*)(l_Lean_Fmt_fmtRunElab___closed__1));
lean_inc(v_x_2825_);
v___x_2829_ = l_Lean_Syntax_isOfKind(v_x_2825_, v___x_2828_);
if (v___x_2829_ == 0)
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
lean_dec(v_x_2825_);
v___x_2830_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2831_, 0, v___x_2830_);
lean_ctor_set(v___x_2831_, 1, v_a_2827_);
return v___x_2831_;
}
else
{
lean_object* v___x_2832_; lean_object* v_tk_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2832_ = lean_unsigned_to_nat(0u);
v_tk_2833_ = l_Lean_Syntax_getArg(v_x_2825_, v___x_2832_);
v___x_2834_ = lean_unsigned_to_nat(1u);
v___x_2835_ = l_Lean_Syntax_getArg(v_x_2825_, v___x_2834_);
lean_dec(v_x_2825_);
v___x_2836_ = l_Lean_Fmt_fmtRunDoSeqCmd(v_tk_2833_, v___x_2835_, v_a_2826_, v_a_2827_);
return v___x_2836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunElab___boxed(lean_object* v_x_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Lean_Fmt_fmtRunElab(v_x_2837_, v_a_2838_, v_a_2839_);
lean_dec_ref(v_a_2838_);
return v_res_2840_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1(){
_start:
{
lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2847_ = l_Lean_Fmt_fmtAttribute;
v___x_2848_ = ((lean_object*)(l_Lean_Fmt_fmtRunElab___closed__1));
v___x_2849_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___closed__1));
v___x_2850_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRunElab___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2847_, v___x_2848_, v___x_2849_, v___x_2850_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___boxed(lean_object* v_a_2853_){
_start:
{
lean_object* v_res_2854_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1();
v_res_2854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2854_, 0, _res.v0);
}
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunMeta(lean_object* v_x_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_){
_start:
{
lean_object* v___x_2862_; uint8_t v___x_2863_; 
v___x_2862_ = ((lean_object*)(l_Lean_Fmt_fmtRunMeta___closed__1));
lean_inc(v_x_2859_);
v___x_2863_ = l_Lean_Syntax_isOfKind(v_x_2859_, v___x_2862_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; lean_object* v___x_2865_; 
lean_dec(v_x_2859_);
v___x_2864_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2864_);
lean_ctor_set(v___x_2865_, 1, v_a_2861_);
return v___x_2865_;
}
else
{
lean_object* v___x_2866_; lean_object* v_tk_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2866_ = lean_unsigned_to_nat(0u);
v_tk_2867_ = l_Lean_Syntax_getArg(v_x_2859_, v___x_2866_);
v___x_2868_ = lean_unsigned_to_nat(1u);
v___x_2869_ = l_Lean_Syntax_getArg(v_x_2859_, v___x_2868_);
lean_dec(v_x_2859_);
v___x_2870_ = l_Lean_Fmt_fmtRunDoSeqCmd(v_tk_2867_, v___x_2869_, v_a_2860_, v_a_2861_);
return v___x_2870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRunMeta___boxed(lean_object* v_x_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v_res_2874_; 
v_res_2874_ = l_Lean_Fmt_fmtRunMeta(v_x_2871_, v_a_2872_, v_a_2873_);
lean_dec_ref(v_a_2872_);
return v_res_2874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1(){
_start:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
v___x_2881_ = l_Lean_Fmt_fmtAttribute;
v___x_2882_ = ((lean_object*)(l_Lean_Fmt_fmtRunMeta___closed__1));
v___x_2883_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___closed__1));
v___x_2884_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRunMeta___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2881_, v___x_2882_, v___x_2883_, v___x_2884_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___boxed(lean_object* v_a_2887_){
_start:
{
lean_object* v_res_2888_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1();
v_res_2888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2888_, 0, _res.v0);
}
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1(size_t v_sz_2889_, size_t v_i_2890_, lean_object* v_bs_2891_){
_start:
{
uint8_t v___x_2892_; 
v___x_2892_ = lean_usize_dec_lt(v_i_2890_, v_sz_2889_);
if (v___x_2892_ == 0)
{
return v_bs_2891_;
}
else
{
lean_object* v_v_2893_; lean_object* v_snd_2894_; lean_object* v_snd_2895_; lean_object* v_snd_2896_; lean_object* v_snd_2897_; lean_object* v___x_2898_; lean_object* v_bs_x27_2899_; size_t v___x_2900_; size_t v___x_2901_; lean_object* v___x_2902_; 
v_v_2893_ = lean_array_uget_borrowed(v_bs_2891_, v_i_2890_);
v_snd_2894_ = lean_ctor_get(v_v_2893_, 1);
v_snd_2895_ = lean_ctor_get(v_snd_2894_, 1);
v_snd_2896_ = lean_ctor_get(v_snd_2895_, 1);
v_snd_2897_ = lean_ctor_get(v_snd_2896_, 1);
lean_inc(v_snd_2897_);
v___x_2898_ = lean_unsigned_to_nat(0u);
v_bs_x27_2899_ = lean_array_uset(v_bs_2891_, v_i_2890_, v___x_2898_);
v___x_2900_ = ((size_t)1ULL);
v___x_2901_ = lean_usize_add(v_i_2890_, v___x_2900_);
v___x_2902_ = lean_array_uset(v_bs_x27_2899_, v_i_2890_, v_snd_2897_);
v_i_2890_ = v___x_2901_;
v_bs_2891_ = v___x_2902_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1___boxed(lean_object* v_sz_2904_, lean_object* v_i_2905_, lean_object* v_bs_2906_){
_start:
{
size_t v_sz_boxed_2907_; size_t v_i_boxed_2908_; lean_object* v_res_2909_; 
v_sz_boxed_2907_ = lean_unbox_usize(v_sz_2904_);
lean_dec(v_sz_2904_);
v_i_boxed_2908_ = lean_unbox_usize(v_i_2905_);
lean_dec(v_i_2905_);
v_res_2909_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1(v_sz_boxed_2907_, v_i_boxed_2908_, v_bs_2906_);
return v_res_2909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5(size_t v_sz_2910_, size_t v_i_2911_, lean_object* v_bs_2912_){
_start:
{
uint8_t v___x_2913_; 
v___x_2913_ = lean_usize_dec_lt(v_i_2911_, v_sz_2910_);
if (v___x_2913_ == 0)
{
return v_bs_2912_;
}
else
{
lean_object* v_v_2914_; lean_object* v_fst_2915_; lean_object* v___x_2916_; lean_object* v_bs_x27_2917_; size_t v___x_2918_; size_t v___x_2919_; lean_object* v___x_2920_; 
v_v_2914_ = lean_array_uget_borrowed(v_bs_2912_, v_i_2911_);
v_fst_2915_ = lean_ctor_get(v_v_2914_, 0);
lean_inc(v_fst_2915_);
v___x_2916_ = lean_unsigned_to_nat(0u);
v_bs_x27_2917_ = lean_array_uset(v_bs_2912_, v_i_2911_, v___x_2916_);
v___x_2918_ = ((size_t)1ULL);
v___x_2919_ = lean_usize_add(v_i_2911_, v___x_2918_);
v___x_2920_ = lean_array_uset(v_bs_x27_2917_, v_i_2911_, v_fst_2915_);
v_i_2911_ = v___x_2919_;
v_bs_2912_ = v___x_2920_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5___boxed(lean_object* v_sz_2922_, lean_object* v_i_2923_, lean_object* v_bs_2924_){
_start:
{
size_t v_sz_boxed_2925_; size_t v_i_boxed_2926_; lean_object* v_res_2927_; 
v_sz_boxed_2925_ = lean_unbox_usize(v_sz_2922_);
lean_dec(v_sz_2922_);
v_i_boxed_2926_ = lean_unbox_usize(v_i_2923_);
lean_dec(v_i_2923_);
v_res_2927_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5(v_sz_boxed_2925_, v_i_boxed_2926_, v_bs_2924_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2(size_t v_sz_2928_, size_t v_i_2929_, lean_object* v_bs_2930_){
_start:
{
uint8_t v___x_2931_; 
v___x_2931_ = lean_usize_dec_lt(v_i_2929_, v_sz_2928_);
if (v___x_2931_ == 0)
{
return v_bs_2930_;
}
else
{
lean_object* v_v_2932_; lean_object* v_snd_2933_; lean_object* v_snd_2934_; lean_object* v_snd_2935_; lean_object* v_fst_2936_; lean_object* v___x_2937_; lean_object* v_bs_x27_2938_; size_t v___x_2939_; size_t v___x_2940_; lean_object* v___x_2941_; 
v_v_2932_ = lean_array_uget_borrowed(v_bs_2930_, v_i_2929_);
v_snd_2933_ = lean_ctor_get(v_v_2932_, 1);
v_snd_2934_ = lean_ctor_get(v_snd_2933_, 1);
v_snd_2935_ = lean_ctor_get(v_snd_2934_, 1);
v_fst_2936_ = lean_ctor_get(v_snd_2935_, 0);
lean_inc(v_fst_2936_);
v___x_2937_ = lean_unsigned_to_nat(0u);
v_bs_x27_2938_ = lean_array_uset(v_bs_2930_, v_i_2929_, v___x_2937_);
v___x_2939_ = ((size_t)1ULL);
v___x_2940_ = lean_usize_add(v_i_2929_, v___x_2939_);
v___x_2941_ = lean_array_uset(v_bs_x27_2938_, v_i_2929_, v_fst_2936_);
v_i_2929_ = v___x_2940_;
v_bs_2930_ = v___x_2941_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2___boxed(lean_object* v_sz_2943_, lean_object* v_i_2944_, lean_object* v_bs_2945_){
_start:
{
size_t v_sz_boxed_2946_; size_t v_i_boxed_2947_; lean_object* v_res_2948_; 
v_sz_boxed_2946_ = lean_unbox_usize(v_sz_2943_);
lean_dec(v_sz_2943_);
v_i_boxed_2947_ = lean_unbox_usize(v_i_2944_);
lean_dec(v_i_2944_);
v_res_2948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2(v_sz_boxed_2946_, v_i_boxed_2947_, v_bs_2945_);
return v_res_2948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4(size_t v_sz_2949_, size_t v_i_2950_, lean_object* v_bs_2951_){
_start:
{
uint8_t v___x_2952_; 
v___x_2952_ = lean_usize_dec_lt(v_i_2950_, v_sz_2949_);
if (v___x_2952_ == 0)
{
return v_bs_2951_;
}
else
{
lean_object* v_v_2953_; lean_object* v_snd_2954_; lean_object* v_fst_2955_; lean_object* v___x_2956_; lean_object* v_bs_x27_2957_; size_t v___x_2958_; size_t v___x_2959_; lean_object* v___x_2960_; 
v_v_2953_ = lean_array_uget_borrowed(v_bs_2951_, v_i_2950_);
v_snd_2954_ = lean_ctor_get(v_v_2953_, 1);
v_fst_2955_ = lean_ctor_get(v_snd_2954_, 0);
lean_inc(v_fst_2955_);
v___x_2956_ = lean_unsigned_to_nat(0u);
v_bs_x27_2957_ = lean_array_uset(v_bs_2951_, v_i_2950_, v___x_2956_);
v___x_2958_ = ((size_t)1ULL);
v___x_2959_ = lean_usize_add(v_i_2950_, v___x_2958_);
v___x_2960_ = lean_array_uset(v_bs_x27_2957_, v_i_2950_, v_fst_2955_);
v_i_2950_ = v___x_2959_;
v_bs_2951_ = v___x_2960_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4___boxed(lean_object* v_sz_2962_, lean_object* v_i_2963_, lean_object* v_bs_2964_){
_start:
{
size_t v_sz_boxed_2965_; size_t v_i_boxed_2966_; lean_object* v_res_2967_; 
v_sz_boxed_2965_ = lean_unbox_usize(v_sz_2962_);
lean_dec(v_sz_2962_);
v_i_boxed_2966_ = lean_unbox_usize(v_i_2963_);
lean_dec(v_i_2963_);
v_res_2967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4(v_sz_boxed_2965_, v_i_boxed_2966_, v_bs_2964_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3(size_t v_sz_2968_, size_t v_i_2969_, lean_object* v_bs_2970_){
_start:
{
uint8_t v___x_2971_; 
v___x_2971_ = lean_usize_dec_lt(v_i_2969_, v_sz_2968_);
if (v___x_2971_ == 0)
{
return v_bs_2970_;
}
else
{
lean_object* v_v_2972_; lean_object* v_snd_2973_; lean_object* v_snd_2974_; lean_object* v_fst_2975_; lean_object* v___x_2976_; lean_object* v_bs_x27_2977_; size_t v___x_2978_; size_t v___x_2979_; lean_object* v___x_2980_; 
v_v_2972_ = lean_array_uget_borrowed(v_bs_2970_, v_i_2969_);
v_snd_2973_ = lean_ctor_get(v_v_2972_, 1);
v_snd_2974_ = lean_ctor_get(v_snd_2973_, 1);
v_fst_2975_ = lean_ctor_get(v_snd_2974_, 0);
lean_inc(v_fst_2975_);
v___x_2976_ = lean_unsigned_to_nat(0u);
v_bs_x27_2977_ = lean_array_uset(v_bs_2970_, v_i_2969_, v___x_2976_);
v___x_2978_ = ((size_t)1ULL);
v___x_2979_ = lean_usize_add(v_i_2969_, v___x_2978_);
v___x_2980_ = lean_array_uset(v_bs_x27_2977_, v_i_2969_, v_fst_2975_);
v_i_2969_ = v___x_2979_;
v_bs_2970_ = v___x_2980_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3___boxed(lean_object* v_sz_2982_, lean_object* v_i_2983_, lean_object* v_bs_2984_){
_start:
{
size_t v_sz_boxed_2985_; size_t v_i_boxed_2986_; lean_object* v_res_2987_; 
v_sz_boxed_2985_ = lean_unbox_usize(v_sz_2982_);
lean_dec(v_sz_2982_);
v_i_boxed_2986_ = lean_unbox_usize(v_i_2983_);
lean_dec(v_i_2983_);
v_res_2987_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3(v_sz_boxed_2985_, v_i_boxed_2986_, v_bs_2984_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0(size_t v_sz_2991_, size_t v_i_2992_, lean_object* v_bs_2993_){
_start:
{
uint8_t v___x_2994_; 
v___x_2994_ = lean_usize_dec_lt(v_i_2992_, v_sz_2991_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2995_, 0, v_bs_2993_);
return v___x_2995_;
}
else
{
lean_object* v_v_2996_; lean_object* v___x_2997_; uint8_t v___x_2998_; 
v_v_2996_ = lean_array_uget(v_bs_2993_, v_i_2992_);
v___x_2997_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___closed__1));
lean_inc(v_v_2996_);
v___x_2998_ = l_Lean_Syntax_isOfKind(v_v_2996_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_object* v___x_2999_; 
lean_dec(v_v_2996_);
lean_dec_ref(v_bs_2993_);
v___x_2999_ = lean_box(0);
return v___x_2999_;
}
else
{
lean_object* v___x_3000_; lean_object* v_ids_3001_; lean_object* v___x_3002_; uint8_t v___x_3003_; 
v___x_3000_ = lean_unsigned_to_nat(1u);
v_ids_3001_ = l_Lean_Syntax_getArg(v_v_2996_, v___x_3000_);
v___x_3002_ = ((lean_object*)(l_Lean_Fmt_fmtBinderIdent___closed__6));
lean_inc(v_ids_3001_);
v___x_3003_ = l_Lean_Syntax_isOfKind(v_ids_3001_, v___x_3002_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; 
lean_dec(v_ids_3001_);
lean_dec(v_v_2996_);
lean_dec_ref(v_bs_2993_);
v___x_3004_ = lean_box(0);
return v___x_3004_;
}
else
{
lean_object* v___x_3005_; lean_object* v_bs_x27_3006_; lean_object* v_lbTks_3007_; lean_object* v___x_3008_; lean_object* v_colonEqTks_3009_; lean_object* v___x_3010_; lean_object* v_ts_3011_; lean_object* v___x_3012_; lean_object* v_rbTks_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; size_t v___x_3018_; size_t v___x_3019_; lean_object* v___x_3020_; 
v___x_3005_ = lean_unsigned_to_nat(0u);
v_bs_x27_3006_ = lean_array_uset(v_bs_2993_, v_i_2992_, v___x_3005_);
v_lbTks_3007_ = l_Lean_Syntax_getArg(v_v_2996_, v___x_3005_);
v___x_3008_ = lean_unsigned_to_nat(2u);
v_colonEqTks_3009_ = l_Lean_Syntax_getArg(v_v_2996_, v___x_3008_);
v___x_3010_ = lean_unsigned_to_nat(3u);
v_ts_3011_ = l_Lean_Syntax_getArg(v_v_2996_, v___x_3010_);
v___x_3012_ = lean_unsigned_to_nat(4u);
v_rbTks_3013_ = l_Lean_Syntax_getArg(v_v_2996_, v___x_3012_);
lean_dec(v_v_2996_);
v___x_3014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3014_, 0, v_ts_3011_);
lean_ctor_set(v___x_3014_, 1, v_rbTks_3013_);
v___x_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3015_, 0, v_colonEqTks_3009_);
lean_ctor_set(v___x_3015_, 1, v___x_3014_);
v___x_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3016_, 0, v_ids_3001_);
lean_ctor_set(v___x_3016_, 1, v___x_3015_);
v___x_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3017_, 0, v_lbTks_3007_);
lean_ctor_set(v___x_3017_, 1, v___x_3016_);
v___x_3018_ = ((size_t)1ULL);
v___x_3019_ = lean_usize_add(v_i_2992_, v___x_3018_);
v___x_3020_ = lean_array_uset(v_bs_x27_3006_, v_i_2992_, v___x_3017_);
v_i_2992_ = v___x_3019_;
v_bs_2993_ = v___x_3020_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0___boxed(lean_object* v_sz_3022_, lean_object* v_i_3023_, lean_object* v_bs_3024_){
_start:
{
size_t v_sz_boxed_3025_; size_t v_i_boxed_3026_; lean_object* v_res_3027_; 
v_sz_boxed_3025_ = lean_unbox_usize(v_sz_3022_);
lean_dec(v_sz_3022_);
v_i_boxed_3026_ = lean_unbox_usize(v_i_3023_);
lean_dec(v_i_3023_);
v_res_3027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0(v_sz_boxed_3025_, v_i_boxed_3026_, v_bs_3024_);
return v_res_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6(lean_object* v_as_3028_, size_t v_sz_3029_, size_t v_i_3030_, lean_object* v_b_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
uint8_t v___x_3034_; 
v___x_3034_ = lean_usize_dec_lt(v_i_3030_, v_sz_3029_);
if (v___x_3034_ == 0)
{
lean_object* v___x_3035_; 
v___x_3035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3035_, 0, v_b_3031_);
lean_ctor_set(v___x_3035_, 1, v___y_3033_);
return v___x_3035_;
}
else
{
lean_object* v_snd_3036_; lean_object* v_snd_3037_; lean_object* v_snd_3038_; lean_object* v_snd_3039_; lean_object* v_fst_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3208_; 
v_snd_3036_ = lean_ctor_get(v_b_3031_, 1);
lean_inc(v_snd_3036_);
v_snd_3037_ = lean_ctor_get(v_snd_3036_, 1);
lean_inc(v_snd_3037_);
v_snd_3038_ = lean_ctor_get(v_snd_3037_, 1);
lean_inc(v_snd_3038_);
v_snd_3039_ = lean_ctor_get(v_snd_3038_, 1);
lean_inc(v_snd_3039_);
v_fst_3040_ = lean_ctor_get(v_b_3031_, 0);
v_isSharedCheck_3208_ = !lean_is_exclusive(v_b_3031_);
if (v_isSharedCheck_3208_ == 0)
{
lean_object* v_unused_3209_; 
v_unused_3209_ = lean_ctor_get(v_b_3031_, 1);
lean_dec(v_unused_3209_);
v___x_3042_ = v_b_3031_;
v_isShared_3043_ = v_isSharedCheck_3208_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_fst_3040_);
lean_dec(v_b_3031_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3208_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v_fst_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3206_; 
v_fst_3044_ = lean_ctor_get(v_snd_3036_, 0);
v_isSharedCheck_3206_ = !lean_is_exclusive(v_snd_3036_);
if (v_isSharedCheck_3206_ == 0)
{
lean_object* v_unused_3207_; 
v_unused_3207_ = lean_ctor_get(v_snd_3036_, 1);
lean_dec(v_unused_3207_);
v___x_3046_ = v_snd_3036_;
v_isShared_3047_ = v_isSharedCheck_3206_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_fst_3044_);
lean_dec(v_snd_3036_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3206_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
lean_object* v_fst_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3204_; 
v_fst_3048_ = lean_ctor_get(v_snd_3037_, 0);
v_isSharedCheck_3204_ = !lean_is_exclusive(v_snd_3037_);
if (v_isSharedCheck_3204_ == 0)
{
lean_object* v_unused_3205_; 
v_unused_3205_ = lean_ctor_get(v_snd_3037_, 1);
lean_dec(v_unused_3205_);
v___x_3050_ = v_snd_3037_;
v_isShared_3051_ = v_isSharedCheck_3204_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_fst_3048_);
lean_dec(v_snd_3037_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3204_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v_fst_3052_; lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3202_; 
v_fst_3052_ = lean_ctor_get(v_snd_3038_, 0);
v_isSharedCheck_3202_ = !lean_is_exclusive(v_snd_3038_);
if (v_isSharedCheck_3202_ == 0)
{
lean_object* v_unused_3203_; 
v_unused_3203_ = lean_ctor_get(v_snd_3038_, 1);
lean_dec(v_unused_3203_);
v___x_3054_ = v_snd_3038_;
v_isShared_3055_ = v_isSharedCheck_3202_;
goto v_resetjp_3053_;
}
else
{
lean_inc(v_fst_3052_);
lean_dec(v_snd_3038_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3202_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v_array_3056_; lean_object* v_start_3057_; lean_object* v_stop_3058_; uint8_t v___x_3059_; 
v_array_3056_ = lean_ctor_get(v_snd_3039_, 0);
v_start_3057_ = lean_ctor_get(v_snd_3039_, 1);
v_stop_3058_ = lean_ctor_get(v_snd_3039_, 2);
v___x_3059_ = lean_nat_dec_lt(v_start_3057_, v_stop_3058_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3061_; 
if (v_isShared_3055_ == 0)
{
v___x_3061_ = v___x_3054_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_fst_3052_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_snd_3039_);
v___x_3061_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
lean_object* v___x_3063_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3061_);
v___x_3063_ = v___x_3050_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_fst_3048_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v___x_3061_);
v___x_3063_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
lean_object* v___x_3065_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3063_);
v___x_3065_ = v___x_3046_;
goto v_reusejp_3064_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_fst_3044_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v___x_3063_);
v___x_3065_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3064_;
}
v_reusejp_3064_:
{
lean_object* v___x_3067_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3065_);
v___x_3067_ = v___x_3042_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_fst_3040_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v___x_3065_);
v___x_3067_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3067_);
lean_ctor_set(v___x_3068_, 1, v___y_3033_);
return v___x_3068_;
}
}
}
}
}
else
{
lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3198_; 
lean_inc(v_stop_3058_);
lean_inc(v_start_3057_);
lean_inc_ref(v_array_3056_);
v_isSharedCheck_3198_ = !lean_is_exclusive(v_snd_3039_);
if (v_isSharedCheck_3198_ == 0)
{
lean_object* v_unused_3199_; lean_object* v_unused_3200_; lean_object* v_unused_3201_; 
v_unused_3199_ = lean_ctor_get(v_snd_3039_, 2);
lean_dec(v_unused_3199_);
v_unused_3200_ = lean_ctor_get(v_snd_3039_, 1);
lean_dec(v_unused_3200_);
v_unused_3201_ = lean_ctor_get(v_snd_3039_, 0);
lean_dec(v_unused_3201_);
v___x_3074_ = v_snd_3039_;
v_isShared_3075_ = v_isSharedCheck_3198_;
goto v_resetjp_3073_;
}
else
{
lean_dec(v_snd_3039_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3198_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v_array_3076_; lean_object* v_start_3077_; lean_object* v_stop_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3083_; 
v_array_3076_ = lean_ctor_get(v_fst_3052_, 0);
v_start_3077_ = lean_ctor_get(v_fst_3052_, 1);
v_stop_3078_ = lean_ctor_get(v_fst_3052_, 2);
v___x_3079_ = lean_array_fget(v_array_3056_, v_start_3057_);
v___x_3080_ = lean_unsigned_to_nat(1u);
v___x_3081_ = lean_nat_add(v_start_3057_, v___x_3080_);
lean_dec(v_start_3057_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 1, v___x_3081_);
v___x_3083_ = v___x_3074_;
goto v_reusejp_3082_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v_array_3056_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v___x_3081_);
lean_ctor_set(v_reuseFailAlloc_3197_, 2, v_stop_3058_);
v___x_3083_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3082_;
}
v_reusejp_3082_:
{
uint8_t v___x_3084_; 
v___x_3084_ = lean_nat_dec_lt(v_start_3077_, v_stop_3078_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3086_; 
lean_dec(v___x_3079_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 1, v___x_3083_);
v___x_3086_ = v___x_3054_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3097_; 
v_reuseFailAlloc_3097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3097_, 0, v_fst_3052_);
lean_ctor_set(v_reuseFailAlloc_3097_, 1, v___x_3083_);
v___x_3086_ = v_reuseFailAlloc_3097_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3088_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3086_);
v___x_3088_ = v___x_3050_;
goto v_reusejp_3087_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v_fst_3048_);
lean_ctor_set(v_reuseFailAlloc_3096_, 1, v___x_3086_);
v___x_3088_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3087_;
}
v_reusejp_3087_:
{
lean_object* v___x_3090_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3088_);
v___x_3090_ = v___x_3046_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_fst_3044_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v___x_3088_);
v___x_3090_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
lean_object* v___x_3092_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3090_);
v___x_3092_ = v___x_3042_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_fst_3040_);
lean_ctor_set(v_reuseFailAlloc_3094_, 1, v___x_3090_);
v___x_3092_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
lean_object* v___x_3093_; 
v___x_3093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3093_, 0, v___x_3092_);
lean_ctor_set(v___x_3093_, 1, v___y_3033_);
return v___x_3093_;
}
}
}
}
}
else
{
lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3193_; 
lean_inc(v_stop_3078_);
lean_inc(v_start_3077_);
lean_inc_ref(v_array_3076_);
v_isSharedCheck_3193_ = !lean_is_exclusive(v_fst_3052_);
if (v_isSharedCheck_3193_ == 0)
{
lean_object* v_unused_3194_; lean_object* v_unused_3195_; lean_object* v_unused_3196_; 
v_unused_3194_ = lean_ctor_get(v_fst_3052_, 2);
lean_dec(v_unused_3194_);
v_unused_3195_ = lean_ctor_get(v_fst_3052_, 1);
lean_dec(v_unused_3195_);
v_unused_3196_ = lean_ctor_get(v_fst_3052_, 0);
lean_dec(v_unused_3196_);
v___x_3099_ = v_fst_3052_;
v_isShared_3100_ = v_isSharedCheck_3193_;
goto v_resetjp_3098_;
}
else
{
lean_dec(v_fst_3052_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3193_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v_array_3101_; lean_object* v_start_3102_; lean_object* v_stop_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3107_; 
v_array_3101_ = lean_ctor_get(v_fst_3048_, 0);
v_start_3102_ = lean_ctor_get(v_fst_3048_, 1);
v_stop_3103_ = lean_ctor_get(v_fst_3048_, 2);
v___x_3104_ = lean_array_fget(v_array_3076_, v_start_3077_);
v___x_3105_ = lean_nat_add(v_start_3077_, v___x_3080_);
lean_dec(v_start_3077_);
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 1, v___x_3105_);
v___x_3107_ = v___x_3099_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_array_3076_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v___x_3105_);
lean_ctor_set(v_reuseFailAlloc_3192_, 2, v_stop_3078_);
v___x_3107_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
uint8_t v___x_3108_; 
v___x_3108_ = lean_nat_dec_lt(v_start_3102_, v_stop_3103_);
if (v___x_3108_ == 0)
{
lean_object* v___x_3110_; 
lean_dec(v___x_3104_);
lean_dec(v___x_3079_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 1, v___x_3083_);
lean_ctor_set(v___x_3054_, 0, v___x_3107_);
v___x_3110_ = v___x_3054_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3107_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v___x_3083_);
v___x_3110_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
lean_object* v___x_3112_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3110_);
v___x_3112_ = v___x_3050_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v_fst_3048_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v___x_3110_);
v___x_3112_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
lean_object* v___x_3114_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3112_);
v___x_3114_ = v___x_3046_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v_fst_3044_);
lean_ctor_set(v_reuseFailAlloc_3119_, 1, v___x_3112_);
v___x_3114_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
lean_object* v___x_3116_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3114_);
v___x_3116_ = v___x_3042_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v_fst_3040_);
lean_ctor_set(v_reuseFailAlloc_3118_, 1, v___x_3114_);
v___x_3116_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
lean_object* v___x_3117_; 
v___x_3117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3117_, 0, v___x_3116_);
lean_ctor_set(v___x_3117_, 1, v___y_3033_);
return v___x_3117_;
}
}
}
}
}
else
{
lean_object* v___x_3123_; uint8_t v_isShared_3124_; uint8_t v_isSharedCheck_3188_; 
lean_inc(v_stop_3103_);
lean_inc(v_start_3102_);
lean_inc_ref(v_array_3101_);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_fst_3048_);
if (v_isSharedCheck_3188_ == 0)
{
lean_object* v_unused_3189_; lean_object* v_unused_3190_; lean_object* v_unused_3191_; 
v_unused_3189_ = lean_ctor_get(v_fst_3048_, 2);
lean_dec(v_unused_3189_);
v_unused_3190_ = lean_ctor_get(v_fst_3048_, 1);
lean_dec(v_unused_3190_);
v_unused_3191_ = lean_ctor_get(v_fst_3048_, 0);
lean_dec(v_unused_3191_);
v___x_3123_ = v_fst_3048_;
v_isShared_3124_ = v_isSharedCheck_3188_;
goto v_resetjp_3122_;
}
else
{
lean_dec(v_fst_3048_);
v___x_3123_ = lean_box(0);
v_isShared_3124_ = v_isSharedCheck_3188_;
goto v_resetjp_3122_;
}
v_resetjp_3122_:
{
lean_object* v_array_3125_; lean_object* v_start_3126_; lean_object* v_stop_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3131_; 
v_array_3125_ = lean_ctor_get(v_fst_3044_, 0);
v_start_3126_ = lean_ctor_get(v_fst_3044_, 1);
v_stop_3127_ = lean_ctor_get(v_fst_3044_, 2);
v___x_3128_ = lean_array_fget(v_array_3101_, v_start_3102_);
v___x_3129_ = lean_nat_add(v_start_3102_, v___x_3080_);
lean_dec(v_start_3102_);
if (v_isShared_3124_ == 0)
{
lean_ctor_set(v___x_3123_, 1, v___x_3129_);
v___x_3131_ = v___x_3123_;
goto v_reusejp_3130_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v_array_3101_);
lean_ctor_set(v_reuseFailAlloc_3187_, 1, v___x_3129_);
lean_ctor_set(v_reuseFailAlloc_3187_, 2, v_stop_3103_);
v___x_3131_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3130_;
}
v_reusejp_3130_:
{
uint8_t v___x_3132_; 
v___x_3132_ = lean_nat_dec_lt(v_start_3126_, v_stop_3127_);
if (v___x_3132_ == 0)
{
lean_object* v___x_3134_; 
lean_dec(v___x_3128_);
lean_dec(v___x_3104_);
lean_dec(v___x_3079_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 1, v___x_3083_);
lean_ctor_set(v___x_3054_, 0, v___x_3107_);
v___x_3134_ = v___x_3054_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3107_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v___x_3083_);
v___x_3134_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
lean_object* v___x_3136_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3134_);
lean_ctor_set(v___x_3050_, 0, v___x_3131_);
v___x_3136_ = v___x_3050_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v___x_3131_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v___x_3134_);
v___x_3136_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3138_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3136_);
v___x_3138_ = v___x_3046_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_fst_3044_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v___x_3136_);
v___x_3138_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3140_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3138_);
v___x_3140_ = v___x_3042_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v_fst_3040_);
lean_ctor_set(v_reuseFailAlloc_3142_, 1, v___x_3138_);
v___x_3140_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
lean_object* v___x_3141_; 
v___x_3141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
lean_ctor_set(v___x_3141_, 1, v___y_3033_);
return v___x_3141_;
}
}
}
}
}
else
{
lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3183_; 
lean_inc(v_stop_3127_);
lean_inc(v_start_3126_);
lean_inc_ref(v_array_3125_);
v_isSharedCheck_3183_ = !lean_is_exclusive(v_fst_3044_);
if (v_isSharedCheck_3183_ == 0)
{
lean_object* v_unused_3184_; lean_object* v_unused_3185_; lean_object* v_unused_3186_; 
v_unused_3184_ = lean_ctor_get(v_fst_3044_, 2);
lean_dec(v_unused_3184_);
v_unused_3185_ = lean_ctor_get(v_fst_3044_, 1);
lean_dec(v_unused_3185_);
v_unused_3186_ = lean_ctor_get(v_fst_3044_, 0);
lean_dec(v_unused_3186_);
v___x_3147_ = v_fst_3044_;
v_isShared_3148_ = v_isSharedCheck_3183_;
goto v_resetjp_3146_;
}
else
{
lean_dec(v_fst_3044_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3183_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v_a_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; 
v_a_3149_ = lean_array_uget_borrowed(v_as_3028_, v_i_3030_);
v___x_3150_ = lean_array_fget_borrowed(v_array_3125_, v_start_3126_);
lean_inc(v___x_3150_);
lean_inc(v_a_3149_);
v___x_3151_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_a_3149_, v___x_3150_, v___x_3128_, v___x_3104_, v___x_3079_, v___y_3032_, v___y_3033_);
if (lean_ptr_tag(v___x_3151_) == 0)
{
lean_object* v_a_3152_; lean_object* v_a_3153_; lean_object* v___x_3154_; lean_object* v___x_3156_; 
v_a_3152_ = lean_ctor_get(v___x_3151_, 0);
lean_inc(v_a_3152_);
v_a_3153_ = lean_ctor_get(v___x_3151_, 1);
lean_inc(v_a_3153_);
lean_dec_ref_known(v___x_3151_, 2);
v___x_3154_ = lean_nat_add(v_start_3126_, v___x_3080_);
lean_dec(v_start_3126_);
if (v_isShared_3148_ == 0)
{
lean_ctor_set(v___x_3147_, 1, v___x_3154_);
v___x_3156_ = v___x_3147_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v_array_3125_);
lean_ctor_set(v_reuseFailAlloc_3173_, 1, v___x_3154_);
lean_ctor_set(v_reuseFailAlloc_3173_, 2, v_stop_3127_);
v___x_3156_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
lean_object* v___x_3157_; lean_object* v___x_3159_; 
v___x_3157_ = lean_array_push(v_fst_3040_, v_a_3152_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 1, v___x_3083_);
lean_ctor_set(v___x_3054_, 0, v___x_3107_);
v___x_3159_ = v___x_3054_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3107_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v___x_3083_);
v___x_3159_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
lean_object* v___x_3161_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3159_);
lean_ctor_set(v___x_3050_, 0, v___x_3131_);
v___x_3161_ = v___x_3050_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3131_);
lean_ctor_set(v_reuseFailAlloc_3171_, 1, v___x_3159_);
v___x_3161_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
lean_object* v___x_3163_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v___x_3161_);
lean_ctor_set(v___x_3046_, 0, v___x_3156_);
v___x_3163_ = v___x_3046_;
goto v_reusejp_3162_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v___x_3156_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v___x_3161_);
v___x_3163_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3162_;
}
v_reusejp_3162_:
{
lean_object* v___x_3165_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3163_);
lean_ctor_set(v___x_3042_, 0, v___x_3157_);
v___x_3165_ = v___x_3042_;
goto v_reusejp_3164_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___x_3157_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v___x_3163_);
v___x_3165_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3164_;
}
v_reusejp_3164_:
{
size_t v___x_3166_; size_t v___x_3167_; 
v___x_3166_ = ((size_t)1ULL);
v___x_3167_ = lean_usize_add(v_i_3030_, v___x_3166_);
v_i_3030_ = v___x_3167_;
v_b_3031_ = v___x_3165_;
v___y_3033_ = v_a_3153_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_3174_; lean_object* v_a_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3182_; 
lean_del_object(v___x_3147_);
lean_dec_ref(v___x_3131_);
lean_dec(v_stop_3127_);
lean_dec(v_start_3126_);
lean_dec_ref(v_array_3125_);
lean_dec_ref(v___x_3107_);
lean_dec_ref(v___x_3083_);
lean_del_object(v___x_3054_);
lean_del_object(v___x_3050_);
lean_del_object(v___x_3046_);
lean_del_object(v___x_3042_);
lean_dec(v_fst_3040_);
v_a_3174_ = lean_ctor_get(v___x_3151_, 0);
v_a_3175_ = lean_ctor_get(v___x_3151_, 1);
v_isSharedCheck_3182_ = !lean_is_exclusive(v___x_3151_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3177_ = v___x_3151_;
v_isShared_3178_ = v_isSharedCheck_3182_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_a_3175_);
lean_inc(v_a_3174_);
lean_dec(v___x_3151_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3182_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
lean_object* v___x_3180_; 
if (v_isShared_3178_ == 0)
{
v___x_3180_ = v___x_3177_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v_a_3174_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_a_3175_);
v___x_3180_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
return v___x_3180_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6___boxed(lean_object* v_as_3210_, lean_object* v_sz_3211_, lean_object* v_i_3212_, lean_object* v_b_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
size_t v_sz_boxed_3216_; size_t v_i_boxed_3217_; lean_object* v_res_3218_; 
v_sz_boxed_3216_ = lean_unbox_usize(v_sz_3211_);
lean_dec(v_sz_3211_);
v_i_boxed_3217_ = lean_unbox_usize(v_i_3212_);
lean_dec(v_i_3212_);
v_res_3218_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6(v_as_3210_, v_sz_boxed_3216_, v_i_boxed_3217_, v_b_3213_, v___y_3214_, v___y_3215_);
lean_dec_ref(v___y_3214_);
lean_dec_ref(v_as_3210_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceConfig(lean_object* v_c_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_){
_start:
{
lean_object* v___x_3226_; uint8_t v___x_3227_; 
v___x_3226_ = ((lean_object*)(l_Lean_Fmt_fmtReduceConfig___closed__1));
lean_inc(v_c_3223_);
v___x_3227_ = l_Lean_Syntax_isOfKind(v_c_3223_, v___x_3226_);
if (v___x_3227_ == 0)
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
lean_dec(v_c_3223_);
v___x_3228_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3228_);
lean_ctor_set(v___x_3229_, 1, v_a_3225_);
return v___x_3229_;
}
else
{
lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; size_t v_sz_3233_; size_t v___x_3234_; lean_object* v___x_3235_; 
v___x_3230_ = lean_unsigned_to_nat(0u);
v___x_3231_ = l_Lean_Syntax_getArg(v_c_3223_, v___x_3230_);
lean_dec(v_c_3223_);
v___x_3232_ = l_Lean_Syntax_getArgs(v___x_3231_);
lean_dec(v___x_3231_);
v_sz_3233_ = lean_array_size(v___x_3232_);
v___x_3234_ = ((size_t)0ULL);
v___x_3235_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__0(v_sz_3233_, v___x_3234_, v___x_3232_);
if (!lean_is_scalar(v___x_3235_))
{
lean_object* v_val_3238_; size_t v_sz_3239_; lean_object* v_rbTks_3240_; lean_object* v_ts_3241_; lean_object* v_colonEqTks_3242_; lean_object* v_ids_3243_; lean_object* v_lbTks_3244_; lean_object* v_args_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; size_t v_sz_3258_; lean_object* v___x_3259_; 
v_val_3238_ = lean_ctor_get(v___x_3235_, 0);
lean_inc_n(v_val_3238_, 5);
lean_dec_ref_known(v___x_3235_, 1);
v_sz_3239_ = lean_array_size(v_val_3238_);
v_rbTks_3240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__1(v_sz_3239_, v___x_3234_, v_val_3238_);
v_ts_3241_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__2(v_sz_3239_, v___x_3234_, v_val_3238_);
v_colonEqTks_3242_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__3(v_sz_3239_, v___x_3234_, v_val_3238_);
v_ids_3243_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__4(v_sz_3239_, v___x_3234_, v_val_3238_);
v_lbTks_3244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtReduceConfig_spec__5(v_sz_3239_, v___x_3234_, v_val_3238_);
v_args_3245_ = ((lean_object*)(l_Lean_Fmt_fmtPipeOperator___closed__0));
v___x_3246_ = lean_array_get_size(v_ids_3243_);
v___x_3247_ = l_Array_toSubarray___redArg(v_ids_3243_, v___x_3230_, v___x_3246_);
v___x_3248_ = lean_array_get_size(v_colonEqTks_3242_);
v___x_3249_ = l_Array_toSubarray___redArg(v_colonEqTks_3242_, v___x_3230_, v___x_3248_);
v___x_3250_ = lean_array_get_size(v_ts_3241_);
v___x_3251_ = l_Array_toSubarray___redArg(v_ts_3241_, v___x_3230_, v___x_3250_);
v___x_3252_ = lean_array_get_size(v_rbTks_3240_);
v___x_3253_ = l_Array_toSubarray___redArg(v_rbTks_3240_, v___x_3230_, v___x_3252_);
v___x_3254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3251_);
lean_ctor_set(v___x_3254_, 1, v___x_3253_);
v___x_3255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3255_, 0, v___x_3249_);
lean_ctor_set(v___x_3255_, 1, v___x_3254_);
v___x_3256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3256_, 0, v___x_3247_);
lean_ctor_set(v___x_3256_, 1, v___x_3255_);
v___x_3257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3257_, 0, v_args_3245_);
lean_ctor_set(v___x_3257_, 1, v___x_3256_);
v_sz_3258_ = lean_array_size(v_lbTks_3244_);
v___x_3259_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtReduceConfig_spec__6(v_lbTks_3244_, v_sz_3258_, v___x_3234_, v___x_3257_, v_a_3224_, v_a_3225_);
lean_dec_ref(v_lbTks_3244_);
if (lean_ptr_tag(v___x_3259_) == 0)
{
lean_object* v_a_3260_; lean_object* v_a_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3269_; 
v_a_3260_ = lean_ctor_get(v___x_3259_, 0);
v_a_3261_ = lean_ctor_get(v___x_3259_, 1);
v_isSharedCheck_3269_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3269_ == 0)
{
v___x_3263_ = v___x_3259_;
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_a_3261_);
lean_inc(v_a_3260_);
lean_dec(v___x_3259_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v_fst_3265_; lean_object* v___x_3267_; 
v_fst_3265_ = lean_ctor_get(v_a_3260_, 0);
lean_inc(v_fst_3265_);
lean_dec(v_a_3260_);
if (v_isShared_3264_ == 0)
{
lean_ctor_set(v___x_3263_, 0, v_fst_3265_);
v___x_3267_ = v___x_3263_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v_fst_3265_);
lean_ctor_set(v_reuseFailAlloc_3268_, 1, v_a_3261_);
v___x_3267_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
return v___x_3267_;
}
}
}
else
{
lean_object* v_a_3270_; lean_object* v_a_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3278_; 
v_a_3270_ = lean_ctor_get(v___x_3259_, 0);
v_a_3271_ = lean_ctor_get(v___x_3259_, 1);
v_isSharedCheck_3278_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3278_ == 0)
{
v___x_3273_ = v___x_3259_;
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_a_3271_);
lean_inc(v_a_3270_);
lean_dec(v___x_3259_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3276_; 
if (v_isShared_3274_ == 0)
{
v___x_3276_ = v___x_3273_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v_a_3270_);
lean_ctor_set(v_reuseFailAlloc_3277_, 1, v_a_3271_);
v___x_3276_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
return v___x_3276_;
}
}
}
}
else
{
lean_object* v___x_3236_; lean_object* v___x_3237_; 
v___x_3236_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
lean_ctor_set(v___x_3237_, 1, v_a_3225_);
return v___x_3237_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceConfig___boxed(lean_object* v_c_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_){
_start:
{
lean_object* v_res_3282_; 
v_res_3282_ = l_Lean_Fmt_fmtReduceConfig(v_c_3279_, v_a_3280_, v_a_3281_);
lean_dec_ref(v_a_3280_);
return v_res_3282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceCmd(lean_object* v_x_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_){
_start:
{
lean_object* v___x_3290_; uint8_t v___x_3291_; 
v___x_3290_ = ((lean_object*)(l_Lean_Fmt_fmtReduceCmd___closed__1));
lean_inc(v_x_3287_);
v___x_3291_ = l_Lean_Syntax_isOfKind(v_x_3287_, v___x_3290_);
if (v___x_3291_ == 0)
{
lean_object* v___x_3292_; lean_object* v___x_3293_; 
lean_dec(v_x_3287_);
v___x_3292_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3292_);
lean_ctor_set(v___x_3293_, 1, v_a_3289_);
return v___x_3293_;
}
else
{
lean_object* v___x_3294_; lean_object* v_config_3295_; lean_object* v___x_3296_; uint8_t v___x_3297_; 
v___x_3294_ = lean_unsigned_to_nat(1u);
v_config_3295_ = l_Lean_Syntax_getArg(v_x_3287_, v___x_3294_);
v___x_3296_ = ((lean_object*)(l_Lean_Fmt_fmtReduceConfig___closed__1));
lean_inc(v_config_3295_);
v___x_3297_ = l_Lean_Syntax_isOfKind(v_config_3295_, v___x_3296_);
if (v___x_3297_ == 0)
{
lean_object* v___x_3298_; lean_object* v___x_3299_; 
lean_dec(v_config_3295_);
lean_dec(v_x_3287_);
v___x_3298_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3299_, 0, v___x_3298_);
lean_ctor_set(v___x_3299_, 1, v_a_3289_);
return v___x_3299_;
}
else
{
lean_object* v___x_3300_; lean_object* v_tk_3301_; lean_object* v___x_3302_; 
v___x_3300_ = lean_unsigned_to_nat(0u);
v_tk_3301_ = l_Lean_Syntax_getArg(v_x_3287_, v___x_3300_);
v___x_3302_ = l_Lean_Fmt_fmt(v_tk_3301_, v_a_3288_, v_a_3289_);
if (lean_ptr_tag(v___x_3302_) == 0)
{
lean_object* v_a_3303_; lean_object* v_a_3304_; lean_object* v___x_3305_; 
v_a_3303_ = lean_ctor_get(v___x_3302_, 0);
lean_inc(v_a_3303_);
v_a_3304_ = lean_ctor_get(v___x_3302_, 1);
lean_inc(v_a_3304_);
lean_dec_ref_known(v___x_3302_, 2);
v___x_3305_ = l_Lean_Fmt_fmtReduceConfig(v_config_3295_, v_a_3288_, v_a_3304_);
if (lean_ptr_tag(v___x_3305_) == 0)
{
lean_object* v_a_3306_; lean_object* v_a_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; uint8_t v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; 
v_a_3306_ = lean_ctor_get(v___x_3305_, 0);
lean_inc(v_a_3306_);
v_a_3307_ = lean_ctor_get(v___x_3305_, 1);
lean_inc(v_a_3307_);
lean_dec_ref_known(v___x_3305_, 2);
v___x_3308_ = lean_unsigned_to_nat(2u);
v___x_3309_ = l_Lean_Syntax_getArg(v_x_3287_, v___x_3308_);
lean_dec(v_x_3287_);
v___x_3310_ = 0;
v___x_3311_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3311_, 0, v___x_3297_);
lean_ctor_set_uint8(v___x_3311_, 1, v___x_3310_);
lean_ctor_set_uint8(v___x_3311_, 2, v___x_3310_);
lean_ctor_set_uint8(v___x_3311_, 3, v___x_3310_);
v___x_3312_ = l_Lean_Fmt_fmt(v___x_3309_, v_a_3288_, v_a_3307_);
if (lean_ptr_tag(v___x_3312_) == 0)
{
lean_object* v_a_3313_; lean_object* v_a_3314_; lean_object* v___x_3316_; uint8_t v_isShared_3317_; uint8_t v_isSharedCheck_3329_; 
v_a_3313_ = lean_ctor_get(v___x_3312_, 0);
v_a_3314_ = lean_ctor_get(v___x_3312_, 1);
v_isSharedCheck_3329_ = !lean_is_exclusive(v___x_3312_);
if (v_isSharedCheck_3329_ == 0)
{
v___x_3316_ = v___x_3312_;
v_isShared_3317_ = v_isSharedCheck_3329_;
goto v_resetjp_3315_;
}
else
{
lean_inc(v_a_3314_);
lean_inc(v_a_3313_);
lean_dec(v___x_3312_);
v___x_3316_ = lean_box(0);
v_isShared_3317_ = v_isSharedCheck_3329_;
goto v_resetjp_3315_;
}
v_resetjp_3315_:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3327_; 
v___x_3318_ = lean_mk_empty_array_with_capacity(v___x_3294_);
v___x_3319_ = lean_array_push(v___x_3318_, v_a_3303_);
v___x_3320_ = l_Array_append___redArg(v___x_3319_, v_a_3306_);
lean_dec(v_a_3306_);
lean_inc_ref(v___x_3311_);
v___x_3321_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3320_, v___x_3311_);
v___x_3322_ = lean_mk_empty_array_with_capacity(v___x_3308_);
v___x_3323_ = lean_array_push(v___x_3322_, v___x_3321_);
v___x_3324_ = lean_array_push(v___x_3323_, v_a_3313_);
v___x_3325_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3324_, v___x_3311_);
if (v_isShared_3317_ == 0)
{
lean_ctor_set(v___x_3316_, 0, v___x_3325_);
v___x_3327_ = v___x_3316_;
goto v_reusejp_3326_;
}
else
{
lean_object* v_reuseFailAlloc_3328_; 
v_reuseFailAlloc_3328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3328_, 0, v___x_3325_);
lean_ctor_set(v_reuseFailAlloc_3328_, 1, v_a_3314_);
v___x_3327_ = v_reuseFailAlloc_3328_;
goto v_reusejp_3326_;
}
v_reusejp_3326_:
{
return v___x_3327_;
}
}
}
else
{
lean_dec_ref_known(v___x_3311_, 0);
lean_dec(v_a_3306_);
lean_dec(v_a_3303_);
return v___x_3312_;
}
}
else
{
lean_object* v_a_3330_; lean_object* v_a_3331_; lean_object* v___x_3333_; uint8_t v_isShared_3334_; uint8_t v_isSharedCheck_3338_; 
lean_dec(v_a_3303_);
lean_dec(v_x_3287_);
v_a_3330_ = lean_ctor_get(v___x_3305_, 0);
v_a_3331_ = lean_ctor_get(v___x_3305_, 1);
v_isSharedCheck_3338_ = !lean_is_exclusive(v___x_3305_);
if (v_isSharedCheck_3338_ == 0)
{
v___x_3333_ = v___x_3305_;
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
else
{
lean_inc(v_a_3331_);
lean_inc(v_a_3330_);
lean_dec(v___x_3305_);
v___x_3333_ = lean_box(0);
v_isShared_3334_ = v_isSharedCheck_3338_;
goto v_resetjp_3332_;
}
v_resetjp_3332_:
{
lean_object* v___x_3336_; 
if (v_isShared_3334_ == 0)
{
v___x_3336_ = v___x_3333_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_a_3330_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v_a_3331_);
v___x_3336_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
return v___x_3336_;
}
}
}
}
else
{
lean_dec(v_config_3295_);
lean_dec(v_x_3287_);
return v___x_3302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtReduceCmd___boxed(lean_object* v_x_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_){
_start:
{
lean_object* v_res_3342_; 
v_res_3342_ = l_Lean_Fmt_fmtReduceCmd(v_x_3339_, v_a_3340_, v_a_3341_);
lean_dec_ref(v_a_3340_);
return v_res_3342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1(){
_start:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3349_ = l_Lean_Fmt_fmtAttribute;
v___x_3350_ = ((lean_object*)(l_Lean_Fmt_fmtReduceCmd___closed__1));
v___x_3351_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___closed__1));
v___x_3352_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtReduceCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3349_, v___x_3350_, v___x_3351_, v___x_3352_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___boxed(lean_object* v_a_3355_){
_start:
{
lean_object* v_res_3356_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1();
v_res_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3356_, 0, _res.v0);
}
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions(lean_object* v_x_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_){
_start:
{
lean_object* v___x_3364_; uint8_t v___x_3365_; 
v___x_3364_ = ((lean_object*)(l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1));
lean_inc(v_x_3361_);
v___x_3365_ = l_Lean_Syntax_isOfKind(v_x_3361_, v___x_3364_);
if (v___x_3365_ == 0)
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
lean_dec(v_x_3361_);
v___x_3366_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3367_, 0, v___x_3366_);
lean_ctor_set(v___x_3367_, 1, v_a_3363_);
return v___x_3367_;
}
else
{
lean_object* v___x_3368_; lean_object* v_tk_3369_; lean_object* v___x_3370_; 
v___x_3368_ = lean_unsigned_to_nat(0u);
v_tk_3369_ = l_Lean_Syntax_getArg(v_x_3361_, v___x_3368_);
v___x_3370_ = l_Lean_Fmt_fmt(v_tk_3369_, v_a_3362_, v_a_3363_);
if (lean_ptr_tag(v___x_3370_) == 0)
{
lean_object* v_a_3371_; lean_object* v_a_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; 
v_a_3371_ = lean_ctor_get(v___x_3370_, 0);
lean_inc(v_a_3371_);
v_a_3372_ = lean_ctor_get(v___x_3370_, 1);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___x_3370_, 2);
v___x_3373_ = lean_unsigned_to_nat(1u);
v___x_3374_ = l_Lean_Syntax_getArg(v_x_3361_, v___x_3373_);
lean_dec(v_x_3361_);
v___x_3375_ = l_Lean_Fmt_fmt(v___x_3374_, v_a_3362_, v_a_3372_);
if (lean_ptr_tag(v___x_3375_) == 0)
{
lean_object* v_a_3376_; lean_object* v_a_3377_; lean_object* v___x_3379_; uint8_t v_isShared_3380_; uint8_t v_isSharedCheck_3391_; 
v_a_3376_ = lean_ctor_get(v___x_3375_, 0);
v_a_3377_ = lean_ctor_get(v___x_3375_, 1);
v_isSharedCheck_3391_ = !lean_is_exclusive(v___x_3375_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3379_ = v___x_3375_;
v_isShared_3380_ = v_isSharedCheck_3391_;
goto v_resetjp_3378_;
}
else
{
lean_inc(v_a_3377_);
lean_inc(v_a_3376_);
lean_dec(v___x_3375_);
v___x_3379_ = lean_box(0);
v_isShared_3380_ = v_isSharedCheck_3391_;
goto v_resetjp_3378_;
}
v_resetjp_3378_:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; uint8_t v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3389_; 
v___x_3381_ = lean_unsigned_to_nat(2u);
v___x_3382_ = lean_mk_empty_array_with_capacity(v___x_3381_);
v___x_3383_ = lean_array_push(v___x_3382_, v_a_3371_);
v___x_3384_ = lean_array_push(v___x_3383_, v_a_3376_);
v___x_3385_ = 0;
v___x_3386_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3386_, 0, v___x_3365_);
lean_ctor_set_uint8(v___x_3386_, 1, v___x_3385_);
lean_ctor_set_uint8(v___x_3386_, 2, v___x_3385_);
lean_ctor_set_uint8(v___x_3386_, 3, v___x_3385_);
v___x_3387_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3384_, v___x_3386_);
if (v_isShared_3380_ == 0)
{
lean_ctor_set(v___x_3379_, 0, v___x_3387_);
v___x_3389_ = v___x_3379_;
goto v_reusejp_3388_;
}
else
{
lean_object* v_reuseFailAlloc_3390_; 
v_reuseFailAlloc_3390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3390_, 0, v___x_3387_);
lean_ctor_set(v_reuseFailAlloc_3390_, 1, v_a_3377_);
v___x_3389_ = v_reuseFailAlloc_3390_;
goto v_reusejp_3388_;
}
v_reusejp_3388_:
{
return v___x_3389_;
}
}
}
else
{
lean_dec(v_a_3371_);
return v___x_3375_;
}
}
else
{
lean_dec(v_x_3361_);
return v___x_3370_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetLibrarySuggestions___boxed(lean_object* v_x_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l_Lean_Fmt_fmtSetLibrarySuggestions(v_x_3392_, v_a_3393_, v_a_3394_);
lean_dec_ref(v_a_3393_);
return v_res_3395_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1(){
_start:
{
lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v___x_3402_ = l_Lean_Fmt_fmtAttribute;
v___x_3403_ = ((lean_object*)(l_Lean_Fmt_fmtSetLibrarySuggestions___closed__1));
v___x_3404_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___closed__1));
v___x_3405_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSetLibrarySuggestions___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3402_, v___x_3403_, v___x_3404_, v___x_3405_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___boxed(lean_object* v_a_3408_){
_start:
{
lean_object* v_res_3409_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1();
v_res_3409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3409_, 0, _res.v0);
}
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd(lean_object* v_x_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_){
_start:
{
lean_object* v___x_3418_; uint8_t v___x_3419_; 
v___x_3418_ = ((lean_object*)(l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1));
lean_inc(v_x_3415_);
v___x_3419_ = l_Lean_Syntax_isOfKind(v_x_3415_, v___x_3418_);
if (v___x_3419_ == 0)
{
lean_object* v___x_3420_; lean_object* v___x_3421_; 
lean_dec(v_x_3415_);
v___x_3420_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3421_, 0, v___x_3420_);
lean_ctor_set(v___x_3421_, 1, v_a_3417_);
return v___x_3421_;
}
else
{
lean_object* v___x_3422_; lean_object* v_tk_3423_; lean_object* v___x_3424_; 
v___x_3422_ = lean_unsigned_to_nat(0u);
v_tk_3423_ = l_Lean_Syntax_getArg(v_x_3415_, v___x_3422_);
v___x_3424_ = l_Lean_Fmt_fmt(v_tk_3423_, v_a_3416_, v_a_3417_);
if (lean_ptr_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; lean_object* v_a_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3425_);
v_a_3426_ = lean_ctor_get(v___x_3424_, 1);
lean_inc(v_a_3426_);
lean_dec_ref_known(v___x_3424_, 2);
v___x_3427_ = lean_unsigned_to_nat(1u);
v___x_3428_ = l_Lean_Syntax_getArg(v_x_3415_, v___x_3427_);
lean_dec(v_x_3415_);
v___x_3429_ = l_Lean_Fmt_fmt(v___x_3428_, v_a_3416_, v_a_3426_);
if (lean_ptr_tag(v___x_3429_) == 0)
{
lean_object* v_a_3430_; lean_object* v_a_3431_; lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3445_; 
v_a_3430_ = lean_ctor_get(v___x_3429_, 0);
v_a_3431_ = lean_ctor_get(v___x_3429_, 1);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___x_3429_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3433_ = v___x_3429_;
v_isShared_3434_ = v_isSharedCheck_3445_;
goto v_resetjp_3432_;
}
else
{
lean_inc(v_a_3431_);
lean_inc(v_a_3430_);
lean_dec(v___x_3429_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3445_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; uint8_t v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3443_; 
v___x_3435_ = lean_unsigned_to_nat(2u);
v___x_3436_ = lean_mk_empty_array_with_capacity(v___x_3435_);
v___x_3437_ = lean_array_push(v___x_3436_, v_a_3425_);
v___x_3438_ = lean_array_push(v___x_3437_, v_a_3430_);
v___x_3439_ = 0;
v___x_3440_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3440_, 0, v___x_3419_);
lean_ctor_set_uint8(v___x_3440_, 1, v___x_3439_);
lean_ctor_set_uint8(v___x_3440_, 2, v___x_3439_);
lean_ctor_set_uint8(v___x_3440_, 3, v___x_3439_);
v___x_3441_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3438_, v___x_3440_);
if (v_isShared_3434_ == 0)
{
lean_ctor_set(v___x_3433_, 0, v___x_3441_);
v___x_3443_ = v___x_3433_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v___x_3441_);
lean_ctor_set(v_reuseFailAlloc_3444_, 1, v_a_3431_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
else
{
lean_dec(v_a_3425_);
return v___x_3429_;
}
}
else
{
lean_dec(v_x_3415_);
return v___x_3424_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeKeyCmd___boxed(lean_object* v_x_3446_, lean_object* v_a_3447_, lean_object* v_a_3448_){
_start:
{
lean_object* v_res_3449_; 
v_res_3449_ = l_Lean_Fmt_fmtDiscrTreeKeyCmd(v_x_3446_, v_a_3447_, v_a_3448_);
lean_dec_ref(v_a_3447_);
return v_res_3449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1(){
_start:
{
lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3456_ = l_Lean_Fmt_fmtAttribute;
v___x_3457_ = ((lean_object*)(l_Lean_Fmt_fmtDiscrTreeKeyCmd___closed__1));
v___x_3458_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___closed__1));
v___x_3459_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDiscrTreeKeyCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3456_, v___x_3457_, v___x_3458_, v___x_3459_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___boxed(lean_object* v_a_3462_){
_start:
{
lean_object* v_res_3463_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1();
v_res_3463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3463_, 0, _res.v0);
}
return v_res_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd(lean_object* v_x_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_){
_start:
{
lean_object* v___x_3472_; uint8_t v___x_3473_; 
v___x_3472_ = ((lean_object*)(l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1));
lean_inc(v_x_3469_);
v___x_3473_ = l_Lean_Syntax_isOfKind(v_x_3469_, v___x_3472_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; lean_object* v___x_3475_; 
lean_dec(v_x_3469_);
v___x_3474_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3475_, 0, v___x_3474_);
lean_ctor_set(v___x_3475_, 1, v_a_3471_);
return v___x_3475_;
}
else
{
lean_object* v___x_3476_; lean_object* v_tk_3477_; lean_object* v___x_3478_; 
v___x_3476_ = lean_unsigned_to_nat(0u);
v_tk_3477_ = l_Lean_Syntax_getArg(v_x_3469_, v___x_3476_);
v___x_3478_ = l_Lean_Fmt_fmt(v_tk_3477_, v_a_3470_, v_a_3471_);
if (lean_ptr_tag(v___x_3478_) == 0)
{
lean_object* v_a_3479_; lean_object* v_a_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; 
v_a_3479_ = lean_ctor_get(v___x_3478_, 0);
lean_inc(v_a_3479_);
v_a_3480_ = lean_ctor_get(v___x_3478_, 1);
lean_inc(v_a_3480_);
lean_dec_ref_known(v___x_3478_, 2);
v___x_3481_ = lean_unsigned_to_nat(1u);
v___x_3482_ = l_Lean_Syntax_getArg(v_x_3469_, v___x_3481_);
lean_dec(v_x_3469_);
v___x_3483_ = l_Lean_Fmt_fmt(v___x_3482_, v_a_3470_, v_a_3480_);
if (lean_ptr_tag(v___x_3483_) == 0)
{
lean_object* v_a_3484_; lean_object* v_a_3485_; lean_object* v___x_3487_; uint8_t v_isShared_3488_; uint8_t v_isSharedCheck_3499_; 
v_a_3484_ = lean_ctor_get(v___x_3483_, 0);
v_a_3485_ = lean_ctor_get(v___x_3483_, 1);
v_isSharedCheck_3499_ = !lean_is_exclusive(v___x_3483_);
if (v_isSharedCheck_3499_ == 0)
{
v___x_3487_ = v___x_3483_;
v_isShared_3488_ = v_isSharedCheck_3499_;
goto v_resetjp_3486_;
}
else
{
lean_inc(v_a_3485_);
lean_inc(v_a_3484_);
lean_dec(v___x_3483_);
v___x_3487_ = lean_box(0);
v_isShared_3488_ = v_isSharedCheck_3499_;
goto v_resetjp_3486_;
}
v_resetjp_3486_:
{
lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; uint8_t v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3497_; 
v___x_3489_ = lean_unsigned_to_nat(2u);
v___x_3490_ = lean_mk_empty_array_with_capacity(v___x_3489_);
v___x_3491_ = lean_array_push(v___x_3490_, v_a_3479_);
v___x_3492_ = lean_array_push(v___x_3491_, v_a_3484_);
v___x_3493_ = 0;
v___x_3494_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3494_, 0, v___x_3473_);
lean_ctor_set_uint8(v___x_3494_, 1, v___x_3493_);
lean_ctor_set_uint8(v___x_3494_, 2, v___x_3493_);
lean_ctor_set_uint8(v___x_3494_, 3, v___x_3493_);
v___x_3495_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3492_, v___x_3494_);
if (v_isShared_3488_ == 0)
{
lean_ctor_set(v___x_3487_, 0, v___x_3495_);
v___x_3497_ = v___x_3487_;
goto v_reusejp_3496_;
}
else
{
lean_object* v_reuseFailAlloc_3498_; 
v_reuseFailAlloc_3498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3498_, 0, v___x_3495_);
lean_ctor_set(v_reuseFailAlloc_3498_, 1, v_a_3485_);
v___x_3497_ = v_reuseFailAlloc_3498_;
goto v_reusejp_3496_;
}
v_reusejp_3496_:
{
return v___x_3497_;
}
}
}
else
{
lean_dec(v_a_3479_);
return v___x_3483_;
}
}
else
{
lean_dec(v_x_3469_);
return v___x_3478_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___boxed(lean_object* v_x_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_){
_start:
{
lean_object* v_res_3503_; 
v_res_3503_ = l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd(v_x_3500_, v_a_3501_, v_a_3502_);
lean_dec_ref(v_a_3501_);
return v_res_3503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1(){
_start:
{
lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3510_ = l_Lean_Fmt_fmtAttribute;
v___x_3511_ = ((lean_object*)(l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___closed__1));
v___x_3512_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___closed__1));
v___x_3513_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDiscrTreeSimpKeyCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3510_, v___x_3511_, v___x_3512_, v___x_3513_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___boxed(lean_object* v_a_3516_){
_start:
{
lean_object* v_res_3517_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1();
v_res_3517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3517_, 0, _res.v0);
}
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSeal(lean_object* v_x_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_){
_start:
{
lean_object* v___x_3526_; uint8_t v___x_3527_; 
v___x_3526_ = ((lean_object*)(l_Lean_Fmt_fmtSeal___closed__1));
lean_inc(v_x_3523_);
v___x_3527_ = l_Lean_Syntax_isOfKind(v_x_3523_, v___x_3526_);
if (v___x_3527_ == 0)
{
lean_object* v___x_3528_; lean_object* v___x_3529_; 
lean_dec(v_x_3523_);
v___x_3528_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3529_, 0, v___x_3528_);
lean_ctor_set(v___x_3529_, 1, v_a_3525_);
return v___x_3529_;
}
else
{
lean_object* v___x_3530_; lean_object* v_tk_3531_; lean_object* v___x_3532_; 
v___x_3530_ = lean_unsigned_to_nat(0u);
v_tk_3531_ = l_Lean_Syntax_getArg(v_x_3523_, v___x_3530_);
v___x_3532_ = l_Lean_Fmt_fmt(v_tk_3531_, v_a_3524_, v_a_3525_);
if (lean_ptr_tag(v___x_3532_) == 0)
{
lean_object* v_a_3533_; lean_object* v_a_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v_ids_3537_; lean_object* v___x_3538_; 
v_a_3533_ = lean_ctor_get(v___x_3532_, 0);
lean_inc(v_a_3533_);
v_a_3534_ = lean_ctor_get(v___x_3532_, 1);
lean_inc(v_a_3534_);
lean_dec_ref_known(v___x_3532_, 2);
v___x_3535_ = lean_unsigned_to_nat(1u);
v___x_3536_ = l_Lean_Syntax_getArg(v_x_3523_, v___x_3535_);
lean_dec(v_x_3523_);
v_ids_3537_ = l_Lean_Syntax_getArgs(v___x_3536_);
lean_dec(v___x_3536_);
v___x_3538_ = l_Lean_Fmt_fmtArray___redArg(v_ids_3537_, v_a_3524_, v_a_3534_);
if (lean_ptr_tag(v___x_3538_) == 0)
{
lean_object* v_a_3539_; lean_object* v_a_3540_; lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3553_; 
v_a_3539_ = lean_ctor_get(v___x_3538_, 0);
v_a_3540_ = lean_ctor_get(v___x_3538_, 1);
v_isSharedCheck_3553_ = !lean_is_exclusive(v___x_3538_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3542_ = v___x_3538_;
v_isShared_3543_ = v_isSharedCheck_3553_;
goto v_resetjp_3541_;
}
else
{
lean_inc(v_a_3540_);
lean_inc(v_a_3539_);
lean_dec(v___x_3538_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3553_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; uint8_t v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3551_; 
v___x_3544_ = lean_mk_empty_array_with_capacity(v___x_3535_);
v___x_3545_ = lean_array_push(v___x_3544_, v_a_3533_);
v___x_3546_ = l_Array_append___redArg(v___x_3545_, v_a_3539_);
lean_dec(v_a_3539_);
v___x_3547_ = 0;
v___x_3548_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3548_, 0, v___x_3527_);
lean_ctor_set_uint8(v___x_3548_, 1, v___x_3547_);
lean_ctor_set_uint8(v___x_3548_, 2, v___x_3547_);
lean_ctor_set_uint8(v___x_3548_, 3, v___x_3547_);
v___x_3549_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3546_, v___x_3548_);
if (v_isShared_3543_ == 0)
{
lean_ctor_set(v___x_3542_, 0, v___x_3549_);
v___x_3551_ = v___x_3542_;
goto v_reusejp_3550_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v___x_3549_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v_a_3540_);
v___x_3551_ = v_reuseFailAlloc_3552_;
goto v_reusejp_3550_;
}
v_reusejp_3550_:
{
return v___x_3551_;
}
}
}
else
{
lean_object* v_a_3554_; lean_object* v_a_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3562_; 
lean_dec(v_a_3533_);
v_a_3554_ = lean_ctor_get(v___x_3538_, 0);
v_a_3555_ = lean_ctor_get(v___x_3538_, 1);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3538_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3557_ = v___x_3538_;
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_a_3555_);
lean_inc(v_a_3554_);
lean_dec(v___x_3538_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3560_; 
if (v_isShared_3558_ == 0)
{
v___x_3560_ = v___x_3557_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v_a_3554_);
lean_ctor_set(v_reuseFailAlloc_3561_, 1, v_a_3555_);
v___x_3560_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
return v___x_3560_;
}
}
}
}
else
{
lean_dec(v_x_3523_);
return v___x_3532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSeal___boxed(lean_object* v_x_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_){
_start:
{
lean_object* v_res_3566_; 
v_res_3566_ = l_Lean_Fmt_fmtSeal(v_x_3563_, v_a_3564_, v_a_3565_);
lean_dec_ref(v_a_3564_);
return v_res_3566_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1(){
_start:
{
lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; 
v___x_3573_ = l_Lean_Fmt_fmtAttribute;
v___x_3574_ = ((lean_object*)(l_Lean_Fmt_fmtSeal___closed__1));
v___x_3575_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___closed__1));
v___x_3576_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSeal___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3573_, v___x_3574_, v___x_3575_, v___x_3576_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___boxed(lean_object* v_a_3579_){
_start:
{
lean_object* v_res_3580_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1();
v_res_3580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3580_, 0, _res.v0);
}
return v_res_3580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnseal(lean_object* v_x_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_){
_start:
{
lean_object* v___x_3589_; uint8_t v___x_3590_; 
v___x_3589_ = ((lean_object*)(l_Lean_Fmt_fmtUnseal___closed__1));
lean_inc(v_x_3586_);
v___x_3590_ = l_Lean_Syntax_isOfKind(v_x_3586_, v___x_3589_);
if (v___x_3590_ == 0)
{
lean_object* v___x_3591_; lean_object* v___x_3592_; 
lean_dec(v_x_3586_);
v___x_3591_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3592_, 0, v___x_3591_);
lean_ctor_set(v___x_3592_, 1, v_a_3588_);
return v___x_3592_;
}
else
{
lean_object* v___x_3593_; lean_object* v_tk_3594_; lean_object* v___x_3595_; 
v___x_3593_ = lean_unsigned_to_nat(0u);
v_tk_3594_ = l_Lean_Syntax_getArg(v_x_3586_, v___x_3593_);
v___x_3595_ = l_Lean_Fmt_fmt(v_tk_3594_, v_a_3587_, v_a_3588_);
if (lean_ptr_tag(v___x_3595_) == 0)
{
lean_object* v_a_3596_; lean_object* v_a_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v_ids_3600_; lean_object* v___x_3601_; 
v_a_3596_ = lean_ctor_get(v___x_3595_, 0);
lean_inc(v_a_3596_);
v_a_3597_ = lean_ctor_get(v___x_3595_, 1);
lean_inc(v_a_3597_);
lean_dec_ref_known(v___x_3595_, 2);
v___x_3598_ = lean_unsigned_to_nat(1u);
v___x_3599_ = l_Lean_Syntax_getArg(v_x_3586_, v___x_3598_);
lean_dec(v_x_3586_);
v_ids_3600_ = l_Lean_Syntax_getArgs(v___x_3599_);
lean_dec(v___x_3599_);
v___x_3601_ = l_Lean_Fmt_fmtArray___redArg(v_ids_3600_, v_a_3587_, v_a_3597_);
if (lean_ptr_tag(v___x_3601_) == 0)
{
lean_object* v_a_3602_; lean_object* v_a_3603_; lean_object* v___x_3605_; uint8_t v_isShared_3606_; uint8_t v_isSharedCheck_3616_; 
v_a_3602_ = lean_ctor_get(v___x_3601_, 0);
v_a_3603_ = lean_ctor_get(v___x_3601_, 1);
v_isSharedCheck_3616_ = !lean_is_exclusive(v___x_3601_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3605_ = v___x_3601_;
v_isShared_3606_ = v_isSharedCheck_3616_;
goto v_resetjp_3604_;
}
else
{
lean_inc(v_a_3603_);
lean_inc(v_a_3602_);
lean_dec(v___x_3601_);
v___x_3605_ = lean_box(0);
v_isShared_3606_ = v_isSharedCheck_3616_;
goto v_resetjp_3604_;
}
v_resetjp_3604_:
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; uint8_t v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3614_; 
v___x_3607_ = lean_mk_empty_array_with_capacity(v___x_3598_);
v___x_3608_ = lean_array_push(v___x_3607_, v_a_3596_);
v___x_3609_ = l_Array_append___redArg(v___x_3608_, v_a_3602_);
lean_dec(v_a_3602_);
v___x_3610_ = 0;
v___x_3611_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3611_, 0, v___x_3590_);
lean_ctor_set_uint8(v___x_3611_, 1, v___x_3610_);
lean_ctor_set_uint8(v___x_3611_, 2, v___x_3610_);
lean_ctor_set_uint8(v___x_3611_, 3, v___x_3610_);
v___x_3612_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3609_, v___x_3611_);
if (v_isShared_3606_ == 0)
{
lean_ctor_set(v___x_3605_, 0, v___x_3612_);
v___x_3614_ = v___x_3605_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3612_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v_a_3603_);
v___x_3614_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
return v___x_3614_;
}
}
}
else
{
lean_object* v_a_3617_; lean_object* v_a_3618_; lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3625_; 
lean_dec(v_a_3596_);
v_a_3617_ = lean_ctor_get(v___x_3601_, 0);
v_a_3618_ = lean_ctor_get(v___x_3601_, 1);
v_isSharedCheck_3625_ = !lean_is_exclusive(v___x_3601_);
if (v_isSharedCheck_3625_ == 0)
{
v___x_3620_ = v___x_3601_;
v_isShared_3621_ = v_isSharedCheck_3625_;
goto v_resetjp_3619_;
}
else
{
lean_inc(v_a_3618_);
lean_inc(v_a_3617_);
lean_dec(v___x_3601_);
v___x_3620_ = lean_box(0);
v_isShared_3621_ = v_isSharedCheck_3625_;
goto v_resetjp_3619_;
}
v_resetjp_3619_:
{
lean_object* v___x_3623_; 
if (v_isShared_3621_ == 0)
{
v___x_3623_ = v___x_3620_;
goto v_reusejp_3622_;
}
else
{
lean_object* v_reuseFailAlloc_3624_; 
v_reuseFailAlloc_3624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v_a_3617_);
lean_ctor_set(v_reuseFailAlloc_3624_, 1, v_a_3618_);
v___x_3623_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3622_;
}
v_reusejp_3622_:
{
return v___x_3623_;
}
}
}
}
else
{
lean_dec(v_x_3586_);
return v___x_3595_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnseal___boxed(lean_object* v_x_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l_Lean_Fmt_fmtUnseal(v_x_3626_, v_a_3627_, v_a_3628_);
lean_dec_ref(v_a_3627_);
return v_res_3629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1(){
_start:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3636_ = l_Lean_Fmt_fmtAttribute;
v___x_3637_ = ((lean_object*)(l_Lean_Fmt_fmtUnseal___closed__1));
v___x_3638_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___closed__1));
v___x_3639_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnseal___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3636_, v___x_3637_, v___x_3638_, v___x_3639_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___boxed(lean_object* v_a_3642_){
_start:
{
lean_object* v_res_3643_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1();
v_res_3643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3643_, 0, _res.v0);
}
return v_res_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeCmd(lean_object* v_x_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_){
_start:
{
lean_object* v___x_3652_; uint8_t v___x_3653_; 
v___x_3652_ = ((lean_object*)(l_Lean_Fmt_fmtTimeCmd___closed__1));
lean_inc(v_x_3649_);
v___x_3653_ = l_Lean_Syntax_isOfKind(v_x_3649_, v___x_3652_);
if (v___x_3653_ == 0)
{
lean_object* v___x_3654_; lean_object* v___x_3655_; 
lean_dec(v_x_3649_);
v___x_3654_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
lean_ctor_set(v___x_3655_, 1, v_a_3651_);
return v___x_3655_;
}
else
{
lean_object* v___x_3656_; lean_object* v_tk_3657_; lean_object* v___x_3658_; 
v___x_3656_ = lean_unsigned_to_nat(0u);
v_tk_3657_ = l_Lean_Syntax_getArg(v_x_3649_, v___x_3656_);
v___x_3658_ = l_Lean_Fmt_fmt(v_tk_3657_, v_a_3650_, v_a_3651_);
if (lean_ptr_tag(v___x_3658_) == 0)
{
lean_object* v_a_3659_; lean_object* v_a_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v_a_3659_ = lean_ctor_get(v___x_3658_, 0);
lean_inc(v_a_3659_);
v_a_3660_ = lean_ctor_get(v___x_3658_, 1);
lean_inc(v_a_3660_);
lean_dec_ref_known(v___x_3658_, 2);
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = l_Lean_Syntax_getArg(v_x_3649_, v___x_3661_);
lean_dec(v_x_3649_);
v___x_3663_ = l_Lean_Fmt_fmt(v___x_3662_, v_a_3650_, v_a_3660_);
if (lean_ptr_tag(v___x_3663_) == 0)
{
lean_object* v_a_3664_; lean_object* v_a_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3677_; 
v_a_3664_ = lean_ctor_get(v___x_3663_, 0);
v_a_3665_ = lean_ctor_get(v___x_3663_, 1);
v_isSharedCheck_3677_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3667_ = v___x_3663_;
v_isShared_3668_ = v_isSharedCheck_3677_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_a_3665_);
lean_inc(v_a_3664_);
lean_dec(v___x_3663_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3677_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3675_; 
v___x_3669_ = lean_unsigned_to_nat(2u);
v___x_3670_ = lean_mk_empty_array_with_capacity(v___x_3669_);
v___x_3671_ = lean_array_push(v___x_3670_, v_a_3659_);
v___x_3672_ = lean_array_push(v___x_3671_, v_a_3664_);
v___x_3673_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3672_);
lean_dec_ref(v___x_3672_);
if (v_isShared_3668_ == 0)
{
lean_ctor_set(v___x_3667_, 0, v___x_3673_);
v___x_3675_ = v___x_3667_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3676_, 0, v___x_3673_);
lean_ctor_set(v_reuseFailAlloc_3676_, 1, v_a_3665_);
v___x_3675_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
return v___x_3675_;
}
}
}
else
{
lean_dec(v_a_3659_);
return v___x_3663_;
}
}
else
{
lean_dec(v_x_3649_);
return v___x_3658_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeCmd___boxed(lean_object* v_x_3678_, lean_object* v_a_3679_, lean_object* v_a_3680_){
_start:
{
lean_object* v_res_3681_; 
v_res_3681_ = l_Lean_Fmt_fmtTimeCmd(v_x_3678_, v_a_3679_, v_a_3680_);
lean_dec_ref(v_a_3679_);
return v_res_3681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1(){
_start:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3688_ = l_Lean_Fmt_fmtAttribute;
v___x_3689_ = ((lean_object*)(l_Lean_Fmt_fmtTimeCmd___closed__1));
v___x_3690_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___closed__1));
v___x_3691_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTimeCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3688_, v___x_3689_, v___x_3690_, v___x_3691_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___boxed(lean_object* v_a_3694_){
_start:
{
lean_object* v_res_3695_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1();
v_res_3695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3695_, 0, _res.v0);
}
return v_res_3695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTactic(lean_object* v_x_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_){
_start:
{
lean_object* v___x_3704_; uint8_t v___x_3705_; 
v___x_3704_ = ((lean_object*)(l_Lean_Fmt_fmtCheckTactic___closed__1));
lean_inc(v_x_3701_);
v___x_3705_ = l_Lean_Syntax_isOfKind(v_x_3701_, v___x_3704_);
if (v___x_3705_ == 0)
{
lean_object* v___x_3706_; lean_object* v___x_3707_; 
lean_dec(v_x_3701_);
v___x_3706_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3707_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3707_, 0, v___x_3706_);
lean_ctor_set(v___x_3707_, 1, v_a_3703_);
return v___x_3707_;
}
else
{
lean_object* v___x_3708_; lean_object* v_tk_3709_; lean_object* v___x_3710_; 
v___x_3708_ = lean_unsigned_to_nat(0u);
v_tk_3709_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3708_);
v___x_3710_ = l_Lean_Fmt_fmt(v_tk_3709_, v_a_3702_, v_a_3703_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; lean_object* v_a_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
lean_inc(v_a_3711_);
v_a_3712_ = lean_ctor_get(v___x_3710_, 1);
lean_inc(v_a_3712_);
lean_dec_ref_known(v___x_3710_, 2);
v___x_3713_ = lean_unsigned_to_nat(1u);
v___x_3714_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3713_);
v___x_3715_ = l_Lean_Fmt_fmt(v___x_3714_, v_a_3702_, v_a_3712_);
if (lean_ptr_tag(v___x_3715_) == 0)
{
lean_object* v_a_3716_; lean_object* v_a_3717_; lean_object* v___x_3718_; lean_object* v_arrowTk_3719_; lean_object* v___x_3720_; 
v_a_3716_ = lean_ctor_get(v___x_3715_, 0);
lean_inc(v_a_3716_);
v_a_3717_ = lean_ctor_get(v___x_3715_, 1);
lean_inc(v_a_3717_);
lean_dec_ref_known(v___x_3715_, 2);
v___x_3718_ = lean_unsigned_to_nat(2u);
v_arrowTk_3719_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3718_);
v___x_3720_ = l_Lean_Fmt_fmt(v_arrowTk_3719_, v_a_3702_, v_a_3717_);
if (lean_ptr_tag(v___x_3720_) == 0)
{
lean_object* v_a_3721_; lean_object* v_a_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; 
v_a_3721_ = lean_ctor_get(v___x_3720_, 0);
lean_inc(v_a_3721_);
v_a_3722_ = lean_ctor_get(v___x_3720_, 1);
lean_inc(v_a_3722_);
lean_dec_ref_known(v___x_3720_, 2);
v___x_3723_ = lean_unsigned_to_nat(3u);
v___x_3724_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3723_);
v___x_3725_ = l_Lean_Fmt_fmt(v___x_3724_, v_a_3702_, v_a_3722_);
if (lean_ptr_tag(v___x_3725_) == 0)
{
lean_object* v_a_3726_; lean_object* v_a_3727_; lean_object* v___x_3728_; lean_object* v_byTk_3729_; lean_object* v___x_3730_; 
v_a_3726_ = lean_ctor_get(v___x_3725_, 0);
lean_inc(v_a_3726_);
v_a_3727_ = lean_ctor_get(v___x_3725_, 1);
lean_inc(v_a_3727_);
lean_dec_ref_known(v___x_3725_, 2);
v___x_3728_ = lean_unsigned_to_nat(4u);
v_byTk_3729_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3728_);
v___x_3730_ = l_Lean_Fmt_fmt(v_byTk_3729_, v_a_3702_, v_a_3727_);
if (lean_ptr_tag(v___x_3730_) == 0)
{
lean_object* v_a_3731_; lean_object* v_a_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v_a_3731_ = lean_ctor_get(v___x_3730_, 0);
lean_inc(v_a_3731_);
v_a_3732_ = lean_ctor_get(v___x_3730_, 1);
lean_inc(v_a_3732_);
lean_dec_ref_known(v___x_3730_, 2);
v___x_3733_ = lean_unsigned_to_nat(5u);
v___x_3734_ = l_Lean_Syntax_getArg(v_x_3701_, v___x_3733_);
lean_dec(v_x_3701_);
v___x_3735_ = l_Lean_Fmt_fmt(v___x_3734_, v_a_3702_, v_a_3732_);
if (lean_ptr_tag(v___x_3735_) == 0)
{
lean_object* v_a_3736_; lean_object* v_a_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3758_; 
v_a_3736_ = lean_ctor_get(v___x_3735_, 0);
v_a_3737_ = lean_ctor_get(v___x_3735_, 1);
v_isSharedCheck_3758_ = !lean_is_exclusive(v___x_3735_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3739_ = v___x_3735_;
v_isShared_3740_ = v_isSharedCheck_3758_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_a_3737_);
lean_inc(v_a_3736_);
lean_dec(v___x_3735_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3758_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; uint8_t v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3756_; 
v___x_3741_ = lean_mk_empty_array_with_capacity(v___x_3723_);
v___x_3742_ = lean_array_push(v___x_3741_, v_a_3716_);
v___x_3743_ = lean_array_push(v___x_3742_, v_a_3721_);
v___x_3744_ = lean_array_push(v___x_3743_, v_a_3726_);
v___x_3745_ = 0;
v___x_3746_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3746_, 0, v___x_3705_);
lean_ctor_set_uint8(v___x_3746_, 1, v___x_3745_);
lean_ctor_set_uint8(v___x_3746_, 2, v___x_3705_);
lean_ctor_set_uint8(v___x_3746_, 3, v___x_3745_);
lean_ctor_set_uint8(v___x_3746_, 4, v___x_3745_);
v___x_3747_ = l_Lean_Fmt_Layouts_infixOperator(v___x_3744_, v___x_3746_);
lean_dec_ref_known(v___x_3746_, 0);
v___x_3748_ = lean_mk_empty_array_with_capacity(v___x_3718_);
v___x_3749_ = lean_array_push(v___x_3748_, v_a_3711_);
v___x_3750_ = lean_array_push(v___x_3749_, v___x_3747_);
v___x_3751_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3751_, 0, v___x_3705_);
lean_ctor_set_uint8(v___x_3751_, 1, v___x_3745_);
lean_ctor_set_uint8(v___x_3751_, 2, v___x_3745_);
lean_ctor_set_uint8(v___x_3751_, 3, v___x_3745_);
v___x_3752_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3750_, v___x_3751_);
v___x_3753_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3753_, 0, v___x_3705_);
lean_ctor_set_uint8(v___x_3753_, 1, v___x_3705_);
v___x_3754_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3752_, v_a_3731_, v_a_3736_, v___x_3753_);
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3754_);
v___x_3756_ = v___x_3739_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3757_; 
v_reuseFailAlloc_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3757_, 0, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3757_, 1, v_a_3737_);
v___x_3756_ = v_reuseFailAlloc_3757_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
return v___x_3756_;
}
}
}
else
{
lean_dec(v_a_3731_);
lean_dec(v_a_3726_);
lean_dec(v_a_3721_);
lean_dec(v_a_3716_);
lean_dec(v_a_3711_);
return v___x_3735_;
}
}
else
{
lean_dec(v_a_3726_);
lean_dec(v_a_3721_);
lean_dec(v_a_3716_);
lean_dec(v_a_3711_);
lean_dec(v_x_3701_);
return v___x_3730_;
}
}
else
{
lean_dec(v_a_3721_);
lean_dec(v_a_3716_);
lean_dec(v_a_3711_);
lean_dec(v_x_3701_);
return v___x_3725_;
}
}
else
{
lean_dec(v_a_3716_);
lean_dec(v_a_3711_);
lean_dec(v_x_3701_);
return v___x_3720_;
}
}
else
{
lean_dec(v_a_3711_);
lean_dec(v_x_3701_);
return v___x_3715_;
}
}
else
{
lean_dec(v_x_3701_);
return v___x_3710_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTactic___boxed(lean_object* v_x_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_){
_start:
{
lean_object* v_res_3762_; 
v_res_3762_ = l_Lean_Fmt_fmtCheckTactic(v_x_3759_, v_a_3760_, v_a_3761_);
lean_dec_ref(v_a_3760_);
return v_res_3762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1(){
_start:
{
lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3769_ = l_Lean_Fmt_fmtAttribute;
v___x_3770_ = ((lean_object*)(l_Lean_Fmt_fmtCheckTactic___closed__1));
v___x_3771_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___closed__1));
v___x_3772_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCheckTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3769_, v___x_3770_, v___x_3771_, v___x_3772_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___boxed(lean_object* v_a_3775_){
_start:
{
lean_object* v_res_3776_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1();
v_res_3776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3776_, 0, _res.v0);
}
return v_res_3776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTacticFailure(lean_object* v_x_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_){
_start:
{
lean_object* v___x_3785_; uint8_t v___x_3786_; 
v___x_3785_ = ((lean_object*)(l_Lean_Fmt_fmtCheckTacticFailure___closed__1));
lean_inc(v_x_3782_);
v___x_3786_ = l_Lean_Syntax_isOfKind(v_x_3782_, v___x_3785_);
if (v___x_3786_ == 0)
{
lean_object* v___x_3787_; lean_object* v___x_3788_; 
lean_dec(v_x_3782_);
v___x_3787_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3787_);
lean_ctor_set(v___x_3788_, 1, v_a_3784_);
return v___x_3788_;
}
else
{
lean_object* v___x_3789_; lean_object* v_tk_3790_; lean_object* v___x_3791_; 
v___x_3789_ = lean_unsigned_to_nat(0u);
v_tk_3790_ = l_Lean_Syntax_getArg(v_x_3782_, v___x_3789_);
v___x_3791_ = l_Lean_Fmt_fmt(v_tk_3790_, v_a_3783_, v_a_3784_);
if (lean_ptr_tag(v___x_3791_) == 0)
{
lean_object* v_a_3792_; lean_object* v_a_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v_a_3792_ = lean_ctor_get(v___x_3791_, 0);
lean_inc(v_a_3792_);
v_a_3793_ = lean_ctor_get(v___x_3791_, 1);
lean_inc(v_a_3793_);
lean_dec_ref_known(v___x_3791_, 2);
v___x_3794_ = lean_unsigned_to_nat(1u);
v___x_3795_ = l_Lean_Syntax_getArg(v_x_3782_, v___x_3794_);
v___x_3796_ = l_Lean_Fmt_fmt(v___x_3795_, v_a_3783_, v_a_3793_);
if (lean_ptr_tag(v___x_3796_) == 0)
{
lean_object* v_a_3797_; lean_object* v_a_3798_; lean_object* v___x_3799_; lean_object* v_byTk_3800_; uint8_t v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; 
v_a_3797_ = lean_ctor_get(v___x_3796_, 0);
lean_inc(v_a_3797_);
v_a_3798_ = lean_ctor_get(v___x_3796_, 1);
lean_inc(v_a_3798_);
lean_dec_ref_known(v___x_3796_, 2);
v___x_3799_ = lean_unsigned_to_nat(2u);
v_byTk_3800_ = l_Lean_Syntax_getArg(v_x_3782_, v___x_3799_);
v___x_3801_ = 0;
v___x_3802_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3802_, 0, v___x_3786_);
lean_ctor_set_uint8(v___x_3802_, 1, v___x_3801_);
lean_ctor_set_uint8(v___x_3802_, 2, v___x_3801_);
lean_ctor_set_uint8(v___x_3802_, 3, v___x_3801_);
v___x_3803_ = l_Lean_Fmt_fmt(v_byTk_3800_, v_a_3783_, v_a_3798_);
if (lean_ptr_tag(v___x_3803_) == 0)
{
lean_object* v_a_3804_; lean_object* v_a_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; 
v_a_3804_ = lean_ctor_get(v___x_3803_, 0);
lean_inc(v_a_3804_);
v_a_3805_ = lean_ctor_get(v___x_3803_, 1);
lean_inc(v_a_3805_);
lean_dec_ref_known(v___x_3803_, 2);
v___x_3806_ = lean_unsigned_to_nat(3u);
v___x_3807_ = l_Lean_Syntax_getArg(v_x_3782_, v___x_3806_);
lean_dec(v_x_3782_);
v___x_3808_ = l_Lean_Fmt_fmt(v___x_3807_, v_a_3783_, v_a_3805_);
if (lean_ptr_tag(v___x_3808_) == 0)
{
lean_object* v_a_3809_; lean_object* v_a_3810_; lean_object* v___x_3812_; uint8_t v_isShared_3813_; uint8_t v_isSharedCheck_3823_; 
v_a_3809_ = lean_ctor_get(v___x_3808_, 0);
v_a_3810_ = lean_ctor_get(v___x_3808_, 1);
v_isSharedCheck_3823_ = !lean_is_exclusive(v___x_3808_);
if (v_isSharedCheck_3823_ == 0)
{
v___x_3812_ = v___x_3808_;
v_isShared_3813_ = v_isSharedCheck_3823_;
goto v_resetjp_3811_;
}
else
{
lean_inc(v_a_3810_);
lean_inc(v_a_3809_);
lean_dec(v___x_3808_);
v___x_3812_ = lean_box(0);
v_isShared_3813_ = v_isSharedCheck_3823_;
goto v_resetjp_3811_;
}
v_resetjp_3811_:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3821_; 
v___x_3814_ = lean_mk_empty_array_with_capacity(v___x_3799_);
v___x_3815_ = lean_array_push(v___x_3814_, v_a_3792_);
v___x_3816_ = lean_array_push(v___x_3815_, v_a_3797_);
v___x_3817_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3816_, v___x_3802_);
v___x_3818_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3818_, 0, v___x_3786_);
lean_ctor_set_uint8(v___x_3818_, 1, v___x_3786_);
v___x_3819_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3817_, v_a_3804_, v_a_3809_, v___x_3818_);
if (v_isShared_3813_ == 0)
{
lean_ctor_set(v___x_3812_, 0, v___x_3819_);
v___x_3821_ = v___x_3812_;
goto v_reusejp_3820_;
}
else
{
lean_object* v_reuseFailAlloc_3822_; 
v_reuseFailAlloc_3822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3822_, 0, v___x_3819_);
lean_ctor_set(v_reuseFailAlloc_3822_, 1, v_a_3810_);
v___x_3821_ = v_reuseFailAlloc_3822_;
goto v_reusejp_3820_;
}
v_reusejp_3820_:
{
return v___x_3821_;
}
}
}
else
{
lean_dec(v_a_3804_);
lean_dec_ref_known(v___x_3802_, 0);
lean_dec(v_a_3797_);
lean_dec(v_a_3792_);
return v___x_3808_;
}
}
else
{
lean_dec_ref_known(v___x_3802_, 0);
lean_dec(v_a_3797_);
lean_dec(v_a_3792_);
lean_dec(v_x_3782_);
return v___x_3803_;
}
}
else
{
lean_dec(v_a_3792_);
lean_dec(v_x_3782_);
return v___x_3796_;
}
}
else
{
lean_dec(v_x_3782_);
return v___x_3791_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckTacticFailure___boxed(lean_object* v_x_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_){
_start:
{
lean_object* v_res_3827_; 
v_res_3827_ = l_Lean_Fmt_fmtCheckTacticFailure(v_x_3824_, v_a_3825_, v_a_3826_);
lean_dec_ref(v_a_3825_);
return v_res_3827_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1(){
_start:
{
lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
v___x_3834_ = l_Lean_Fmt_fmtAttribute;
v___x_3835_ = ((lean_object*)(l_Lean_Fmt_fmtCheckTacticFailure___closed__1));
v___x_3836_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___closed__1));
v___x_3837_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCheckTacticFailure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3834_, v___x_3835_, v___x_3836_, v___x_3837_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___boxed(lean_object* v_a_3840_){
_start:
{
lean_object* v_res_3841_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1();
v_res_3841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3841_, 0, _res.v0);
}
return v_res_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimp(lean_object* v_x_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_){
_start:
{
lean_object* v___x_3850_; uint8_t v___x_3851_; 
v___x_3850_ = ((lean_object*)(l_Lean_Fmt_fmtCheckSimp___closed__1));
lean_inc(v_x_3847_);
v___x_3851_ = l_Lean_Syntax_isOfKind(v_x_3847_, v___x_3850_);
if (v___x_3851_ == 0)
{
lean_object* v___x_3852_; lean_object* v___x_3853_; 
lean_dec(v_x_3847_);
v___x_3852_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3853_, 0, v___x_3852_);
lean_ctor_set(v___x_3853_, 1, v_a_3849_);
return v___x_3853_;
}
else
{
lean_object* v___x_3854_; lean_object* v_tk_3855_; lean_object* v___x_3856_; 
v___x_3854_ = lean_unsigned_to_nat(0u);
v_tk_3855_ = l_Lean_Syntax_getArg(v_x_3847_, v___x_3854_);
v___x_3856_ = l_Lean_Fmt_fmt(v_tk_3855_, v_a_3848_, v_a_3849_);
if (lean_ptr_tag(v___x_3856_) == 0)
{
lean_object* v_a_3857_; lean_object* v_a_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v_a_3857_ = lean_ctor_get(v___x_3856_, 0);
lean_inc(v_a_3857_);
v_a_3858_ = lean_ctor_get(v___x_3856_, 1);
lean_inc(v_a_3858_);
lean_dec_ref_known(v___x_3856_, 2);
v___x_3859_ = lean_unsigned_to_nat(1u);
v___x_3860_ = l_Lean_Syntax_getArg(v_x_3847_, v___x_3859_);
v___x_3861_ = l_Lean_Fmt_fmt(v___x_3860_, v_a_3848_, v_a_3858_);
if (lean_ptr_tag(v___x_3861_) == 0)
{
lean_object* v_a_3862_; lean_object* v_a_3863_; lean_object* v___x_3864_; lean_object* v_arrowTk_3865_; lean_object* v___x_3866_; 
v_a_3862_ = lean_ctor_get(v___x_3861_, 0);
lean_inc(v_a_3862_);
v_a_3863_ = lean_ctor_get(v___x_3861_, 1);
lean_inc(v_a_3863_);
lean_dec_ref_known(v___x_3861_, 2);
v___x_3864_ = lean_unsigned_to_nat(2u);
v_arrowTk_3865_ = l_Lean_Syntax_getArg(v_x_3847_, v___x_3864_);
v___x_3866_ = l_Lean_Fmt_fmt(v_arrowTk_3865_, v_a_3848_, v_a_3863_);
if (lean_ptr_tag(v___x_3866_) == 0)
{
lean_object* v_a_3867_; lean_object* v_a_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; 
v_a_3867_ = lean_ctor_get(v___x_3866_, 0);
lean_inc(v_a_3867_);
v_a_3868_ = lean_ctor_get(v___x_3866_, 1);
lean_inc(v_a_3868_);
lean_dec_ref_known(v___x_3866_, 2);
v___x_3869_ = lean_unsigned_to_nat(3u);
v___x_3870_ = l_Lean_Syntax_getArg(v_x_3847_, v___x_3869_);
lean_dec(v_x_3847_);
v___x_3871_ = l_Lean_Fmt_fmt(v___x_3870_, v_a_3848_, v_a_3868_);
if (lean_ptr_tag(v___x_3871_) == 0)
{
lean_object* v_a_3872_; lean_object* v_a_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3892_; 
v_a_3872_ = lean_ctor_get(v___x_3871_, 0);
v_a_3873_ = lean_ctor_get(v___x_3871_, 1);
v_isSharedCheck_3892_ = !lean_is_exclusive(v___x_3871_);
if (v_isSharedCheck_3892_ == 0)
{
v___x_3875_ = v___x_3871_;
v_isShared_3876_ = v_isSharedCheck_3892_;
goto v_resetjp_3874_;
}
else
{
lean_inc(v_a_3873_);
lean_inc(v_a_3872_);
lean_dec(v___x_3871_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3892_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3890_; 
v___x_3877_ = lean_mk_empty_array_with_capacity(v___x_3869_);
v___x_3878_ = lean_array_push(v___x_3877_, v_a_3862_);
v___x_3879_ = lean_array_push(v___x_3878_, v_a_3867_);
v___x_3880_ = lean_array_push(v___x_3879_, v_a_3872_);
v___x_3881_ = 0;
v___x_3882_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3882_, 0, v___x_3851_);
lean_ctor_set_uint8(v___x_3882_, 1, v___x_3881_);
lean_ctor_set_uint8(v___x_3882_, 2, v___x_3851_);
lean_ctor_set_uint8(v___x_3882_, 3, v___x_3881_);
lean_ctor_set_uint8(v___x_3882_, 4, v___x_3881_);
v___x_3883_ = l_Lean_Fmt_Layouts_infixOperator(v___x_3880_, v___x_3882_);
lean_dec_ref_known(v___x_3882_, 0);
v___x_3884_ = lean_mk_empty_array_with_capacity(v___x_3864_);
v___x_3885_ = lean_array_push(v___x_3884_, v_a_3857_);
v___x_3886_ = lean_array_push(v___x_3885_, v___x_3883_);
v___x_3887_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3887_, 0, v___x_3851_);
lean_ctor_set_uint8(v___x_3887_, 1, v___x_3881_);
lean_ctor_set_uint8(v___x_3887_, 2, v___x_3881_);
lean_ctor_set_uint8(v___x_3887_, 3, v___x_3881_);
v___x_3888_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3886_, v___x_3887_);
if (v_isShared_3876_ == 0)
{
lean_ctor_set(v___x_3875_, 0, v___x_3888_);
v___x_3890_ = v___x_3875_;
goto v_reusejp_3889_;
}
else
{
lean_object* v_reuseFailAlloc_3891_; 
v_reuseFailAlloc_3891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3891_, 0, v___x_3888_);
lean_ctor_set(v_reuseFailAlloc_3891_, 1, v_a_3873_);
v___x_3890_ = v_reuseFailAlloc_3891_;
goto v_reusejp_3889_;
}
v_reusejp_3889_:
{
return v___x_3890_;
}
}
}
else
{
lean_dec(v_a_3867_);
lean_dec(v_a_3862_);
lean_dec(v_a_3857_);
return v___x_3871_;
}
}
else
{
lean_dec(v_a_3862_);
lean_dec(v_a_3857_);
lean_dec(v_x_3847_);
return v___x_3866_;
}
}
else
{
lean_dec(v_a_3857_);
lean_dec(v_x_3847_);
return v___x_3861_;
}
}
else
{
lean_dec(v_x_3847_);
return v___x_3856_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimp___boxed(lean_object* v_x_3893_, lean_object* v_a_3894_, lean_object* v_a_3895_){
_start:
{
lean_object* v_res_3896_; 
v_res_3896_ = l_Lean_Fmt_fmtCheckSimp(v_x_3893_, v_a_3894_, v_a_3895_);
lean_dec_ref(v_a_3894_);
return v_res_3896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1(){
_start:
{
lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; 
v___x_3903_ = l_Lean_Fmt_fmtAttribute;
v___x_3904_ = ((lean_object*)(l_Lean_Fmt_fmtCheckSimp___closed__1));
v___x_3905_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___closed__1));
v___x_3906_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCheckSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3903_, v___x_3904_, v___x_3905_, v___x_3906_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___boxed(lean_object* v_a_3909_){
_start:
{
lean_object* v_res_3910_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1();
v_res_3910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3910_, 0, _res.v0);
}
return v_res_3910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimpFailure(lean_object* v_x_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_){
_start:
{
lean_object* v___x_3919_; uint8_t v___x_3920_; 
v___x_3919_ = ((lean_object*)(l_Lean_Fmt_fmtCheckSimpFailure___closed__1));
lean_inc(v_x_3916_);
v___x_3920_ = l_Lean_Syntax_isOfKind(v_x_3916_, v___x_3919_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3921_; lean_object* v___x_3922_; 
lean_dec(v_x_3916_);
v___x_3921_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3921_);
lean_ctor_set(v___x_3922_, 1, v_a_3918_);
return v___x_3922_;
}
else
{
lean_object* v___x_3923_; lean_object* v_tk_3924_; lean_object* v___x_3925_; 
v___x_3923_ = lean_unsigned_to_nat(0u);
v_tk_3924_ = l_Lean_Syntax_getArg(v_x_3916_, v___x_3923_);
v___x_3925_ = l_Lean_Fmt_fmt(v_tk_3924_, v_a_3917_, v_a_3918_);
if (lean_ptr_tag(v___x_3925_) == 0)
{
lean_object* v_a_3926_; lean_object* v_a_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; 
v_a_3926_ = lean_ctor_get(v___x_3925_, 0);
lean_inc(v_a_3926_);
v_a_3927_ = lean_ctor_get(v___x_3925_, 1);
lean_inc(v_a_3927_);
lean_dec_ref_known(v___x_3925_, 2);
v___x_3928_ = lean_unsigned_to_nat(1u);
v___x_3929_ = l_Lean_Syntax_getArg(v_x_3916_, v___x_3928_);
v___x_3930_ = l_Lean_Fmt_fmt(v___x_3929_, v_a_3917_, v_a_3927_);
if (lean_ptr_tag(v___x_3930_) == 0)
{
lean_object* v_a_3931_; lean_object* v_a_3932_; lean_object* v___x_3933_; lean_object* v_failTk_3934_; lean_object* v___x_3935_; 
v_a_3931_ = lean_ctor_get(v___x_3930_, 0);
lean_inc(v_a_3931_);
v_a_3932_ = lean_ctor_get(v___x_3930_, 1);
lean_inc(v_a_3932_);
lean_dec_ref_known(v___x_3930_, 2);
v___x_3933_ = lean_unsigned_to_nat(2u);
v_failTk_3934_ = l_Lean_Syntax_getArg(v_x_3916_, v___x_3933_);
lean_dec(v_x_3916_);
v___x_3935_ = l_Lean_Fmt_fmt(v_failTk_3934_, v_a_3917_, v_a_3932_);
if (lean_ptr_tag(v___x_3935_) == 0)
{
lean_object* v_a_3936_; lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3952_; 
v_a_3936_ = lean_ctor_get(v___x_3935_, 0);
v_a_3937_ = lean_ctor_get(v___x_3935_, 1);
v_isSharedCheck_3952_ = !lean_is_exclusive(v___x_3935_);
if (v_isSharedCheck_3952_ == 0)
{
v___x_3939_ = v___x_3935_;
v_isShared_3940_ = v_isSharedCheck_3952_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_inc(v_a_3936_);
lean_dec(v___x_3935_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3952_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
uint8_t v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; uint8_t v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3950_; 
v___x_3941_ = 1;
v___x_3942_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_3931_, v_a_3936_, v___x_3941_);
v___x_3943_ = lean_mk_empty_array_with_capacity(v___x_3933_);
v___x_3944_ = lean_array_push(v___x_3943_, v_a_3926_);
v___x_3945_ = lean_array_push(v___x_3944_, v___x_3942_);
v___x_3946_ = 0;
v___x_3947_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3947_, 0, v___x_3920_);
lean_ctor_set_uint8(v___x_3947_, 1, v___x_3946_);
lean_ctor_set_uint8(v___x_3947_, 2, v___x_3946_);
lean_ctor_set_uint8(v___x_3947_, 3, v___x_3946_);
v___x_3948_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3945_, v___x_3947_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 0, v___x_3948_);
v___x_3950_ = v___x_3939_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3951_; 
v_reuseFailAlloc_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3951_, 0, v___x_3948_);
lean_ctor_set(v_reuseFailAlloc_3951_, 1, v_a_3937_);
v___x_3950_ = v_reuseFailAlloc_3951_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
return v___x_3950_;
}
}
}
else
{
lean_dec(v_a_3931_);
lean_dec(v_a_3926_);
return v___x_3935_;
}
}
else
{
lean_dec(v_a_3926_);
lean_dec(v_x_3916_);
return v___x_3930_;
}
}
else
{
lean_dec(v_x_3916_);
return v___x_3925_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCheckSimpFailure___boxed(lean_object* v_x_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l_Lean_Fmt_fmtCheckSimpFailure(v_x_3953_, v_a_3954_, v_a_3955_);
lean_dec_ref(v_a_3954_);
return v_res_3956_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1(){
_start:
{
lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3963_ = l_Lean_Fmt_fmtAttribute;
v___x_3964_ = ((lean_object*)(l_Lean_Fmt_fmtCheckSimpFailure___closed__1));
v___x_3965_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___closed__1));
v___x_3966_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCheckSimpFailure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3963_, v___x_3964_, v___x_3965_, v___x_3966_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___boxed(lean_object* v_a_3969_){
_start:
{
lean_object* v_res_3970_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1();
v_res_3970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3970_, 0, _res.v0);
}
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsFilter(lean_object* v_x_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_){
_start:
{
lean_object* v___x_3986_; uint8_t v___x_3987_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v___y_3991_; lean_object* v___y_3992_; lean_object* v_action_x3f_4014_; lean_object* v___y_4015_; lean_object* v___y_4016_; 
v___x_3986_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsFilter___closed__1));
lean_inc(v_x_3983_);
v___x_3987_ = l_Lean_Syntax_isOfKind(v_x_3983_, v___x_3986_);
if (v___x_3987_ == 0)
{
lean_object* v___x_4032_; lean_object* v___x_4033_; 
lean_dec(v_x_3983_);
v___x_4032_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4033_, 0, v___x_4032_);
lean_ctor_set(v___x_4033_, 1, v_a_3985_);
return v___x_4033_;
}
else
{
lean_object* v___x_4034_; lean_object* v___x_4035_; uint8_t v___x_4036_; 
v___x_4034_ = lean_unsigned_to_nat(0u);
v___x_4035_ = l_Lean_Syntax_getArg(v_x_3983_, v___x_4034_);
v___x_4036_ = l_Lean_Syntax_isNone(v___x_4035_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; uint8_t v___x_4038_; 
v___x_4037_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4035_);
v___x_4038_ = l_Lean_Syntax_matchesNull(v___x_4035_, v___x_4037_);
if (v___x_4038_ == 0)
{
lean_object* v___x_4039_; lean_object* v___x_4040_; 
lean_dec(v___x_4035_);
lean_dec(v_x_3983_);
v___x_4039_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
lean_ctor_set(v___x_4040_, 1, v_a_3985_);
return v___x_4040_;
}
else
{
lean_object* v_action_x3f_4041_; lean_object* v___x_4042_; uint8_t v___x_4043_; 
v_action_x3f_4041_ = l_Lean_Syntax_getArg(v___x_4035_, v___x_4034_);
lean_dec(v___x_4035_);
v___x_4042_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsFilter___closed__5));
lean_inc(v_action_x3f_4041_);
v___x_4043_ = l_Lean_Syntax_isOfKind(v_action_x3f_4041_, v___x_4042_);
if (v___x_4043_ == 0)
{
lean_object* v___x_4044_; lean_object* v___x_4045_; 
lean_dec(v_action_x3f_4041_);
lean_dec(v_x_3983_);
v___x_4044_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4045_, 0, v___x_4044_);
lean_ctor_set(v___x_4045_, 1, v_a_3985_);
return v___x_4045_;
}
else
{
lean_object* v___x_4046_; 
v___x_4046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4046_, 0, v_action_x3f_4041_);
v_action_x3f_4014_ = v___x_4046_;
v___y_4015_ = v_a_3984_;
v___y_4016_ = v_a_3985_;
goto v___jp_4013_;
}
}
}
else
{
lean_object* v___x_4047_; 
lean_dec(v___x_4035_);
v___x_4047_ = lean_box(0);
v_action_x3f_4014_ = v___x_4047_;
v___y_4015_ = v_a_3984_;
v___y_4016_ = v_a_3985_;
goto v___jp_4013_;
}
}
v___jp_3988_:
{
lean_object* v___x_3993_; 
v___x_3993_ = l_Lean_Fmt_fmt_x3f(v___y_3992_, v___y_3991_, v___y_3989_);
if (lean_ptr_tag(v___x_3993_) == 0)
{
lean_object* v_a_3994_; lean_object* v_a_3995_; lean_object* v___x_3996_; 
v_a_3994_ = lean_ctor_get(v___x_3993_, 0);
lean_inc(v_a_3994_);
v_a_3995_ = lean_ctor_get(v___x_3993_, 1);
lean_inc(v_a_3995_);
lean_dec_ref_known(v___x_3993_, 2);
v___x_3996_ = l_Lean_Fmt_fmt(v___y_3990_, v___y_3991_, v_a_3995_);
if (lean_ptr_tag(v___x_3996_) == 0)
{
lean_object* v_a_3997_; lean_object* v_a_3998_; lean_object* v___x_4000_; uint8_t v_isShared_4001_; uint8_t v_isSharedCheck_4012_; 
v_a_3997_ = lean_ctor_get(v___x_3996_, 0);
v_a_3998_ = lean_ctor_get(v___x_3996_, 1);
v_isSharedCheck_4012_ = !lean_is_exclusive(v___x_3996_);
if (v_isSharedCheck_4012_ == 0)
{
v___x_4000_ = v___x_3996_;
v_isShared_4001_ = v_isSharedCheck_4012_;
goto v_resetjp_3999_;
}
else
{
lean_inc(v_a_3998_);
lean_inc(v_a_3997_);
lean_dec(v___x_3996_);
v___x_4000_ = lean_box(0);
v_isShared_4001_ = v_isSharedCheck_4012_;
goto v_resetjp_3999_;
}
v_resetjp_3999_:
{
lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4010_; 
v___x_4002_ = lean_unsigned_to_nat(2u);
v___x_4003_ = lean_mk_empty_array_with_capacity(v___x_4002_);
v___x_4004_ = lean_array_push(v___x_4003_, v_a_3994_);
v___x_4005_ = lean_array_push(v___x_4004_, v_a_3997_);
v___x_4006_ = 0;
v___x_4007_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4007_, 0, v___x_3987_);
lean_ctor_set_uint8(v___x_4007_, 1, v___x_4006_);
lean_ctor_set_uint8(v___x_4007_, 2, v___x_4006_);
lean_ctor_set_uint8(v___x_4007_, 3, v___x_4006_);
v___x_4008_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4005_, v___x_4007_);
if (v_isShared_4001_ == 0)
{
lean_ctor_set(v___x_4000_, 0, v___x_4008_);
v___x_4010_ = v___x_4000_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4011_; 
v_reuseFailAlloc_4011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4011_, 0, v___x_4008_);
lean_ctor_set(v_reuseFailAlloc_4011_, 1, v_a_3998_);
v___x_4010_ = v_reuseFailAlloc_4011_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
return v___x_4010_;
}
}
}
else
{
lean_dec(v_a_3994_);
return v___x_3996_;
}
}
else
{
lean_dec(v___y_3990_);
return v___x_3993_;
}
}
v___jp_4013_:
{
lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; uint8_t v___x_4020_; 
v___x_4017_ = lean_unsigned_to_nat(1u);
v___x_4018_ = l_Lean_Syntax_getArg(v_x_3983_, v___x_4017_);
lean_dec(v_x_3983_);
v___x_4019_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsFilter___closed__3));
lean_inc(v___x_4018_);
v___x_4020_ = l_Lean_Syntax_isOfKind(v___x_4018_, v___x_4019_);
if (v___x_4020_ == 0)
{
lean_object* v___x_4021_; lean_object* v___x_4022_; 
lean_dec(v___x_4018_);
lean_dec(v_action_x3f_4014_);
v___x_4021_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4022_, 0, v___x_4021_);
lean_ctor_set(v___x_4022_, 1, v___y_4016_);
return v___x_4022_;
}
else
{
if (!lean_is_scalar(v_action_x3f_4014_))
{
lean_object* v_val_4024_; lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4031_; 
v_val_4024_ = lean_ctor_get(v_action_x3f_4014_, 0);
v_isSharedCheck_4031_ = !lean_is_exclusive(v_action_x3f_4014_);
if (v_isSharedCheck_4031_ == 0)
{
v___x_4026_ = v_action_x3f_4014_;
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
else
{
lean_inc(v_val_4024_);
lean_dec(v_action_x3f_4014_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v___x_4029_; 
if (v_isShared_4027_ == 0)
{
v___x_4029_ = v___x_4026_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4030_; 
v_reuseFailAlloc_4030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4030_, 0, v_val_4024_);
v___x_4029_ = v_reuseFailAlloc_4030_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
v___y_3989_ = v___y_4016_;
v___y_3990_ = v___x_4018_;
v___y_3991_ = v___y_4015_;
v___y_3992_ = v___x_4029_;
goto v___jp_3988_;
}
}
}
else
{
lean_object* v___x_4023_; 
v___x_4023_ = lean_box(0);
v___y_3989_ = v___y_4016_;
v___y_3990_ = v___x_4018_;
v___y_3991_ = v___y_4015_;
v___y_3992_ = v___x_4023_;
goto v___jp_3988_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsFilter___boxed(lean_object* v_x_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_){
_start:
{
lean_object* v_res_4051_; 
v_res_4051_ = l_Lean_Fmt_fmtGuardMsgsFilter(v_x_4048_, v_a_4049_, v_a_4050_);
lean_dec_ref(v_a_4049_);
return v_res_4051_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1(){
_start:
{
lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4058_ = l_Lean_Fmt_fmtAttribute;
v___x_4059_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsFilter___closed__1));
v___x_4060_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___closed__1));
v___x_4061_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsFilter___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4058_, v___x_4059_, v___x_4060_, v___x_4061_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___boxed(lean_object* v_a_4064_){
_start:
{
lean_object* v_res_4065_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1();
v_res_4065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4065_, 0, _res.v0);
}
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace(lean_object* v_x_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_){
_start:
{
lean_object* v___x_4077_; uint8_t v___x_4078_; 
v___x_4077_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1));
lean_inc(v_x_4074_);
v___x_4078_ = l_Lean_Syntax_isOfKind(v_x_4074_, v___x_4077_);
if (v___x_4078_ == 0)
{
lean_object* v___x_4079_; lean_object* v___x_4080_; 
lean_dec(v_x_4074_);
v___x_4079_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4080_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4079_);
lean_ctor_set(v___x_4080_, 1, v_a_4076_);
return v___x_4080_;
}
else
{
lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; uint8_t v___x_4084_; 
v___x_4081_ = lean_unsigned_to_nat(2u);
v___x_4082_ = l_Lean_Syntax_getArg(v_x_4074_, v___x_4081_);
v___x_4083_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__3));
lean_inc(v___x_4082_);
v___x_4084_ = l_Lean_Syntax_isOfKind(v___x_4082_, v___x_4083_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; lean_object* v___x_4086_; 
lean_dec(v___x_4082_);
lean_dec(v_x_4074_);
v___x_4085_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4086_, 0, v___x_4085_);
lean_ctor_set(v___x_4086_, 1, v_a_4076_);
return v___x_4086_;
}
else
{
lean_object* v___x_4087_; lean_object* v_tk_4088_; lean_object* v___x_4089_; 
v___x_4087_ = lean_unsigned_to_nat(0u);
v_tk_4088_ = l_Lean_Syntax_getArg(v_x_4074_, v___x_4087_);
v___x_4089_ = l_Lean_Fmt_fmt(v_tk_4088_, v_a_4075_, v_a_4076_);
if (lean_ptr_tag(v___x_4089_) == 0)
{
lean_object* v_a_4090_; lean_object* v_a_4091_; lean_object* v___x_4092_; lean_object* v_colonEqTk_4093_; lean_object* v___x_4094_; 
v_a_4090_ = lean_ctor_get(v___x_4089_, 0);
lean_inc(v_a_4090_);
v_a_4091_ = lean_ctor_get(v___x_4089_, 1);
lean_inc(v_a_4091_);
lean_dec_ref_known(v___x_4089_, 2);
v___x_4092_ = lean_unsigned_to_nat(1u);
v_colonEqTk_4093_ = l_Lean_Syntax_getArg(v_x_4074_, v___x_4092_);
lean_dec(v_x_4074_);
v___x_4094_ = l_Lean_Fmt_fmt(v_colonEqTk_4093_, v_a_4075_, v_a_4091_);
if (lean_ptr_tag(v___x_4094_) == 0)
{
lean_object* v_a_4095_; lean_object* v_a_4096_; lean_object* v___x_4097_; 
v_a_4095_ = lean_ctor_get(v___x_4094_, 0);
lean_inc(v_a_4095_);
v_a_4096_ = lean_ctor_get(v___x_4094_, 1);
lean_inc(v_a_4096_);
lean_dec_ref_known(v___x_4094_, 2);
v___x_4097_ = l_Lean_Fmt_fmt(v___x_4082_, v_a_4075_, v_a_4096_);
if (lean_ptr_tag(v___x_4097_) == 0)
{
lean_object* v_a_4098_; lean_object* v_a_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4108_; 
v_a_4098_ = lean_ctor_get(v___x_4097_, 0);
v_a_4099_ = lean_ctor_get(v___x_4097_, 1);
v_isSharedCheck_4108_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4108_ == 0)
{
v___x_4101_ = v___x_4097_;
v_isShared_4102_ = v_isSharedCheck_4108_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_a_4099_);
lean_inc(v_a_4098_);
lean_dec(v___x_4097_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4108_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
uint8_t v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4106_; 
v___x_4103_ = 0;
v___x_4104_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_4090_, v_a_4095_, v_a_4098_, v___x_4103_);
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 0, v___x_4104_);
v___x_4106_ = v___x_4101_;
goto v_reusejp_4105_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v___x_4104_);
lean_ctor_set(v_reuseFailAlloc_4107_, 1, v_a_4099_);
v___x_4106_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4105_;
}
v_reusejp_4105_:
{
return v___x_4106_;
}
}
}
else
{
lean_dec(v_a_4095_);
lean_dec(v_a_4090_);
return v___x_4097_;
}
}
else
{
lean_dec(v_a_4090_);
lean_dec(v___x_4082_);
return v___x_4094_;
}
}
else
{
lean_dec(v___x_4082_);
lean_dec(v_x_4074_);
return v___x_4089_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsWhitespace___boxed(lean_object* v_x_4109_, lean_object* v_a_4110_, lean_object* v_a_4111_){
_start:
{
lean_object* v_res_4112_; 
v_res_4112_ = l_Lean_Fmt_fmtGuardMsgsWhitespace(v_x_4109_, v_a_4110_, v_a_4111_);
lean_dec_ref(v_a_4110_);
return v_res_4112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1(){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; 
v___x_4119_ = l_Lean_Fmt_fmtAttribute;
v___x_4120_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsWhitespace___closed__1));
v___x_4121_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___closed__1));
v___x_4122_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsWhitespace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4119_, v___x_4120_, v___x_4121_, v___x_4122_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___boxed(lean_object* v_a_4125_){
_start:
{
lean_object* v_res_4126_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1();
v_res_4126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4126_, 0, _res.v0);
}
return v_res_4126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering(lean_object* v_x_4135_, lean_object* v_a_4136_, lean_object* v_a_4137_){
_start:
{
lean_object* v___x_4138_; uint8_t v___x_4139_; 
v___x_4138_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1));
lean_inc(v_x_4135_);
v___x_4139_ = l_Lean_Syntax_isOfKind(v_x_4135_, v___x_4138_);
if (v___x_4139_ == 0)
{
lean_object* v___x_4140_; lean_object* v___x_4141_; 
lean_dec(v_x_4135_);
v___x_4140_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4141_, 0, v___x_4140_);
lean_ctor_set(v___x_4141_, 1, v_a_4137_);
return v___x_4141_;
}
else
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; uint8_t v___x_4145_; 
v___x_4142_ = lean_unsigned_to_nat(2u);
v___x_4143_ = l_Lean_Syntax_getArg(v_x_4135_, v___x_4142_);
v___x_4144_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsOrdering___closed__3));
lean_inc(v___x_4143_);
v___x_4145_ = l_Lean_Syntax_isOfKind(v___x_4143_, v___x_4144_);
if (v___x_4145_ == 0)
{
lean_object* v___x_4146_; lean_object* v___x_4147_; 
lean_dec(v___x_4143_);
lean_dec(v_x_4135_);
v___x_4146_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4146_);
lean_ctor_set(v___x_4147_, 1, v_a_4137_);
return v___x_4147_;
}
else
{
lean_object* v___x_4148_; lean_object* v_tk_4149_; lean_object* v___x_4150_; 
v___x_4148_ = lean_unsigned_to_nat(0u);
v_tk_4149_ = l_Lean_Syntax_getArg(v_x_4135_, v___x_4148_);
v___x_4150_ = l_Lean_Fmt_fmt(v_tk_4149_, v_a_4136_, v_a_4137_);
if (lean_ptr_tag(v___x_4150_) == 0)
{
lean_object* v_a_4151_; lean_object* v_a_4152_; lean_object* v___x_4153_; lean_object* v_colonEqTk_4154_; lean_object* v___x_4155_; 
v_a_4151_ = lean_ctor_get(v___x_4150_, 0);
lean_inc(v_a_4151_);
v_a_4152_ = lean_ctor_get(v___x_4150_, 1);
lean_inc(v_a_4152_);
lean_dec_ref_known(v___x_4150_, 2);
v___x_4153_ = lean_unsigned_to_nat(1u);
v_colonEqTk_4154_ = l_Lean_Syntax_getArg(v_x_4135_, v___x_4153_);
lean_dec(v_x_4135_);
v___x_4155_ = l_Lean_Fmt_fmt(v_colonEqTk_4154_, v_a_4136_, v_a_4152_);
if (lean_ptr_tag(v___x_4155_) == 0)
{
lean_object* v_a_4156_; lean_object* v_a_4157_; lean_object* v___x_4158_; 
v_a_4156_ = lean_ctor_get(v___x_4155_, 0);
lean_inc(v_a_4156_);
v_a_4157_ = lean_ctor_get(v___x_4155_, 1);
lean_inc(v_a_4157_);
lean_dec_ref_known(v___x_4155_, 2);
v___x_4158_ = l_Lean_Fmt_fmt(v___x_4143_, v_a_4136_, v_a_4157_);
if (lean_ptr_tag(v___x_4158_) == 0)
{
lean_object* v_a_4159_; lean_object* v_a_4160_; lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4169_; 
v_a_4159_ = lean_ctor_get(v___x_4158_, 0);
v_a_4160_ = lean_ctor_get(v___x_4158_, 1);
v_isSharedCheck_4169_ = !lean_is_exclusive(v___x_4158_);
if (v_isSharedCheck_4169_ == 0)
{
v___x_4162_ = v___x_4158_;
v_isShared_4163_ = v_isSharedCheck_4169_;
goto v_resetjp_4161_;
}
else
{
lean_inc(v_a_4160_);
lean_inc(v_a_4159_);
lean_dec(v___x_4158_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4169_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
uint8_t v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4167_; 
v___x_4164_ = 0;
v___x_4165_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_4151_, v_a_4156_, v_a_4159_, v___x_4164_);
if (v_isShared_4163_ == 0)
{
lean_ctor_set(v___x_4162_, 0, v___x_4165_);
v___x_4167_ = v___x_4162_;
goto v_reusejp_4166_;
}
else
{
lean_object* v_reuseFailAlloc_4168_; 
v_reuseFailAlloc_4168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4168_, 0, v___x_4165_);
lean_ctor_set(v_reuseFailAlloc_4168_, 1, v_a_4160_);
v___x_4167_ = v_reuseFailAlloc_4168_;
goto v_reusejp_4166_;
}
v_reusejp_4166_:
{
return v___x_4167_;
}
}
}
else
{
lean_dec(v_a_4156_);
lean_dec(v_a_4151_);
return v___x_4158_;
}
}
else
{
lean_dec(v_a_4151_);
lean_dec(v___x_4143_);
return v___x_4155_;
}
}
else
{
lean_dec(v___x_4143_);
lean_dec(v_x_4135_);
return v___x_4150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsOrdering___boxed(lean_object* v_x_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_){
_start:
{
lean_object* v_res_4173_; 
v_res_4173_ = l_Lean_Fmt_fmtGuardMsgsOrdering(v_x_4170_, v_a_4171_, v_a_4172_);
lean_dec_ref(v_a_4171_);
return v_res_4173_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1(){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4180_ = l_Lean_Fmt_fmtAttribute;
v___x_4181_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsOrdering___closed__1));
v___x_4182_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___closed__1));
v___x_4183_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsOrdering___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4180_, v___x_4181_, v___x_4182_, v___x_4183_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___boxed(lean_object* v_a_4186_){
_start:
{
lean_object* v_res_4187_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1();
v_res_4187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4187_, 0, _res.v0);
}
return v_res_4187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsPositions(lean_object* v_x_4196_, lean_object* v_a_4197_, lean_object* v_a_4198_){
_start:
{
lean_object* v___x_4199_; uint8_t v___x_4200_; 
v___x_4199_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsPositions___closed__1));
lean_inc(v_x_4196_);
v___x_4200_ = l_Lean_Syntax_isOfKind(v_x_4196_, v___x_4199_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4201_; lean_object* v___x_4202_; 
lean_dec(v_x_4196_);
v___x_4201_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4202_, 0, v___x_4201_);
lean_ctor_set(v___x_4202_, 1, v_a_4198_);
return v___x_4202_;
}
else
{
lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; uint8_t v___x_4206_; 
v___x_4203_ = lean_unsigned_to_nat(2u);
v___x_4204_ = l_Lean_Syntax_getArg(v_x_4196_, v___x_4203_);
v___x_4205_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsPositions___closed__3));
lean_inc(v___x_4204_);
v___x_4206_ = l_Lean_Syntax_isOfKind(v___x_4204_, v___x_4205_);
if (v___x_4206_ == 0)
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
lean_dec(v___x_4204_);
lean_dec(v_x_4196_);
v___x_4207_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4208_, 0, v___x_4207_);
lean_ctor_set(v___x_4208_, 1, v_a_4198_);
return v___x_4208_;
}
else
{
lean_object* v___x_4209_; lean_object* v_tk_4210_; lean_object* v___x_4211_; 
v___x_4209_ = lean_unsigned_to_nat(0u);
v_tk_4210_ = l_Lean_Syntax_getArg(v_x_4196_, v___x_4209_);
v___x_4211_ = l_Lean_Fmt_fmt(v_tk_4210_, v_a_4197_, v_a_4198_);
if (lean_ptr_tag(v___x_4211_) == 0)
{
lean_object* v_a_4212_; lean_object* v_a_4213_; lean_object* v___x_4214_; lean_object* v_colonEqTk_4215_; lean_object* v___x_4216_; 
v_a_4212_ = lean_ctor_get(v___x_4211_, 0);
lean_inc(v_a_4212_);
v_a_4213_ = lean_ctor_get(v___x_4211_, 1);
lean_inc(v_a_4213_);
lean_dec_ref_known(v___x_4211_, 2);
v___x_4214_ = lean_unsigned_to_nat(1u);
v_colonEqTk_4215_ = l_Lean_Syntax_getArg(v_x_4196_, v___x_4214_);
lean_dec(v_x_4196_);
v___x_4216_ = l_Lean_Fmt_fmt(v_colonEqTk_4215_, v_a_4197_, v_a_4213_);
if (lean_ptr_tag(v___x_4216_) == 0)
{
lean_object* v_a_4217_; lean_object* v_a_4218_; lean_object* v___x_4219_; 
v_a_4217_ = lean_ctor_get(v___x_4216_, 0);
lean_inc(v_a_4217_);
v_a_4218_ = lean_ctor_get(v___x_4216_, 1);
lean_inc(v_a_4218_);
lean_dec_ref_known(v___x_4216_, 2);
v___x_4219_ = l_Lean_Fmt_fmt(v___x_4204_, v_a_4197_, v_a_4218_);
if (lean_ptr_tag(v___x_4219_) == 0)
{
lean_object* v_a_4220_; lean_object* v_a_4221_; lean_object* v___x_4223_; uint8_t v_isShared_4224_; uint8_t v_isSharedCheck_4230_; 
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
v_a_4221_ = lean_ctor_get(v___x_4219_, 1);
v_isSharedCheck_4230_ = !lean_is_exclusive(v___x_4219_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4223_ = v___x_4219_;
v_isShared_4224_ = v_isSharedCheck_4230_;
goto v_resetjp_4222_;
}
else
{
lean_inc(v_a_4221_);
lean_inc(v_a_4220_);
lean_dec(v___x_4219_);
v___x_4223_ = lean_box(0);
v_isShared_4224_ = v_isSharedCheck_4230_;
goto v_resetjp_4222_;
}
v_resetjp_4222_:
{
uint8_t v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4228_; 
v___x_4225_ = 0;
v___x_4226_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_4212_, v_a_4217_, v_a_4220_, v___x_4225_);
if (v_isShared_4224_ == 0)
{
lean_ctor_set(v___x_4223_, 0, v___x_4226_);
v___x_4228_ = v___x_4223_;
goto v_reusejp_4227_;
}
else
{
lean_object* v_reuseFailAlloc_4229_; 
v_reuseFailAlloc_4229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4229_, 0, v___x_4226_);
lean_ctor_set(v_reuseFailAlloc_4229_, 1, v_a_4221_);
v___x_4228_ = v_reuseFailAlloc_4229_;
goto v_reusejp_4227_;
}
v_reusejp_4227_:
{
return v___x_4228_;
}
}
}
else
{
lean_dec(v_a_4217_);
lean_dec(v_a_4212_);
return v___x_4219_;
}
}
else
{
lean_dec(v_a_4212_);
lean_dec(v___x_4204_);
return v___x_4216_;
}
}
else
{
lean_dec(v___x_4204_);
lean_dec(v_x_4196_);
return v___x_4211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsPositions___boxed(lean_object* v_x_4231_, lean_object* v_a_4232_, lean_object* v_a_4233_){
_start:
{
lean_object* v_res_4234_; 
v_res_4234_ = l_Lean_Fmt_fmtGuardMsgsPositions(v_x_4231_, v_a_4232_, v_a_4233_);
lean_dec_ref(v_a_4232_);
return v_res_4234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1(){
_start:
{
lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
v___x_4241_ = l_Lean_Fmt_fmtAttribute;
v___x_4242_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsPositions___closed__1));
v___x_4243_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___closed__1));
v___x_4244_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsPositions___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4241_, v___x_4242_, v___x_4243_, v___x_4244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___boxed(lean_object* v_a_4247_){
_start:
{
lean_object* v_res_4248_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1();
v_res_4248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4248_, 0, _res.v0);
}
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring(lean_object* v_x_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_){
_start:
{
lean_object* v___x_4256_; uint8_t v___x_4257_; 
v___x_4256_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1));
lean_inc(v_x_4253_);
v___x_4257_ = l_Lean_Syntax_isOfKind(v_x_4253_, v___x_4256_);
if (v___x_4257_ == 0)
{
lean_object* v___x_4258_; lean_object* v___x_4259_; 
lean_dec(v_x_4253_);
v___x_4258_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4258_);
lean_ctor_set(v___x_4259_, 1, v_a_4255_);
return v___x_4259_;
}
else
{
lean_object* v___x_4260_; lean_object* v_tk_4261_; lean_object* v___x_4262_; 
v___x_4260_ = lean_unsigned_to_nat(0u);
v_tk_4261_ = l_Lean_Syntax_getArg(v_x_4253_, v___x_4260_);
v___x_4262_ = l_Lean_Fmt_fmt(v_tk_4261_, v_a_4254_, v_a_4255_);
if (lean_ptr_tag(v___x_4262_) == 0)
{
lean_object* v_a_4263_; lean_object* v_a_4264_; lean_object* v___x_4265_; lean_object* v_colonEqTk_4266_; lean_object* v___x_4267_; 
v_a_4263_ = lean_ctor_get(v___x_4262_, 0);
lean_inc(v_a_4263_);
v_a_4264_ = lean_ctor_get(v___x_4262_, 1);
lean_inc(v_a_4264_);
lean_dec_ref_known(v___x_4262_, 2);
v___x_4265_ = lean_unsigned_to_nat(1u);
v_colonEqTk_4266_ = l_Lean_Syntax_getArg(v_x_4253_, v___x_4265_);
v___x_4267_ = l_Lean_Fmt_fmt(v_colonEqTk_4266_, v_a_4254_, v_a_4264_);
if (lean_ptr_tag(v___x_4267_) == 0)
{
lean_object* v_a_4268_; lean_object* v_a_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; 
v_a_4268_ = lean_ctor_get(v___x_4267_, 0);
lean_inc(v_a_4268_);
v_a_4269_ = lean_ctor_get(v___x_4267_, 1);
lean_inc(v_a_4269_);
lean_dec_ref_known(v___x_4267_, 2);
v___x_4270_ = lean_unsigned_to_nat(2u);
v___x_4271_ = l_Lean_Syntax_getArg(v_x_4253_, v___x_4270_);
lean_dec(v_x_4253_);
v___x_4272_ = l_Lean_Fmt_fmt(v___x_4271_, v_a_4254_, v_a_4269_);
if (lean_ptr_tag(v___x_4272_) == 0)
{
lean_object* v_a_4273_; lean_object* v_a_4274_; lean_object* v___x_4276_; uint8_t v_isShared_4277_; uint8_t v_isSharedCheck_4283_; 
v_a_4273_ = lean_ctor_get(v___x_4272_, 0);
v_a_4274_ = lean_ctor_get(v___x_4272_, 1);
v_isSharedCheck_4283_ = !lean_is_exclusive(v___x_4272_);
if (v_isSharedCheck_4283_ == 0)
{
v___x_4276_ = v___x_4272_;
v_isShared_4277_ = v_isSharedCheck_4283_;
goto v_resetjp_4275_;
}
else
{
lean_inc(v_a_4274_);
lean_inc(v_a_4273_);
lean_dec(v___x_4272_);
v___x_4276_ = lean_box(0);
v_isShared_4277_ = v_isSharedCheck_4283_;
goto v_resetjp_4275_;
}
v_resetjp_4275_:
{
uint8_t v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4281_; 
v___x_4278_ = 0;
v___x_4279_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_4263_, v_a_4268_, v_a_4273_, v___x_4278_);
if (v_isShared_4277_ == 0)
{
lean_ctor_set(v___x_4276_, 0, v___x_4279_);
v___x_4281_ = v___x_4276_;
goto v_reusejp_4280_;
}
else
{
lean_object* v_reuseFailAlloc_4282_; 
v_reuseFailAlloc_4282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4282_, 0, v___x_4279_);
lean_ctor_set(v_reuseFailAlloc_4282_, 1, v_a_4274_);
v___x_4281_ = v_reuseFailAlloc_4282_;
goto v_reusejp_4280_;
}
v_reusejp_4280_:
{
return v___x_4281_;
}
}
}
else
{
lean_dec(v_a_4268_);
lean_dec(v_a_4263_);
return v___x_4272_;
}
}
else
{
lean_dec(v_a_4263_);
lean_dec(v_x_4253_);
return v___x_4267_;
}
}
else
{
lean_dec(v_x_4253_);
return v___x_4262_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSubstring___boxed(lean_object* v_x_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Lean_Fmt_fmtGuardMsgsSubstring(v_x_4284_, v_a_4285_, v_a_4286_);
lean_dec_ref(v_a_4285_);
return v_res_4287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1(){
_start:
{
lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; 
v___x_4294_ = l_Lean_Fmt_fmtAttribute;
v___x_4295_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSubstring___closed__1));
v___x_4296_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___closed__1));
v___x_4297_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsSubstring___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4294_, v___x_4295_, v___x_4296_, v___x_4297_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___boxed(lean_object* v_a_4300_){
_start:
{
lean_object* v_res_4301_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1();
v_res_4301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4301_, 0, _res.v0);
}
return v_res_4301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpecElt(lean_object* v_stx_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = lean_unsigned_to_nat(0u);
v___x_4306_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_4302_, v___x_4305_, v_a_4304_);
if (lean_ptr_tag(v___x_4306_) == 0)
{
lean_object* v_a_4307_; lean_object* v_a_4308_; lean_object* v___x_4309_; 
v_a_4307_ = lean_ctor_get(v___x_4306_, 0);
lean_inc(v_a_4307_);
v_a_4308_ = lean_ctor_get(v___x_4306_, 1);
lean_inc(v_a_4308_);
lean_dec_ref_known(v___x_4306_, 2);
v___x_4309_ = l_Lean_Fmt_fmt(v_a_4307_, v_a_4303_, v_a_4308_);
return v___x_4309_;
}
else
{
lean_object* v_a_4310_; lean_object* v_a_4311_; lean_object* v___x_4313_; uint8_t v_isShared_4314_; uint8_t v_isSharedCheck_4318_; 
v_a_4310_ = lean_ctor_get(v___x_4306_, 0);
v_a_4311_ = lean_ctor_get(v___x_4306_, 1);
v_isSharedCheck_4318_ = !lean_is_exclusive(v___x_4306_);
if (v_isSharedCheck_4318_ == 0)
{
v___x_4313_ = v___x_4306_;
v_isShared_4314_ = v_isSharedCheck_4318_;
goto v_resetjp_4312_;
}
else
{
lean_inc(v_a_4311_);
lean_inc(v_a_4310_);
lean_dec(v___x_4306_);
v___x_4313_ = lean_box(0);
v_isShared_4314_ = v_isSharedCheck_4318_;
goto v_resetjp_4312_;
}
v_resetjp_4312_:
{
lean_object* v___x_4316_; 
if (v_isShared_4314_ == 0)
{
v___x_4316_ = v___x_4313_;
goto v_reusejp_4315_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4317_, 0, v_a_4310_);
lean_ctor_set(v_reuseFailAlloc_4317_, 1, v_a_4311_);
v___x_4316_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4315_;
}
v_reusejp_4315_:
{
return v___x_4316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpecElt___boxed(lean_object* v_stx_4319_, lean_object* v_a_4320_, lean_object* v_a_4321_){
_start:
{
lean_object* v_res_4322_; 
v_res_4322_ = l_Lean_Fmt_fmtGuardMsgsSpecElt(v_stx_4319_, v_a_4320_, v_a_4321_);
lean_dec_ref(v_a_4320_);
lean_dec(v_stx_4319_);
return v_res_4322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1(){
_start:
{
lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; 
v___x_4333_ = l_Lean_Fmt_fmtAttribute;
v___x_4334_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__1));
v___x_4335_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___closed__3));
v___x_4336_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsSpecElt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4333_, v___x_4334_, v___x_4335_, v___x_4336_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___boxed(lean_object* v_a_4339_){
_start:
{
lean_object* v_res_4340_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1();
v_res_4340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4340_, 0, _res.v0);
}
return v_res_4340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpec(lean_object* v_x_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_){
_start:
{
lean_object* v___x_4349_; uint8_t v___x_4350_; 
v___x_4349_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSpec___closed__1));
lean_inc(v_x_4346_);
v___x_4350_ = l_Lean_Syntax_isOfKind(v_x_4346_, v___x_4349_);
if (v___x_4350_ == 0)
{
lean_object* v___x_4351_; lean_object* v___x_4352_; 
lean_dec(v_x_4346_);
v___x_4351_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4352_, 0, v___x_4351_);
lean_ctor_set(v___x_4352_, 1, v_a_4348_);
return v___x_4352_;
}
else
{
lean_object* v___x_4353_; lean_object* v_lbTk_4354_; lean_object* v___x_4355_; 
v___x_4353_ = lean_unsigned_to_nat(0u);
v_lbTk_4354_ = l_Lean_Syntax_getArg(v_x_4346_, v___x_4353_);
v___x_4355_ = l_Lean_Fmt_fmt(v_lbTk_4354_, v_a_4347_, v_a_4348_);
if (lean_ptr_tag(v___x_4355_) == 0)
{
lean_object* v_a_4356_; lean_object* v_a_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v_elts_4360_; lean_object* v___x_4361_; 
v_a_4356_ = lean_ctor_get(v___x_4355_, 0);
lean_inc(v_a_4356_);
v_a_4357_ = lean_ctor_get(v___x_4355_, 1);
lean_inc(v_a_4357_);
lean_dec_ref_known(v___x_4355_, 2);
v___x_4358_ = lean_unsigned_to_nat(1u);
v___x_4359_ = l_Lean_Syntax_getArg(v_x_4346_, v___x_4358_);
v_elts_4360_ = l_Lean_Syntax_getArgs(v___x_4359_);
lean_dec(v___x_4359_);
v___x_4361_ = l_Lean_Fmt_fmtTSepArray___redArg(v_elts_4360_, v_a_4347_, v_a_4357_);
if (lean_ptr_tag(v___x_4361_) == 0)
{
lean_object* v_a_4362_; lean_object* v_a_4363_; lean_object* v___x_4364_; lean_object* v_rbTk_4365_; lean_object* v___x_4366_; 
v_a_4362_ = lean_ctor_get(v___x_4361_, 0);
lean_inc(v_a_4362_);
v_a_4363_ = lean_ctor_get(v___x_4361_, 1);
lean_inc(v_a_4363_);
lean_dec_ref_known(v___x_4361_, 2);
v___x_4364_ = lean_unsigned_to_nat(2u);
v_rbTk_4365_ = l_Lean_Syntax_getArg(v_x_4346_, v___x_4364_);
lean_dec(v_x_4346_);
v___x_4366_ = l_Lean_Fmt_fmt(v_rbTk_4365_, v_a_4347_, v_a_4363_);
if (lean_ptr_tag(v___x_4366_) == 0)
{
lean_object* v_a_4367_; lean_object* v_a_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4379_; 
v_a_4367_ = lean_ctor_get(v___x_4366_, 0);
v_a_4368_ = lean_ctor_get(v___x_4366_, 1);
v_isSharedCheck_4379_ = !lean_is_exclusive(v___x_4366_);
if (v_isSharedCheck_4379_ == 0)
{
v___x_4370_ = v___x_4366_;
v_isShared_4371_ = v_isSharedCheck_4379_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_a_4368_);
lean_inc(v_a_4367_);
lean_dec(v___x_4366_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4379_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
lean_object* v___x_4372_; uint8_t v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4377_; 
v___x_4372_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSpec___closed__2));
v___x_4373_ = 0;
v___x_4374_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4374_, 0, v___x_4373_);
lean_ctor_set_uint8(v___x_4374_, 1, v___x_4350_);
v___x_4375_ = l_Lean_Fmt_Layouts_collection(v___x_4372_, v_a_4356_, v_a_4362_, v_a_4367_, v___x_4374_);
lean_dec(v_a_4362_);
if (v_isShared_4371_ == 0)
{
lean_ctor_set(v___x_4370_, 0, v___x_4375_);
v___x_4377_ = v___x_4370_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v___x_4375_);
lean_ctor_set(v_reuseFailAlloc_4378_, 1, v_a_4368_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
else
{
lean_dec(v_a_4362_);
lean_dec(v_a_4356_);
return v___x_4366_;
}
}
else
{
lean_object* v_a_4380_; lean_object* v_a_4381_; lean_object* v___x_4383_; uint8_t v_isShared_4384_; uint8_t v_isSharedCheck_4388_; 
lean_dec(v_a_4356_);
lean_dec(v_x_4346_);
v_a_4380_ = lean_ctor_get(v___x_4361_, 0);
v_a_4381_ = lean_ctor_get(v___x_4361_, 1);
v_isSharedCheck_4388_ = !lean_is_exclusive(v___x_4361_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4383_ = v___x_4361_;
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
else
{
lean_inc(v_a_4381_);
lean_inc(v_a_4380_);
lean_dec(v___x_4361_);
v___x_4383_ = lean_box(0);
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
v_resetjp_4382_:
{
lean_object* v___x_4386_; 
if (v_isShared_4384_ == 0)
{
v___x_4386_ = v___x_4383_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v_a_4380_);
lean_ctor_set(v_reuseFailAlloc_4387_, 1, v_a_4381_);
v___x_4386_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
return v___x_4386_;
}
}
}
}
else
{
lean_dec(v_x_4346_);
return v___x_4355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsSpec___boxed(lean_object* v_x_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_){
_start:
{
lean_object* v_res_4392_; 
v_res_4392_ = l_Lean_Fmt_fmtGuardMsgsSpec(v_x_4389_, v_a_4390_, v_a_4391_);
lean_dec_ref(v_a_4390_);
return v_res_4392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1(){
_start:
{
lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; 
v___x_4399_ = l_Lean_Fmt_fmtAttribute;
v___x_4400_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSpec___closed__1));
v___x_4401_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___closed__1));
v___x_4402_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsSpec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4399_, v___x_4400_, v___x_4401_, v___x_4402_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___boxed(lean_object* v_a_4405_){
_start:
{
lean_object* v_res_4406_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1();
v_res_4406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4406_, 0, _res.v0);
}
return v_res_4406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsCmd(lean_object* v_x_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_){
_start:
{
lean_object* v___x_4430_; uint8_t v___x_4431_; lean_object* v___y_4433_; lean_object* v___y_4434_; lean_object* v___y_4435_; lean_object* v___y_4436_; lean_object* v___y_4437_; lean_object* v___y_4438_; lean_object* v___y_4439_; lean_object* v___y_4469_; lean_object* v___y_4470_; lean_object* v___y_4471_; lean_object* v___y_4472_; lean_object* v___y_4473_; lean_object* v___y_4474_; lean_object* v___y_4475_; lean_object* v___y_4476_; lean_object* v___y_4477_; lean_object* v___y_4496_; lean_object* v___y_4497_; lean_object* v_spec_x3f_4498_; lean_object* v___y_4499_; lean_object* v___y_4500_; 
v___x_4430_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__1));
lean_inc(v_x_4427_);
v___x_4431_ = l_Lean_Syntax_isOfKind(v_x_4427_, v___x_4430_);
if (v___x_4431_ == 0)
{
lean_object* v___x_4519_; lean_object* v___x_4520_; 
lean_dec(v_x_4427_);
v___x_4519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4520_, 0, v___x_4519_);
lean_ctor_set(v___x_4520_, 1, v_a_4429_);
return v___x_4520_;
}
else
{
lean_object* v___x_4521_; lean_object* v_doc_x3f_4523_; lean_object* v___y_4524_; lean_object* v___y_4525_; lean_object* v___x_4541_; uint8_t v___x_4542_; 
v___x_4521_ = lean_unsigned_to_nat(0u);
v___x_4541_ = l_Lean_Syntax_getArg(v_x_4427_, v___x_4521_);
v___x_4542_ = l_Lean_Syntax_isNone(v___x_4541_);
if (v___x_4542_ == 0)
{
lean_object* v___x_4543_; uint8_t v___x_4544_; 
v___x_4543_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4541_);
v___x_4544_ = l_Lean_Syntax_matchesNull(v___x_4541_, v___x_4543_);
if (v___x_4544_ == 0)
{
lean_object* v___x_4545_; lean_object* v___x_4546_; 
lean_dec(v___x_4541_);
lean_dec(v_x_4427_);
v___x_4545_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4546_, 0, v___x_4545_);
lean_ctor_set(v___x_4546_, 1, v_a_4429_);
return v___x_4546_;
}
else
{
lean_object* v_doc_x3f_4547_; lean_object* v___x_4548_; uint8_t v___x_4549_; 
v_doc_x3f_4547_ = l_Lean_Syntax_getArg(v___x_4541_, v___x_4521_);
lean_dec(v___x_4541_);
v___x_4548_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__9));
lean_inc(v_doc_x3f_4547_);
v___x_4549_ = l_Lean_Syntax_isOfKind(v_doc_x3f_4547_, v___x_4548_);
if (v___x_4549_ == 0)
{
lean_object* v___x_4550_; lean_object* v___x_4551_; 
lean_dec(v_doc_x3f_4547_);
lean_dec(v_x_4427_);
v___x_4550_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4550_);
lean_ctor_set(v___x_4551_, 1, v_a_4429_);
return v___x_4551_;
}
else
{
lean_object* v___x_4552_; 
v___x_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4552_, 0, v_doc_x3f_4547_);
v_doc_x3f_4523_ = v___x_4552_;
v___y_4524_ = v_a_4428_;
v___y_4525_ = v_a_4429_;
goto v___jp_4522_;
}
}
}
else
{
lean_object* v___x_4553_; 
lean_dec(v___x_4541_);
v___x_4553_ = lean_box(0);
v_doc_x3f_4523_ = v___x_4553_;
v___y_4524_ = v_a_4428_;
v___y_4525_ = v_a_4429_;
goto v___jp_4522_;
}
v___jp_4522_:
{
lean_object* v___x_4526_; lean_object* v_tk_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; uint8_t v___x_4530_; 
v___x_4526_ = lean_unsigned_to_nat(1u);
v_tk_4527_ = l_Lean_Syntax_getArg(v_x_4427_, v___x_4526_);
v___x_4528_ = lean_unsigned_to_nat(2u);
v___x_4529_ = l_Lean_Syntax_getArg(v_x_4427_, v___x_4528_);
v___x_4530_ = l_Lean_Syntax_isNone(v___x_4529_);
if (v___x_4530_ == 0)
{
uint8_t v___x_4531_; 
lean_inc(v___x_4529_);
v___x_4531_ = l_Lean_Syntax_matchesNull(v___x_4529_, v___x_4526_);
if (v___x_4531_ == 0)
{
lean_object* v___x_4532_; lean_object* v___x_4533_; 
lean_dec(v___x_4529_);
lean_dec(v_tk_4527_);
lean_dec(v_doc_x3f_4523_);
lean_dec(v_x_4427_);
v___x_4532_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4533_, 0, v___x_4532_);
lean_ctor_set(v___x_4533_, 1, v___y_4525_);
return v___x_4533_;
}
else
{
lean_object* v_spec_x3f_4534_; lean_object* v___x_4535_; uint8_t v___x_4536_; 
v_spec_x3f_4534_ = l_Lean_Syntax_getArg(v___x_4529_, v___x_4521_);
lean_dec(v___x_4529_);
v___x_4535_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsSpec___closed__1));
lean_inc(v_spec_x3f_4534_);
v___x_4536_ = l_Lean_Syntax_isOfKind(v_spec_x3f_4534_, v___x_4535_);
if (v___x_4536_ == 0)
{
lean_object* v___x_4537_; lean_object* v___x_4538_; 
lean_dec(v_spec_x3f_4534_);
lean_dec(v_tk_4527_);
lean_dec(v_doc_x3f_4523_);
lean_dec(v_x_4427_);
v___x_4537_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4538_, 0, v___x_4537_);
lean_ctor_set(v___x_4538_, 1, v___y_4525_);
return v___x_4538_;
}
else
{
lean_object* v___x_4539_; 
v___x_4539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4539_, 0, v_spec_x3f_4534_);
v___y_4496_ = v_doc_x3f_4523_;
v___y_4497_ = v_tk_4527_;
v_spec_x3f_4498_ = v___x_4539_;
v___y_4499_ = v___y_4524_;
v___y_4500_ = v___y_4525_;
goto v___jp_4495_;
}
}
}
else
{
lean_object* v___x_4540_; 
lean_dec(v___x_4529_);
v___x_4540_ = lean_box(0);
v___y_4496_ = v_doc_x3f_4523_;
v___y_4497_ = v_tk_4527_;
v_spec_x3f_4498_ = v___x_4540_;
v___y_4499_ = v___y_4524_;
v___y_4500_ = v___y_4525_;
goto v___jp_4495_;
}
}
}
v___jp_4432_:
{
lean_object* v___x_4440_; 
v___x_4440_ = l_Lean_Fmt_fmt_x3f(v___y_4439_, v___y_4435_, v___y_4438_);
if (lean_ptr_tag(v___x_4440_) == 0)
{
lean_object* v_a_4441_; lean_object* v_a_4442_; uint8_t v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; 
v_a_4441_ = lean_ctor_get(v___x_4440_, 0);
lean_inc(v_a_4441_);
v_a_4442_ = lean_ctor_get(v___x_4440_, 1);
lean_inc(v_a_4442_);
lean_dec_ref_known(v___x_4440_, 2);
v___x_4443_ = 0;
v___x_4444_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4444_, 0, v___x_4431_);
lean_ctor_set_uint8(v___x_4444_, 1, v___x_4443_);
lean_ctor_set_uint8(v___x_4444_, 2, v___x_4443_);
lean_ctor_set_uint8(v___x_4444_, 3, v___x_4443_);
v___x_4445_ = l_Lean_Fmt_fmt(v___y_4437_, v___y_4435_, v_a_4442_);
if (lean_ptr_tag(v___x_4445_) == 0)
{
lean_object* v_a_4446_; lean_object* v_a_4447_; lean_object* v___x_4448_; 
v_a_4446_ = lean_ctor_get(v___x_4445_, 0);
lean_inc(v_a_4446_);
v_a_4447_ = lean_ctor_get(v___x_4445_, 1);
lean_inc(v_a_4447_);
lean_dec_ref_known(v___x_4445_, 2);
v___x_4448_ = l_Lean_Fmt_fmt(v___y_4433_, v___y_4435_, v_a_4447_);
if (lean_ptr_tag(v___x_4448_) == 0)
{
lean_object* v_a_4449_; lean_object* v_a_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4467_; 
v_a_4449_ = lean_ctor_get(v___x_4448_, 0);
v_a_4450_ = lean_ctor_get(v___x_4448_, 1);
v_isSharedCheck_4467_ = !lean_is_exclusive(v___x_4448_);
if (v_isSharedCheck_4467_ == 0)
{
v___x_4452_ = v___x_4448_;
v_isShared_4453_ = v_isSharedCheck_4467_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_a_4450_);
lean_inc(v_a_4449_);
lean_dec(v___x_4448_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4467_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4465_; 
v___x_4454_ = lean_unsigned_to_nat(2u);
v___x_4455_ = lean_mk_empty_array_with_capacity(v___x_4454_);
lean_inc_ref(v___x_4455_);
v___x_4456_ = lean_array_push(v___x_4455_, v___y_4436_);
v___x_4457_ = lean_array_push(v___x_4456_, v_a_4441_);
v___x_4458_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4457_, v___x_4444_);
v___x_4459_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__2));
v___x_4460_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_4458_, v_a_4446_, v_a_4449_, v___x_4459_);
v___x_4461_ = lean_array_push(v___x_4455_, v___y_4434_);
v___x_4462_ = lean_array_push(v___x_4461_, v___x_4460_);
v___x_4463_ = l_Lean_Fmt_Layouts_lines(v___x_4462_);
lean_dec_ref(v___x_4462_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 0, v___x_4463_);
v___x_4465_ = v___x_4452_;
goto v_reusejp_4464_;
}
else
{
lean_object* v_reuseFailAlloc_4466_; 
v_reuseFailAlloc_4466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4466_, 0, v___x_4463_);
lean_ctor_set(v_reuseFailAlloc_4466_, 1, v_a_4450_);
v___x_4465_ = v_reuseFailAlloc_4466_;
goto v_reusejp_4464_;
}
v_reusejp_4464_:
{
return v___x_4465_;
}
}
}
else
{
lean_dec(v_a_4446_);
lean_dec_ref_known(v___x_4444_, 0);
lean_dec(v_a_4441_);
lean_dec_ref(v___y_4436_);
lean_dec_ref(v___y_4434_);
return v___x_4448_;
}
}
else
{
lean_dec_ref_known(v___x_4444_, 0);
lean_dec(v_a_4441_);
lean_dec_ref(v___y_4436_);
lean_dec_ref(v___y_4434_);
lean_dec(v___y_4433_);
return v___x_4445_;
}
}
else
{
lean_dec(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec_ref(v___y_4434_);
lean_dec(v___y_4433_);
return v___x_4440_;
}
}
v___jp_4468_:
{
lean_object* v___x_4478_; 
lean_inc(v___y_4471_);
v___x_4478_ = l_Lean_Fmt_fmtWith_x3f(v___y_4470_, v___y_4471_, v___y_4477_, v___y_4473_, v___y_4475_);
if (lean_ptr_tag(v___x_4478_) == 0)
{
lean_object* v_a_4479_; lean_object* v_a_4480_; lean_object* v___x_4481_; 
v_a_4479_ = lean_ctor_get(v___x_4478_, 0);
lean_inc(v_a_4479_);
v_a_4480_ = lean_ctor_get(v___x_4478_, 1);
lean_inc(v_a_4480_);
lean_dec_ref_known(v___x_4478_, 2);
v___x_4481_ = l_Lean_Fmt_fmt(v___y_4472_, v___y_4473_, v_a_4480_);
if (lean_ptr_tag(v___x_4481_) == 0)
{
if (!lean_is_scalar(v___y_4476_))
{
lean_object* v_a_4485_; lean_object* v_a_4486_; lean_object* v_val_4487_; lean_object* v___x_4489_; uint8_t v_isShared_4490_; uint8_t v_isSharedCheck_4494_; 
v_a_4485_ = lean_ctor_get(v___x_4481_, 0);
lean_inc(v_a_4485_);
v_a_4486_ = lean_ctor_get(v___x_4481_, 1);
lean_inc(v_a_4486_);
lean_dec_ref_known(v___x_4481_, 2);
v_val_4487_ = lean_ctor_get(v___y_4476_, 0);
v_isSharedCheck_4494_ = !lean_is_exclusive(v___y_4476_);
if (v_isSharedCheck_4494_ == 0)
{
v___x_4489_ = v___y_4476_;
v_isShared_4490_ = v_isSharedCheck_4494_;
goto v_resetjp_4488_;
}
else
{
lean_inc(v_val_4487_);
lean_dec(v___y_4476_);
v___x_4489_ = lean_box(0);
v_isShared_4490_ = v_isSharedCheck_4494_;
goto v_resetjp_4488_;
}
v_resetjp_4488_:
{
lean_object* v___x_4492_; 
if (v_isShared_4490_ == 0)
{
v___x_4492_ = v___x_4489_;
goto v_reusejp_4491_;
}
else
{
lean_object* v_reuseFailAlloc_4493_; 
v_reuseFailAlloc_4493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4493_, 0, v_val_4487_);
v___x_4492_ = v_reuseFailAlloc_4493_;
goto v_reusejp_4491_;
}
v_reusejp_4491_:
{
v___y_4433_ = v___y_4469_;
v___y_4434_ = v_a_4479_;
v___y_4435_ = v___y_4473_;
v___y_4436_ = v_a_4485_;
v___y_4437_ = v___y_4474_;
v___y_4438_ = v_a_4486_;
v___y_4439_ = v___x_4492_;
goto v___jp_4432_;
}
}
}
else
{
lean_object* v_a_4482_; lean_object* v_a_4483_; lean_object* v___x_4484_; 
v_a_4482_ = lean_ctor_get(v___x_4481_, 0);
lean_inc(v_a_4482_);
v_a_4483_ = lean_ctor_get(v___x_4481_, 1);
lean_inc(v_a_4483_);
lean_dec_ref_known(v___x_4481_, 2);
v___x_4484_ = lean_box(0);
v___y_4433_ = v___y_4469_;
v___y_4434_ = v_a_4479_;
v___y_4435_ = v___y_4473_;
v___y_4436_ = v_a_4482_;
v___y_4437_ = v___y_4474_;
v___y_4438_ = v_a_4483_;
v___y_4439_ = v___x_4484_;
goto v___jp_4432_;
}
}
else
{
lean_dec(v_a_4479_);
lean_dec(v___y_4476_);
lean_dec(v___y_4474_);
lean_dec(v___y_4469_);
return v___x_4481_;
}
}
else
{
lean_dec(v___y_4476_);
lean_dec(v___y_4474_);
lean_dec(v___y_4472_);
lean_dec(v___y_4469_);
return v___x_4478_;
}
}
v___jp_4495_:
{
lean_object* v___x_4501_; lean_object* v_inTk_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
v___x_4501_ = lean_unsigned_to_nat(3u);
v_inTk_4502_ = l_Lean_Syntax_getArg(v_x_4427_, v___x_4501_);
v___x_4503_ = lean_unsigned_to_nat(4u);
v___x_4504_ = l_Lean_Syntax_getArg(v_x_4427_, v___x_4503_);
lean_dec(v_x_4427_);
v___x_4505_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__3));
v___x_4506_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__4));
v___x_4507_ = lean_box(v___x_4431_);
v___x_4508_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDocCommentWith___boxed), 6, 3);
lean_closure_set(v___x_4508_, 0, v___x_4507_);
lean_closure_set(v___x_4508_, 1, v___x_4505_);
lean_closure_set(v___x_4508_, 2, v___x_4506_);
v___x_4509_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__6));
if (!lean_is_scalar(v___y_4496_))
{
lean_object* v_val_4511_; lean_object* v___x_4513_; uint8_t v_isShared_4514_; uint8_t v_isSharedCheck_4518_; 
v_val_4511_ = lean_ctor_get(v___y_4496_, 0);
v_isSharedCheck_4518_ = !lean_is_exclusive(v___y_4496_);
if (v_isSharedCheck_4518_ == 0)
{
v___x_4513_ = v___y_4496_;
v_isShared_4514_ = v_isSharedCheck_4518_;
goto v_resetjp_4512_;
}
else
{
lean_inc(v_val_4511_);
lean_dec(v___y_4496_);
v___x_4513_ = lean_box(0);
v_isShared_4514_ = v_isSharedCheck_4518_;
goto v_resetjp_4512_;
}
v_resetjp_4512_:
{
lean_object* v___x_4516_; 
if (v_isShared_4514_ == 0)
{
v___x_4516_ = v___x_4513_;
goto v_reusejp_4515_;
}
else
{
lean_object* v_reuseFailAlloc_4517_; 
v_reuseFailAlloc_4517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4517_, 0, v_val_4511_);
v___x_4516_ = v_reuseFailAlloc_4517_;
goto v_reusejp_4515_;
}
v_reusejp_4515_:
{
v___y_4469_ = v___x_4504_;
v___y_4470_ = v___x_4508_;
v___y_4471_ = v___x_4509_;
v___y_4472_ = v___y_4497_;
v___y_4473_ = v___y_4499_;
v___y_4474_ = v_inTk_4502_;
v___y_4475_ = v___y_4500_;
v___y_4476_ = v_spec_x3f_4498_;
v___y_4477_ = v___x_4516_;
goto v___jp_4468_;
}
}
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_box(0);
v___y_4469_ = v___x_4504_;
v___y_4470_ = v___x_4508_;
v___y_4471_ = v___x_4509_;
v___y_4472_ = v___y_4497_;
v___y_4473_ = v___y_4499_;
v___y_4474_ = v_inTk_4502_;
v___y_4475_ = v___y_4500_;
v___y_4476_ = v_spec_x3f_4498_;
v___y_4477_ = v___x_4510_;
goto v___jp_4468_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardMsgsCmd___boxed(lean_object* v_x_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_){
_start:
{
lean_object* v_res_4557_; 
v_res_4557_ = l_Lean_Fmt_fmtGuardMsgsCmd(v_x_4554_, v_a_4555_, v_a_4556_);
lean_dec_ref(v_a_4555_);
return v_res_4557_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1(){
_start:
{
lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4564_ = l_Lean_Fmt_fmtAttribute;
v___x_4565_ = ((lean_object*)(l_Lean_Fmt_fmtGuardMsgsCmd___closed__1));
v___x_4566_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___closed__1));
v___x_4567_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardMsgsCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4564_, v___x_4565_, v___x_4566_, v___x_4567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___boxed(lean_object* v_a_4570_){
_start:
{
lean_object* v_res_4571_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1();
v_res_4571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4571_, 0, _res.v0);
}
return v_res_4571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardPanicCmd(lean_object* v_x_4576_, lean_object* v_a_4577_, lean_object* v_a_4578_){
_start:
{
lean_object* v___x_4579_; uint8_t v___x_4580_; 
v___x_4579_ = ((lean_object*)(l_Lean_Fmt_fmtGuardPanicCmd___closed__1));
lean_inc(v_x_4576_);
v___x_4580_ = l_Lean_Syntax_isOfKind(v_x_4576_, v___x_4579_);
if (v___x_4580_ == 0)
{
lean_object* v___x_4581_; lean_object* v___x_4582_; 
lean_dec(v_x_4576_);
v___x_4581_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4582_, 0, v___x_4581_);
lean_ctor_set(v___x_4582_, 1, v_a_4578_);
return v___x_4582_;
}
else
{
lean_object* v___x_4583_; lean_object* v_tk_4584_; lean_object* v___x_4585_; 
v___x_4583_ = lean_unsigned_to_nat(0u);
v_tk_4584_ = l_Lean_Syntax_getArg(v_x_4576_, v___x_4583_);
v___x_4585_ = l_Lean_Fmt_fmt(v_tk_4584_, v_a_4577_, v_a_4578_);
if (lean_ptr_tag(v___x_4585_) == 0)
{
lean_object* v_a_4586_; lean_object* v_a_4587_; lean_object* v___x_4588_; lean_object* v_inTk_4589_; lean_object* v___x_4590_; 
v_a_4586_ = lean_ctor_get(v___x_4585_, 0);
lean_inc(v_a_4586_);
v_a_4587_ = lean_ctor_get(v___x_4585_, 1);
lean_inc(v_a_4587_);
lean_dec_ref_known(v___x_4585_, 2);
v___x_4588_ = lean_unsigned_to_nat(1u);
v_inTk_4589_ = l_Lean_Syntax_getArg(v_x_4576_, v___x_4588_);
v___x_4590_ = l_Lean_Fmt_fmt(v_inTk_4589_, v_a_4577_, v_a_4587_);
if (lean_ptr_tag(v___x_4590_) == 0)
{
lean_object* v_a_4591_; lean_object* v_a_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; 
v_a_4591_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_a_4591_);
v_a_4592_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_a_4592_);
lean_dec_ref_known(v___x_4590_, 2);
v___x_4593_ = lean_unsigned_to_nat(2u);
v___x_4594_ = l_Lean_Syntax_getArg(v_x_4576_, v___x_4593_);
lean_dec(v_x_4576_);
v___x_4595_ = l_Lean_Fmt_fmt(v___x_4594_, v_a_4577_, v_a_4592_);
if (lean_ptr_tag(v___x_4595_) == 0)
{
lean_object* v_a_4596_; lean_object* v_a_4597_; lean_object* v___x_4599_; uint8_t v_isShared_4600_; uint8_t v_isSharedCheck_4611_; 
v_a_4596_ = lean_ctor_get(v___x_4595_, 0);
v_a_4597_ = lean_ctor_get(v___x_4595_, 1);
v_isSharedCheck_4611_ = !lean_is_exclusive(v___x_4595_);
if (v_isSharedCheck_4611_ == 0)
{
v___x_4599_ = v___x_4595_;
v_isShared_4600_ = v_isSharedCheck_4611_;
goto v_resetjp_4598_;
}
else
{
lean_inc(v_a_4597_);
lean_inc(v_a_4596_);
lean_dec(v___x_4595_);
v___x_4599_ = lean_box(0);
v_isShared_4600_ = v_isSharedCheck_4611_;
goto v_resetjp_4598_;
}
v_resetjp_4598_:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4609_; 
v___x_4601_ = lean_mk_empty_array_with_capacity(v___x_4593_);
lean_inc_ref(v___x_4601_);
v___x_4602_ = lean_array_push(v___x_4601_, v_a_4586_);
v___x_4603_ = lean_array_push(v___x_4602_, v_a_4591_);
v___x_4604_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4603_);
lean_dec_ref(v___x_4603_);
v___x_4605_ = lean_array_push(v___x_4601_, v___x_4604_);
v___x_4606_ = lean_array_push(v___x_4605_, v_a_4596_);
v___x_4607_ = l_Lean_Fmt_Layouts_lines(v___x_4606_);
lean_dec_ref(v___x_4606_);
if (v_isShared_4600_ == 0)
{
lean_ctor_set(v___x_4599_, 0, v___x_4607_);
v___x_4609_ = v___x_4599_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v___x_4607_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v_a_4597_);
v___x_4609_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
return v___x_4609_;
}
}
}
else
{
lean_dec(v_a_4591_);
lean_dec(v_a_4586_);
return v___x_4595_;
}
}
else
{
lean_dec(v_a_4586_);
lean_dec(v_x_4576_);
return v___x_4590_;
}
}
else
{
lean_dec(v_x_4576_);
return v___x_4585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardPanicCmd___boxed(lean_object* v_x_4612_, lean_object* v_a_4613_, lean_object* v_a_4614_){
_start:
{
lean_object* v_res_4615_; 
v_res_4615_ = l_Lean_Fmt_fmtGuardPanicCmd(v_x_4612_, v_a_4613_, v_a_4614_);
lean_dec_ref(v_a_4613_);
return v_res_4615_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1(){
_start:
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4622_ = l_Lean_Fmt_fmtAttribute;
v___x_4623_ = ((lean_object*)(l_Lean_Fmt_fmtGuardPanicCmd___closed__1));
v___x_4624_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___closed__1));
v___x_4625_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardPanicCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4622_, v___x_4623_, v___x_4624_, v___x_4625_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___boxed(lean_object* v_a_4628_){
_start:
{
lean_object* v_res_4629_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1();
v_res_4629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4629_, 0, _res.v0);
}
return v_res_4629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfoTreesCmd(lean_object* v_x_4634_, lean_object* v_a_4635_, lean_object* v_a_4636_){
_start:
{
lean_object* v___x_4637_; uint8_t v___x_4638_; 
v___x_4637_ = ((lean_object*)(l_Lean_Fmt_fmtInfoTreesCmd___closed__1));
lean_inc(v_x_4634_);
v___x_4638_ = l_Lean_Syntax_isOfKind(v_x_4634_, v___x_4637_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4639_; lean_object* v___x_4640_; 
lean_dec(v_x_4634_);
v___x_4639_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4640_, 0, v___x_4639_);
lean_ctor_set(v___x_4640_, 1, v_a_4636_);
return v___x_4640_;
}
else
{
lean_object* v___x_4641_; lean_object* v_tk_4642_; lean_object* v___x_4643_; 
v___x_4641_ = lean_unsigned_to_nat(0u);
v_tk_4642_ = l_Lean_Syntax_getArg(v_x_4634_, v___x_4641_);
v___x_4643_ = l_Lean_Fmt_fmt(v_tk_4642_, v_a_4635_, v_a_4636_);
if (lean_ptr_tag(v___x_4643_) == 0)
{
lean_object* v_a_4644_; lean_object* v_a_4645_; lean_object* v___x_4646_; lean_object* v_inTk_4647_; lean_object* v___x_4648_; 
v_a_4644_ = lean_ctor_get(v___x_4643_, 0);
lean_inc(v_a_4644_);
v_a_4645_ = lean_ctor_get(v___x_4643_, 1);
lean_inc(v_a_4645_);
lean_dec_ref_known(v___x_4643_, 2);
v___x_4646_ = lean_unsigned_to_nat(1u);
v_inTk_4647_ = l_Lean_Syntax_getArg(v_x_4634_, v___x_4646_);
v___x_4648_ = l_Lean_Fmt_fmt(v_inTk_4647_, v_a_4635_, v_a_4645_);
if (lean_ptr_tag(v___x_4648_) == 0)
{
lean_object* v_a_4649_; lean_object* v_a_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; 
v_a_4649_ = lean_ctor_get(v___x_4648_, 0);
lean_inc(v_a_4649_);
v_a_4650_ = lean_ctor_get(v___x_4648_, 1);
lean_inc(v_a_4650_);
lean_dec_ref_known(v___x_4648_, 2);
v___x_4651_ = lean_unsigned_to_nat(2u);
v___x_4652_ = l_Lean_Syntax_getArg(v_x_4634_, v___x_4651_);
lean_dec(v_x_4634_);
v___x_4653_ = l_Lean_Fmt_fmt(v___x_4652_, v_a_4635_, v_a_4650_);
if (lean_ptr_tag(v___x_4653_) == 0)
{
lean_object* v_a_4654_; lean_object* v_a_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4669_; 
v_a_4654_ = lean_ctor_get(v___x_4653_, 0);
v_a_4655_ = lean_ctor_get(v___x_4653_, 1);
v_isSharedCheck_4669_ = !lean_is_exclusive(v___x_4653_);
if (v_isSharedCheck_4669_ == 0)
{
v___x_4657_ = v___x_4653_;
v_isShared_4658_ = v_isSharedCheck_4669_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_a_4655_);
lean_inc(v_a_4654_);
lean_dec(v___x_4653_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4669_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4667_; 
v___x_4659_ = lean_mk_empty_array_with_capacity(v___x_4651_);
lean_inc_ref(v___x_4659_);
v___x_4660_ = lean_array_push(v___x_4659_, v_a_4644_);
v___x_4661_ = lean_array_push(v___x_4660_, v_a_4649_);
v___x_4662_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_4661_);
lean_dec_ref(v___x_4661_);
v___x_4663_ = lean_array_push(v___x_4659_, v___x_4662_);
v___x_4664_ = lean_array_push(v___x_4663_, v_a_4654_);
v___x_4665_ = l_Lean_Fmt_Layouts_lines(v___x_4664_);
lean_dec_ref(v___x_4664_);
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 0, v___x_4665_);
v___x_4667_ = v___x_4657_;
goto v_reusejp_4666_;
}
else
{
lean_object* v_reuseFailAlloc_4668_; 
v_reuseFailAlloc_4668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4668_, 0, v___x_4665_);
lean_ctor_set(v_reuseFailAlloc_4668_, 1, v_a_4655_);
v___x_4667_ = v_reuseFailAlloc_4668_;
goto v_reusejp_4666_;
}
v_reusejp_4666_:
{
return v___x_4667_;
}
}
}
else
{
lean_dec(v_a_4649_);
lean_dec(v_a_4644_);
return v___x_4653_;
}
}
else
{
lean_dec(v_a_4644_);
lean_dec(v_x_4634_);
return v___x_4648_;
}
}
else
{
lean_dec(v_x_4634_);
return v___x_4643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfoTreesCmd___boxed(lean_object* v_x_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v_res_4673_; 
v_res_4673_ = l_Lean_Fmt_fmtInfoTreesCmd(v_x_4670_, v_a_4671_, v_a_4672_);
lean_dec_ref(v_a_4671_);
return v_res_4673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1(){
_start:
{
lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; 
v___x_4680_ = l_Lean_Fmt_fmtAttribute;
v___x_4681_ = ((lean_object*)(l_Lean_Fmt_fmtInfoTreesCmd___closed__1));
v___x_4682_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___closed__1));
v___x_4683_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInfoTreesCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4680_, v___x_4681_, v___x_4682_, v___x_4683_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___boxed(lean_object* v_a_4686_){
_start:
{
lean_object* v_res_4687_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1();
v_res_4687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4687_, 0, _res.v0);
}
return v_res_4687_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Notation(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrecParen___regBuiltin_Lean_Fmt_fmtPrecParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtAddPrec = _init_l_Lean_Fmt_fmtAddPrec();
lean_mark_persistent(l_Lean_Fmt_fmtAddPrec);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrec___regBuiltin_Lean_Fmt_fmtAddPrec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSubPrec = _init_l_Lean_Fmt_fmtSubPrec();
lean_mark_persistent(l_Lean_Fmt_fmtSubPrec);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrec___regBuiltin_Lean_Fmt_fmtSubPrec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtAddPrio = _init_l_Lean_Fmt_fmtAddPrio();
lean_mark_persistent(l_Lean_Fmt_fmtAddPrio);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtAddPrio___regBuiltin_Lean_Fmt_fmtAddPrio__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSubPrio = _init_l_Lean_Fmt_fmtSubPrio();
lean_mark_persistent(l_Lean_Fmt_fmtSubPrio);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubPrio___regBuiltin_Lean_Fmt_fmtSubPrio__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtPrioParen___regBuiltin_Lean_Fmt_fmtPrioParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__5___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__7___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__9___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxPostfix___regBuiltin_Lean_Fmt_fmtStxPostfix__11___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_instInhabitedEndsInIdent_default = _init_l_Lean_Fmt_instInhabitedEndsInIdent_default();
l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instInhabitedEndsInIdent = _init_l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_instInhabitedEndsInIdent();
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOptional___regBuiltin_Lean_Fmt_fmtStxOptional__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxNotFollowedBy___regBuiltin_Lean_Fmt_fmtStxNotFollowedBy__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtStxOrelse = _init_l_Lean_Fmt_fmtStxOrelse();
lean_mark_persistent(l_Lean_Fmt_fmtStxOrelse);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtStxOrelse___regBuiltin_Lean_Fmt_fmtStxOrelse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNot___regBuiltin_Lean_Fmt_fmtTermNot__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNeg___regBuiltin_Lean_Fmt_fmtTermNeg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermInv___regBuiltin_Lean_Fmt_fmtTermInv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermMem = _init_l_Lean_Fmt_fmtTermMem();
lean_mark_persistent(l_Lean_Fmt_fmtTermMem);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermMem___regBuiltin_Lean_Fmt_fmtTermMem__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermNotMem = _init_l_Lean_Fmt_fmtTermNotMem();
lean_mark_persistent(l_Lean_Fmt_fmtTermNotMem);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermNotMem___regBuiltin_Lean_Fmt_fmtTermNotMem__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermLe = _init_l_Lean_Fmt_fmtTermLe();
lean_mark_persistent(l_Lean_Fmt_fmtTermLe);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermLe___regBuiltin_Lean_Fmt_fmtTermLe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermGe = _init_l_Lean_Fmt_fmtTermGe();
lean_mark_persistent(l_Lean_Fmt_fmtTermGe);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermGe___regBuiltin_Lean_Fmt_fmtTermGe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermAnd = _init_l_Lean_Fmt_fmtTermAnd();
lean_mark_persistent(l_Lean_Fmt_fmtTermAnd);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermAnd___regBuiltin_Lean_Fmt_fmtTermAnd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTermOr = _init_l_Lean_Fmt_fmtTermOr();
lean_mark_persistent(l_Lean_Fmt_fmtTermOr);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermOr___regBuiltin_Lean_Fmt_fmtTermOr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeLeft___regBuiltin_Lean_Fmt_fmtTermPipeLeft__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermPipeRight___regBuiltin_Lean_Fmt_fmtTermPipeRight__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTermDollar___regBuiltin_Lean_Fmt_fmtTermDollar__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRawNatLit___regBuiltin_Lean_Fmt_fmtRawNatLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBinderIdent___regBuiltin_Lean_Fmt_fmtBinderIdent__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCaseArg___regBuiltin_Lean_Fmt_fmtCaseArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfThenElse___regBuiltin_Lean_Fmt_fmtIfThenElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDepIfThenElse___regBuiltin_Lean_Fmt_fmtDepIfThenElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIfLet___regBuiltin_Lean_Fmt_fmtIfLet__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBoolIfThenElse___regBuiltin_Lean_Fmt_fmtBoolIfThenElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSubtype___regBuiltin_Lean_Fmt_fmtSubtype__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithoutExpectedType___regBuiltin_Lean_Fmt_fmtWithoutExpectedType__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtModCast___regBuiltin_Lean_Fmt_fmtModCast__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtIncludeStr___regBuiltin_Lean_Fmt_fmtIncludeStr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtWithAnnotateTerm___regBuiltin_Lean_Fmt_fmtWithAnnotateTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtByElab___regBuiltin_Lean_Fmt_fmtByElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecated___regBuiltin_Lean_Fmt_fmtDeprecated__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDeprecatedArg___regBuiltin_Lean_Fmt_fmtDeprecatedArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSuggestFor___regBuiltin_Lean_Fmt_fmtSuggestFor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnivOutParams___regBuiltin_Lean_Fmt_fmtUnivOutParams__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCommandCodeAction___regBuiltin_Lean_Fmt_fmtCommandCodeAction__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtBuiltinCommandCodeAction___regBuiltin_Lean_Fmt_fmtBuiltinCommandCodeAction__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunCmd___regBuiltin_Lean_Fmt_fmtRunCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunElab___regBuiltin_Lean_Fmt_fmtRunElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtRunMeta___regBuiltin_Lean_Fmt_fmtRunMeta__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtReduceCmd___regBuiltin_Lean_Fmt_fmtReduceCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSetLibrarySuggestions___regBuiltin_Lean_Fmt_fmtSetLibrarySuggestions__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeKeyCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtDiscrTreeSimpKeyCmd___regBuiltin_Lean_Fmt_fmtDiscrTreeSimpKeyCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtSeal___regBuiltin_Lean_Fmt_fmtSeal__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtUnseal___regBuiltin_Lean_Fmt_fmtUnseal__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtTimeCmd___regBuiltin_Lean_Fmt_fmtTimeCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTactic___regBuiltin_Lean_Fmt_fmtCheckTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckTacticFailure___regBuiltin_Lean_Fmt_fmtCheckTacticFailure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimp___regBuiltin_Lean_Fmt_fmtCheckSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtCheckSimpFailure___regBuiltin_Lean_Fmt_fmtCheckSimpFailure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsFilter___regBuiltin_Lean_Fmt_fmtGuardMsgsFilter__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsWhitespace___regBuiltin_Lean_Fmt_fmtGuardMsgsWhitespace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsOrdering___regBuiltin_Lean_Fmt_fmtGuardMsgsOrdering__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsPositions___regBuiltin_Lean_Fmt_fmtGuardMsgsPositions__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSubstring___regBuiltin_Lean_Fmt_fmtGuardMsgsSubstring__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpecElt___regBuiltin_Lean_Fmt_fmtGuardMsgsSpecElt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsSpec___regBuiltin_Lean_Fmt_fmtGuardMsgsSpec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardMsgsCmd___regBuiltin_Lean_Fmt_fmtGuardMsgsCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtGuardPanicCmd___regBuiltin_Lean_Fmt_fmtGuardPanicCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Notation_0__Lean_Fmt_fmtInfoTreesCmd___regBuiltin_Lean_Fmt_fmtInfoTreesCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Notation(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Notation(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Init_Notation(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Notation(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Notation(builtin);
}
#ifdef __cplusplus
}
#endif
