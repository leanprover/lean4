// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Syntax
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lean.Parser.Syntax import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtRaw(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_matchDeclaration(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator(lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_metaDeclarationSignature___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_metaDeclarationSignature___closed__0 = (const lean_object*)&l_Lean_Fmt_metaDeclarationSignature___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_metaDeclarationSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_metaDeclarationSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaDeclarationSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaDeclarationSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtElabDeclarationSignature___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtElabDeclarationSignature___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtElabDeclarationSignature___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabDeclarationSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabDeclarationSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaAssignmentDeclaration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaAssignmentDeclaration___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaMatchDeclaration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaMatchDeclaration___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPrecedence___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtPrecedence___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtPrecedence___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtPrecedence___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtPrecedence___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "precedence"};
static const lean_object* l_Lean_Fmt_fmtPrecedence___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtPrecedence___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtPrecedence___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtPrecedence___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__2_value),LEAN_SCALAR_PTR_LITERAL(69, 243, 176, 51, 48, 112, 202, 160)}};
static const lean_object* l_Lean_Fmt_fmtPrecedence___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecedence(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecedence___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtPrecedence"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 15, 214, 223, 182, 48, 73, 41)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Syntax"};
static const lean_object* l_Lean_Fmt_fmtSyntaxParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSyntaxParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Fmt_fmtSyntaxParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxParen___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__1_value),LEAN_SCALAR_PTR_LITERAL(171, 185, 174, 62, 133, 84, 210, 196)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxParen___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSyntaxParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(36, 27, 88, 200, 142, 51, 239, 59)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxCat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cat"};
static const lean_object* l_Lean_Fmt_fmtSyntaxCat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 91, 11, 245, 227, 176, 7, 196)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxCat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSyntaxCat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtSyntaxCat___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxCat___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCat___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtSyntaxCat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 146, 7, 153, 68, 83, 115, 140)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxUnary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unary"};
static const lean_object* l_Lean_Fmt_fmtSyntaxUnary___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnary___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 77, 42, 108, 13, 102, 39, 65)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxUnary___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxUnary___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSyntaxUnary"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 18, 180, 18, 120, 53, 78, 108)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxBinary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "binary"};
static const lean_object* l_Lean_Fmt_fmtSyntaxBinary___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxBinary___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 7, 183, 160, 219, 133, 108, 161)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxBinary___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxBinary___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSyntaxBinary"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 249, 109, 0, 84, 77, 41, 6)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxSepBy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sepBy"};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 96, 22, 193, 32, 12, 216, 27)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSyntaxSepBy___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__3_value;
static const lean_array_object l_Lean_Fmt_fmtSyntaxSepBy___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSyntaxSepBy"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 1, 229, 191, 186, 10, 131, 249)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxSepBy1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "sepBy1"};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy1___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 224, 0, 238, 204, 234, 239, 47)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxSepBy1___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxSepBy1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSyntaxSepBy1"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 156, 242, 166, 137, 90, 192, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxAtom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "atom"};
static const lean_object* l_Lean_Fmt_fmtSyntaxAtom___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAtom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 22, 146, 169, 39, 242, 124, 88)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxAtom___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxAtom___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtSyntaxAtom"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 67, 72, 113, 80, 154, 141, 24)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxNonReserved___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nonReserved"};
static const lean_object* l_Lean_Fmt_fmtSyntaxNonReserved___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 78, 166, 169, 121, 44, 215, 226)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxNonReserved___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxNonReserved___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSyntaxNonReserved"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 173, 35, 189, 128, 182, 11, 195)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unicodeAtom"};
static const lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSyntaxParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 112, 238, 38, 106, 122, 129, 24)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 147, 94, 13, 45, 35, 101, 109)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtSyntaxUnicodeAtom"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 153, 2, 217, 218, 244, 223, 36)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtNamedName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtNamedName___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtNamedName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namedName"};
static const lean_object* l_Lean_Fmt_fmtNamedName___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtNamedName___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtNamedName___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtNamedName___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtNamedName___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtNamedName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(73, 173, 122, 11, 5, 195, 101, 245)}};
static const lean_object* l_Lean_Fmt_fmtNamedName___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtNamedName___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtNamedName"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 179, 82, 225, 23, 128, 11, 198)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIdentPrec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "identPrec"};
static const lean_object* l_Lean_Fmt_fmtIdentPrec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtIdentPrec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 25, 252, 182, 120, 175, 78, 126)}};
static const lean_object* l_Lean_Fmt_fmtIdentPrec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIdentPrec___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtIdentPrec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(197, 0, 26, 9, 137, 88, 226, 9)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "prefix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 255, 86, 177, 195, 168, 212, 163)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtPrefix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(165, 204, 63, 120, 93, 230, 89, 211)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "infix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 202, 116, 85, 196, 237, 101, 141)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtInfix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(193, 25, 53, 210, 95, 146, 85, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "infixl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 176, 144, 146, 48, 231, 100, 173)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtInfixl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 44, 223, 156, 80, 167, 49, 242)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "infixr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 7, 27, 92, 157, 7, 198, 225)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtInfixr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(119, 83, 10, 89, 92, 26, 58, 43)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "postfix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 175, 134, 52, 144, 48, 141, 10)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtPostfix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(35, 250, 105, 247, 114, 253, 118, 181)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mixfix"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 31, 80, 86, 44, 46, 155, 0)}};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namedPrio"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__2_value),LEAN_SCALAR_PTR_LITERAL(171, 32, 2, 102, 118, 75, 64, 185)}};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__5_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__7_value),LEAN_SCALAR_PTR_LITERAL(66, 184, 196, 169, 25, 125, 40, 35)}};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtMixfix___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__9_value;
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__10_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__10_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMixfix___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__10_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMixfix___closed__9_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtMixfix___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtMixfix___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMixfix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 16, 196, 152, 44, 248, 57, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtNotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "notation"};
static const lean_object* l_Lean_Fmt_fmtNotation___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtNotation___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtNotation___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtNotation___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNotation___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtNotation___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNotation___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtNotation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNotation___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtNotation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 34, 53, 7, 182, 20, 8, 182)}};
static const lean_object* l_Lean_Fmt_fmtNotation___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtNotation___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtNotation"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 181, 137, 50, 5, 216, 181, 166)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMacroRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Fmt_fmtMacroRules___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtMacroRules___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "macro_rules"};
static const lean_object* l_Lean_Fmt_fmtMacroRules___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRules___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__1_value),LEAN_SCALAR_PTR_LITERAL(125, 80, 75, 5, 165, 87, 197, 1)}};
static const lean_object* l_Lean_Fmt_fmtMacroRules___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMacroRules___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtMacroRules"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 113, 57, 40, 202, 156, 234, 208)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "syntax"};
static const lean_object* l_Lean_Fmt_fmtSyntaxCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 60, 146, 133, 142, 21, 8, 39)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtSyntaxCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 164, 117, 93, 87, 117, 173, 228)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntaxAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "syntaxAbbrev"};
static const lean_object* l_Lean_Fmt_fmtSyntaxAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 194, 172, 134, 159, 244, 204, 250)}};
static const lean_object* l_Lean_Fmt_fmtSyntaxAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntaxAbbrev___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtSyntaxAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 210, 113, 158, 70, 101, 25, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "catBehaviorBoth"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 183, 160, 167, 69, 135, 212, 9)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtCatBehaviorBoth"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(95, 64, 100, 156, 184, 88, 28, 238)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "catBehaviorSymbol"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 24, 1, 237, 160, 37, 111, 220)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtCatBehaviorSymbol"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 249, 228, 186, 221, 54, 46, 62)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareSyntaxCat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "syntaxCat"};
static const lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 111, 111, 178, 172, 19, 49, 32)}};
static const lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtDeclareSyntaxCat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 247, 146, 53, 184, 194, 193, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMacroArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "macroArg"};
static const lean_object* l_Lean_Fmt_fmtMacroArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 202, 94, 136, 146, 138, 176, 98)}};
static const lean_object* l_Lean_Fmt_fmtMacroArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMacroArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtMacroArg"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 235, 53, 195, 208, 99, 90, 131)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMacroRhs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "macroRhs"};
static const lean_object* l_Lean_Fmt_fmtMacroRhs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacroRhs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 168, 196, 195, 142, 145, 92, 217)}};
static const lean_object* l_Lean_Fmt_fmtMacroRhs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMacroRhs___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtMacroRhs"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 207, 255, 7, 56, 231, 198, 5)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMacro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "macro"};
static const lean_object* l_Lean_Fmt_fmtMacro___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMacro___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 185, 197, 33, 231, 124, 123, 210)}};
static const lean_object* l_Lean_Fmt_fmtMacro___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMacro___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMacro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "macroTail"};
static const lean_object* l_Lean_Fmt_fmtMacro___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMacro___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtMacro___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMacro___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMacro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(191, 237, 207, 2, 224, 55, 150, 48)}};
static const lean_object* l_Lean_Fmt_fmtMacro___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMacro___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtMacro"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 47, 191, 252, 205, 234, 119, 157)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtElabRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elab_rules"};
static const lean_object* l_Lean_Fmt_fmtElabRules___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtElabRules___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtElabRules___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtElabRules___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElabRules___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtElabRules___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElabRules___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtElabRules___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElabRules___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtElabRules___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 70, 226, 250, 127, 121, 118, 247)}};
static const lean_object* l_Lean_Fmt_fmtElabRules___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtElabRules___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtElabRules"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 78, 34, 123, 221, 112, 100, 251)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elab"};
static const lean_object* l_Lean_Fmt_fmtElab___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtElab___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 177, 45, 203, 60, 20, 245, 118)}};
static const lean_object* l_Lean_Fmt_fmtElab___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtElab___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtElab___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabTail"};
static const lean_object* l_Lean_Fmt_fmtElab___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtElab___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtElab___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtElab___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtElab___closed__2_value),LEAN_SCALAR_PTR_LITERAL(131, 240, 225, 71, 37, 75, 83, 37)}};
static const lean_object* l_Lean_Fmt_fmtElab___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtElab___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fmtElab"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 9, 70, 249, 241, 97, 246, 184)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBinderPredicate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "binderPredicate"};
static const lean_object* l_Lean_Fmt_fmtBinderPredicate___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNamedName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtBinderPredicate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 82, 29, 204, 20, 106, 176, 47)}};
static const lean_object* l_Lean_Fmt_fmtBinderPredicate___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBinderPredicate___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtBinderPredicate"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPrecedence___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 236, 176, 244, 74, 137, 250, 239)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_metaDeclarationSignature(lean_object* v_declTk_4_, lean_object* v_declSuffix_x3f_5_, lean_object* v_declParams_6_, lean_object* v_metaSignature_x3f_7_, lean_object* v_colonTk_x3f_8_, lean_object* v_kind_x3f_9_){
_start:
{
uint8_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; lean_object* v___x_17_; lean_object* v_fullDeclTk_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v_lhs_23_; uint8_t v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_10_ = 0;
v___x_11_ = l_Lean_Fmt_Layouts_prefixOperator(v_declTk_4_, v_declSuffix_x3f_5_, v___x_10_);
v___x_12_ = lean_unsigned_to_nat(1u);
v___x_13_ = lean_mk_empty_array_with_capacity(v___x_12_);
v___x_14_ = lean_array_push(v___x_13_, v___x_11_);
v___x_15_ = l_Array_append___redArg(v___x_14_, v_declParams_6_);
v___x_16_ = 1;
v___x_17_ = ((lean_object*)(l_Lean_Fmt_metaDeclarationSignature___closed__0));
v_fullDeclTk_18_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_15_, v___x_17_);
v___x_19_ = lean_unsigned_to_nat(2u);
v___x_20_ = lean_mk_empty_array_with_capacity(v___x_19_);
lean_inc_ref(v___x_20_);
v___x_21_ = lean_array_push(v___x_20_, v_fullDeclTk_18_);
v___x_22_ = lean_array_push(v___x_21_, v_metaSignature_x3f_7_);
v_lhs_23_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_22_, v___x_16_);
lean_dec_ref(v___x_22_);
v___x_24_ = 2;
v___x_25_ = l_Lean_Fmt_Layouts_prefixOperator(v_colonTk_x3f_8_, v_kind_x3f_9_, v___x_24_);
v___x_26_ = lean_array_push(v___x_20_, v_lhs_23_);
v___x_27_ = lean_array_push(v___x_26_, v___x_25_);
v___x_28_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_27_, v___x_16_);
lean_dec_ref(v___x_27_);
v___x_29_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_metaDeclarationSignature___boxed(lean_object* v_declTk_30_, lean_object* v_declSuffix_x3f_31_, lean_object* v_declParams_32_, lean_object* v_metaSignature_x3f_33_, lean_object* v_colonTk_x3f_34_, lean_object* v_kind_x3f_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Lean_Fmt_metaDeclarationSignature(v_declTk_30_, v_declSuffix_x3f_31_, v_declParams_32_, v_metaSignature_x3f_33_, v_colonTk_x3f_34_, v_kind_x3f_35_);
lean_dec_ref(v_declParams_32_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaDeclarationSignature(lean_object* v_declTk_37_, lean_object* v_declSuffix_x3f_38_, lean_object* v_declParams_39_, lean_object* v_metaSignature_x3f_40_, lean_object* v_colonTk_x3f_41_, lean_object* v_kind_x3f_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Fmt_fmt(v_declTk_37_, v_a_43_, v_a_44_);
if (lean_ptr_tag(v___x_45_) == 0)
{
lean_object* v_a_46_; lean_object* v_a_47_; lean_object* v___x_48_; 
v_a_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_a_46_);
v_a_47_ = lean_ctor_get(v___x_45_, 1);
lean_inc(v_a_47_);
lean_dec_ref_known(v___x_45_, 2);
v___x_48_ = l_Lean_Fmt_fmt_x3f(v_declSuffix_x3f_38_, v_a_43_, v_a_47_);
if (lean_ptr_tag(v___x_48_) == 0)
{
lean_object* v_a_49_; lean_object* v_a_50_; lean_object* v___x_51_; 
v_a_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_a_49_);
v_a_50_ = lean_ctor_get(v___x_48_, 1);
lean_inc(v_a_50_);
lean_dec_ref_known(v___x_48_, 2);
v___x_51_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_41_, v_a_43_, v_a_50_);
if (lean_ptr_tag(v___x_51_) == 0)
{
lean_object* v_a_52_; lean_object* v_a_53_; lean_object* v___x_54_; 
v_a_52_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_a_52_);
v_a_53_ = lean_ctor_get(v___x_51_, 1);
lean_inc(v_a_53_);
lean_dec_ref_known(v___x_51_, 2);
v___x_54_ = l_Lean_Fmt_fmt_x3f(v_kind_x3f_42_, v_a_43_, v_a_53_);
if (lean_ptr_tag(v___x_54_) == 0)
{
lean_object* v_a_55_; lean_object* v_a_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_64_; 
v_a_55_ = lean_ctor_get(v___x_54_, 0);
v_a_56_ = lean_ctor_get(v___x_54_, 1);
v_isSharedCheck_64_ = !lean_is_exclusive(v___x_54_);
if (v_isSharedCheck_64_ == 0)
{
v___x_58_ = v___x_54_;
v_isShared_59_ = v_isSharedCheck_64_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_a_56_);
lean_inc(v_a_55_);
lean_dec(v___x_54_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_64_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_60_; lean_object* v___x_62_; 
v___x_60_ = l_Lean_Fmt_metaDeclarationSignature(v_a_46_, v_a_49_, v_declParams_39_, v_metaSignature_x3f_40_, v_a_52_, v_a_55_);
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_60_);
v___x_62_ = v___x_58_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_60_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_a_56_);
v___x_62_ = v_reuseFailAlloc_63_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
return v___x_62_;
}
}
}
else
{
lean_dec(v_a_52_);
lean_dec(v_a_49_);
lean_dec(v_a_46_);
lean_dec_ref(v_metaSignature_x3f_40_);
return v___x_54_;
}
}
else
{
lean_dec(v_a_49_);
lean_dec(v_a_46_);
lean_dec(v_kind_x3f_42_);
lean_dec_ref(v_metaSignature_x3f_40_);
return v___x_51_;
}
}
else
{
lean_dec(v_a_46_);
lean_dec(v_kind_x3f_42_);
lean_dec(v_colonTk_x3f_41_);
lean_dec_ref(v_metaSignature_x3f_40_);
return v___x_48_;
}
}
else
{
lean_dec(v_kind_x3f_42_);
lean_dec(v_colonTk_x3f_41_);
lean_dec_ref(v_metaSignature_x3f_40_);
lean_dec(v_declSuffix_x3f_38_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaDeclarationSignature___boxed(lean_object* v_declTk_65_, lean_object* v_declSuffix_x3f_66_, lean_object* v_declParams_67_, lean_object* v_metaSignature_x3f_68_, lean_object* v_colonTk_x3f_69_, lean_object* v_kind_x3f_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Lean_Fmt_fmtMetaDeclarationSignature(v_declTk_65_, v_declSuffix_x3f_66_, v_declParams_67_, v_metaSignature_x3f_68_, v_colonTk_x3f_69_, v_kind_x3f_70_, v_a_71_, v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec_ref(v_declParams_67_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabDeclarationSignature(lean_object* v_declTk_77_, lean_object* v_declSuffix_x3f_78_, lean_object* v_declParams_79_, lean_object* v_metaSignature_80_, lean_object* v_colonTk_x3f_81_, lean_object* v_kind_x3f_82_, lean_object* v_leTk_x3f_83_, lean_object* v_expectedType_x3f_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_Fmt_fmt(v_declTk_77_, v_a_85_, v_a_86_);
if (lean_ptr_tag(v___x_87_) == 0)
{
lean_object* v_a_88_; lean_object* v_a_89_; lean_object* v___x_90_; 
v_a_88_ = lean_ctor_get(v___x_87_, 0);
lean_inc(v_a_88_);
v_a_89_ = lean_ctor_get(v___x_87_, 1);
lean_inc(v_a_89_);
lean_dec_ref_known(v___x_87_, 2);
v___x_90_ = l_Lean_Fmt_fmt_x3f(v_declSuffix_x3f_78_, v_a_85_, v_a_89_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v_a_92_; lean_object* v___x_93_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_91_);
v_a_92_ = lean_ctor_get(v___x_90_, 1);
lean_inc(v_a_92_);
lean_dec_ref_known(v___x_90_, 2);
v___x_93_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_81_, v_a_85_, v_a_92_);
if (lean_ptr_tag(v___x_93_) == 0)
{
lean_object* v_a_94_; lean_object* v_a_95_; lean_object* v___x_96_; 
v_a_94_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_94_);
v_a_95_ = lean_ctor_get(v___x_93_, 1);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_93_, 2);
v___x_96_ = l_Lean_Fmt_fmt_x3f(v_kind_x3f_82_, v_a_85_, v_a_95_);
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v_a_98_; lean_object* v___x_99_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_a_97_);
v_a_98_ = lean_ctor_get(v___x_96_, 1);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_96_, 2);
v___x_99_ = l_Lean_Fmt_fmt_x3f(v_leTk_x3f_83_, v_a_85_, v_a_98_);
if (lean_ptr_tag(v___x_99_) == 0)
{
lean_object* v_a_100_; lean_object* v_a_101_; lean_object* v___x_102_; 
v_a_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_100_);
v_a_101_ = lean_ctor_get(v___x_99_, 1);
lean_inc(v_a_101_);
lean_dec_ref_known(v___x_99_, 2);
v___x_102_ = l_Lean_Fmt_fmt_x3f(v_expectedType_x3f_84_, v_a_85_, v_a_101_);
if (lean_ptr_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v_a_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_134_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
v_a_104_ = lean_ctor_get(v___x_102_, 1);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_102_);
if (v_isSharedCheck_134_ == 0)
{
v___x_106_ = v___x_102_;
v_isShared_107_ = v_isSharedCheck_134_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_a_104_);
lean_inc(v_a_103_);
lean_dec(v___x_102_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_134_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
uint8_t v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_132_; 
v___x_108_ = 0;
v___x_109_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_88_, v_a_91_, v___x_108_);
v___x_110_ = lean_unsigned_to_nat(1u);
v___x_111_ = lean_mk_empty_array_with_capacity(v___x_110_);
v___x_112_ = lean_array_push(v___x_111_, v___x_109_);
v___x_113_ = l_Array_append___redArg(v___x_112_, v_declParams_79_);
v___x_114_ = 1;
v___x_115_ = ((lean_object*)(l_Lean_Fmt_metaDeclarationSignature___closed__0));
v___x_116_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_113_, v___x_115_);
v___x_117_ = lean_unsigned_to_nat(2u);
v___x_118_ = lean_mk_empty_array_with_capacity(v___x_117_);
v___x_119_ = lean_array_push(v___x_118_, v___x_116_);
v___x_120_ = lean_array_push(v___x_119_, v_metaSignature_80_);
v___x_121_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_120_, v___x_114_);
lean_dec_ref(v___x_120_);
v___x_122_ = lean_unsigned_to_nat(5u);
v___x_123_ = lean_mk_empty_array_with_capacity(v___x_122_);
v___x_124_ = lean_array_push(v___x_123_, v___x_121_);
v___x_125_ = lean_array_push(v___x_124_, v_a_94_);
v___x_126_ = lean_array_push(v___x_125_, v_a_97_);
v___x_127_ = lean_array_push(v___x_126_, v_a_100_);
v___x_128_ = lean_array_push(v___x_127_, v_a_103_);
v___x_129_ = ((lean_object*)(l_Lean_Fmt_fmtElabDeclarationSignature___closed__0));
v___x_130_ = l_Lean_Fmt_Layouts_infixOperator(v___x_128_, v___x_129_);
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 0, v___x_130_);
v___x_132_ = v___x_106_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_a_104_);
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
lean_dec(v_a_100_);
lean_dec(v_a_97_);
lean_dec(v_a_94_);
lean_dec(v_a_91_);
lean_dec(v_a_88_);
lean_dec_ref(v_metaSignature_80_);
return v___x_102_;
}
}
else
{
lean_dec(v_a_97_);
lean_dec(v_a_94_);
lean_dec(v_a_91_);
lean_dec(v_a_88_);
lean_dec(v_expectedType_x3f_84_);
lean_dec_ref(v_metaSignature_80_);
return v___x_99_;
}
}
else
{
lean_dec(v_a_94_);
lean_dec(v_a_91_);
lean_dec(v_a_88_);
lean_dec(v_expectedType_x3f_84_);
lean_dec(v_leTk_x3f_83_);
lean_dec_ref(v_metaSignature_80_);
return v___x_96_;
}
}
else
{
lean_dec(v_a_91_);
lean_dec(v_a_88_);
lean_dec(v_expectedType_x3f_84_);
lean_dec(v_leTk_x3f_83_);
lean_dec(v_kind_x3f_82_);
lean_dec_ref(v_metaSignature_80_);
return v___x_93_;
}
}
else
{
lean_dec(v_a_88_);
lean_dec(v_expectedType_x3f_84_);
lean_dec(v_leTk_x3f_83_);
lean_dec(v_kind_x3f_82_);
lean_dec(v_colonTk_x3f_81_);
lean_dec_ref(v_metaSignature_80_);
return v___x_90_;
}
}
else
{
lean_dec(v_expectedType_x3f_84_);
lean_dec(v_leTk_x3f_83_);
lean_dec(v_kind_x3f_82_);
lean_dec(v_colonTk_x3f_81_);
lean_dec_ref(v_metaSignature_80_);
lean_dec(v_declSuffix_x3f_78_);
return v___x_87_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabDeclarationSignature___boxed(lean_object* v_declTk_135_, lean_object* v_declSuffix_x3f_136_, lean_object* v_declParams_137_, lean_object* v_metaSignature_138_, lean_object* v_colonTk_x3f_139_, lean_object* v_kind_x3f_140_, lean_object* v_leTk_x3f_141_, lean_object* v_expectedType_x3f_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_Fmt_fmtElabDeclarationSignature(v_declTk_135_, v_declSuffix_x3f_136_, v_declParams_137_, v_metaSignature_138_, v_colonTk_x3f_139_, v_kind_x3f_140_, v_leTk_x3f_141_, v_expectedType_x3f_142_, v_a_143_, v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec_ref(v_declParams_137_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaAssignmentDeclaration(lean_object* v_docComment_x3f_146_, lean_object* v_attributes_x3f_147_, lean_object* v_mods_148_, lean_object* v_declTk_149_, lean_object* v_declSuffix_x3f_150_, lean_object* v_declParams_151_, lean_object* v_metaSignature_152_, lean_object* v_colonTk_x3f_153_, lean_object* v_kind_x3f_154_, lean_object* v_sepTk_155_, lean_object* v_body_156_, uint8_t v_rawBody_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Lean_Fmt_fmtMetaDeclarationSignature(v_declTk_149_, v_declSuffix_x3f_150_, v_declParams_151_, v_metaSignature_152_, v_colonTk_x3f_153_, v_kind_x3f_154_, v_a_158_, v_a_159_);
if (lean_ptr_tag(v___x_160_) == 0)
{
lean_object* v_a_161_; lean_object* v_a_162_; lean_object* v___x_163_; 
v_a_161_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_a_161_);
v_a_162_ = lean_ctor_get(v___x_160_, 1);
lean_inc(v_a_162_);
lean_dec_ref_known(v___x_160_, 2);
v___x_163_ = l_Lean_Fmt_fmt(v_sepTk_155_, v_a_158_, v_a_162_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v_a_165_; lean_object* v_body_167_; lean_object* v___y_168_; lean_object* v___y_169_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_a_164_);
v_a_165_ = lean_ctor_get(v___x_163_, 1);
lean_inc(v_a_165_);
lean_dec_ref_known(v___x_163_, 2);
if (v_rawBody_157_ == 0)
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Fmt_fmt(v_body_156_, v_a_158_, v_a_165_);
if (lean_ptr_tag(v___x_173_) == 0)
{
lean_object* v_a_174_; lean_object* v_a_175_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_174_);
v_a_175_ = lean_ctor_get(v___x_173_, 1);
lean_inc(v_a_175_);
lean_dec_ref_known(v___x_173_, 2);
v_body_167_ = v_a_174_;
v___y_168_ = v_a_158_;
v___y_169_ = v_a_175_;
goto v___jp_166_;
}
else
{
lean_dec(v_a_164_);
lean_dec(v_a_161_);
lean_dec(v_attributes_x3f_147_);
lean_dec(v_docComment_x3f_146_);
return v___x_173_;
}
}
else
{
uint8_t v___x_176_; lean_object* v___x_177_; 
v___x_176_ = 0;
v___x_177_ = l_Lean_Fmt_fmtRaw(v___x_176_, v_body_156_, v_a_158_, v_a_165_);
if (lean_ptr_tag(v___x_177_) == 0)
{
lean_object* v_a_178_; lean_object* v_a_179_; 
v_a_178_ = lean_ctor_get(v___x_177_, 0);
lean_inc(v_a_178_);
v_a_179_ = lean_ctor_get(v___x_177_, 1);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_177_, 2);
v_body_167_ = v_a_178_;
v___y_168_ = v_a_158_;
v___y_169_ = v_a_179_;
goto v___jp_166_;
}
else
{
lean_dec(v_a_164_);
lean_dec(v_a_161_);
lean_dec(v_attributes_x3f_147_);
lean_dec(v_docComment_x3f_146_);
return v___x_177_;
}
}
v___jp_166_:
{
uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_170_ = 0;
v___x_171_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_161_, v_a_164_, v_body_167_, v___x_170_);
v___x_172_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_146_, v_attributes_x3f_147_, v_mods_148_, v___x_171_, v___y_168_, v___y_169_);
return v___x_172_;
}
}
else
{
lean_dec(v_a_161_);
lean_dec(v_body_156_);
lean_dec(v_attributes_x3f_147_);
lean_dec(v_docComment_x3f_146_);
return v___x_163_;
}
}
else
{
lean_dec(v_body_156_);
lean_dec(v_sepTk_155_);
lean_dec(v_attributes_x3f_147_);
lean_dec(v_docComment_x3f_146_);
return v___x_160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaAssignmentDeclaration___boxed(lean_object* v_docComment_x3f_180_, lean_object* v_attributes_x3f_181_, lean_object* v_mods_182_, lean_object* v_declTk_183_, lean_object* v_declSuffix_x3f_184_, lean_object* v_declParams_185_, lean_object* v_metaSignature_186_, lean_object* v_colonTk_x3f_187_, lean_object* v_kind_x3f_188_, lean_object* v_sepTk_189_, lean_object* v_body_190_, lean_object* v_rawBody_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
uint8_t v_rawBody_boxed_194_; lean_object* v_res_195_; 
v_rawBody_boxed_194_ = lean_unbox(v_rawBody_191_);
v_res_195_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v_docComment_x3f_180_, v_attributes_x3f_181_, v_mods_182_, v_declTk_183_, v_declSuffix_x3f_184_, v_declParams_185_, v_metaSignature_186_, v_colonTk_x3f_187_, v_kind_x3f_188_, v_sepTk_189_, v_body_190_, v_rawBody_boxed_194_, v_a_192_, v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec_ref(v_declParams_185_);
lean_dec_ref(v_mods_182_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaMatchDeclaration(lean_object* v_docComment_x3f_196_, lean_object* v_attributes_x3f_197_, lean_object* v_mods_198_, lean_object* v_declTk_199_, lean_object* v_declSuffix_x3f_200_, lean_object* v_declParams_201_, lean_object* v_metaSignature_202_, lean_object* v_colonTk_x3f_203_, lean_object* v_kind_x3f_204_, lean_object* v_matchAlts_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Lean_Fmt_fmtMetaDeclarationSignature(v_declTk_199_, v_declSuffix_x3f_200_, v_declParams_201_, v_metaSignature_202_, v_colonTk_x3f_203_, v_kind_x3f_204_, v_a_206_, v_a_207_);
if (lean_ptr_tag(v___x_208_) == 0)
{
lean_object* v_a_209_; lean_object* v_a_210_; lean_object* v___x_211_; 
v_a_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_a_209_);
v_a_210_ = lean_ctor_get(v___x_208_, 1);
lean_inc(v_a_210_);
lean_dec_ref_known(v___x_208_, 2);
v___x_211_ = l_Lean_Fmt_fmt(v_matchAlts_205_, v_a_206_, v_a_210_);
if (lean_ptr_tag(v___x_211_) == 0)
{
lean_object* v_a_212_; lean_object* v_a_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v_a_212_ = lean_ctor_get(v___x_211_, 0);
lean_inc(v_a_212_);
v_a_213_ = lean_ctor_get(v___x_211_, 1);
lean_inc(v_a_213_);
lean_dec_ref_known(v___x_211_, 2);
v___x_214_ = l_Lean_Fmt_Layouts_matchDeclaration(v_a_209_, v_a_212_);
v___x_215_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_196_, v_attributes_x3f_197_, v_mods_198_, v___x_214_, v_a_206_, v_a_213_);
return v___x_215_;
}
else
{
lean_dec(v_a_209_);
lean_dec(v_attributes_x3f_197_);
lean_dec(v_docComment_x3f_196_);
return v___x_211_;
}
}
else
{
lean_dec(v_matchAlts_205_);
lean_dec(v_attributes_x3f_197_);
lean_dec(v_docComment_x3f_196_);
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMetaMatchDeclaration___boxed(lean_object* v_docComment_x3f_216_, lean_object* v_attributes_x3f_217_, lean_object* v_mods_218_, lean_object* v_declTk_219_, lean_object* v_declSuffix_x3f_220_, lean_object* v_declParams_221_, lean_object* v_metaSignature_222_, lean_object* v_colonTk_x3f_223_, lean_object* v_kind_x3f_224_, lean_object* v_matchAlts_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l_Lean_Fmt_fmtMetaMatchDeclaration(v_docComment_x3f_216_, v_attributes_x3f_217_, v_mods_218_, v_declTk_219_, v_declSuffix_x3f_220_, v_declParams_221_, v_metaSignature_222_, v_colonTk_x3f_223_, v_kind_x3f_224_, v_matchAlts_225_, v_a_226_, v_a_227_);
lean_dec_ref(v_a_226_);
lean_dec_ref(v_declParams_221_);
lean_dec_ref(v_mods_218_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecedence(lean_object* v_x_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_239_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_x_236_);
v___x_240_ = l_Lean_Syntax_isOfKind(v_x_236_, v___x_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; lean_object* v___x_242_; 
lean_dec(v_x_236_);
v___x_241_ = l_Lean_Fmt_Error_partialFormatter;
v___x_242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v_a_238_);
return v___x_242_;
}
else
{
lean_object* v___x_243_; lean_object* v_colonTk_244_; lean_object* v___x_245_; 
v___x_243_ = lean_unsigned_to_nat(0u);
v_colonTk_244_ = l_Lean_Syntax_getArg(v_x_236_, v___x_243_);
v___x_245_ = l_Lean_Fmt_fmt(v_colonTk_244_, v_a_237_, v_a_238_);
if (lean_ptr_tag(v___x_245_) == 0)
{
lean_object* v_a_246_; lean_object* v_a_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
v_a_247_ = lean_ctor_get(v___x_245_, 1);
lean_inc(v_a_247_);
lean_dec_ref_known(v___x_245_, 2);
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = l_Lean_Syntax_getArg(v_x_236_, v___x_248_);
lean_dec(v_x_236_);
v___x_250_ = l_Lean_Fmt_fmt(v___x_249_, v_a_237_, v_a_247_);
if (lean_ptr_tag(v___x_250_) == 0)
{
lean_object* v_a_251_; lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_261_; 
v_a_251_ = lean_ctor_get(v___x_250_, 0);
v_a_252_ = lean_ctor_get(v___x_250_, 1);
v_isSharedCheck_261_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_261_ == 0)
{
v___x_254_ = v___x_250_;
v_isShared_255_ = v_isSharedCheck_261_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_inc(v_a_251_);
lean_dec(v___x_250_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_261_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_256_ = 0;
v___x_257_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_246_, v_a_251_, v___x_256_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 0, v___x_257_);
v___x_259_ = v___x_254_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_a_252_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
else
{
lean_dec(v_a_246_);
return v___x_250_;
}
}
else
{
lean_dec(v_x_236_);
return v___x_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrecedence___boxed(lean_object* v_x_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_Fmt_fmtPrecedence(v_x_262_, v_a_263_, v_a_264_);
lean_dec_ref(v_a_263_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1(){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_273_ = l_Lean_Fmt_fmtAttribute;
v___x_274_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
v___x_275_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2));
v___x_276_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrecedence___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_273_, v___x_274_, v___x_275_, v___x_276_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___boxed(lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1();
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(size_t v_sz_281_, size_t v_i_282_, lean_object* v_bs_283_){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = lean_usize_dec_lt(v_i_282_, v_sz_281_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; 
v___x_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_285_, 0, v_bs_283_);
return v___x_285_;
}
else
{
lean_object* v_v_286_; lean_object* v___x_287_; lean_object* v_bs_x27_288_; size_t v___x_289_; size_t v___x_290_; lean_object* v___x_291_; 
v_v_286_ = lean_array_uget(v_bs_283_, v_i_282_);
v___x_287_ = lean_unsigned_to_nat(0u);
v_bs_x27_288_ = lean_array_uset(v_bs_283_, v_i_282_, v___x_287_);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_add(v_i_282_, v___x_289_);
v___x_291_ = lean_array_uset(v_bs_x27_288_, v_i_282_, v_v_286_);
v_i_282_ = v___x_290_;
v_bs_283_ = v___x_291_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0___boxed(lean_object* v_sz_293_, lean_object* v_i_294_, lean_object* v_bs_295_){
_start:
{
size_t v_sz_boxed_296_; size_t v_i_boxed_297_; lean_object* v_res_298_; 
v_sz_boxed_296_ = lean_unbox_usize(v_sz_293_);
lean_dec(v_sz_293_);
v_i_boxed_297_ = lean_unbox_usize(v_i_294_);
lean_dec(v_i_294_);
v_res_298_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_boxed_296_, v_i_boxed_297_, v_bs_295_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen(lean_object* v_x_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxParen___closed__2));
lean_inc(v_x_306_);
v___x_310_ = l_Lean_Syntax_isOfKind(v_x_306_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; 
lean_dec(v_x_306_);
v___x_311_ = l_Lean_Fmt_Error_partialFormatter;
v___x_312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v_a_308_);
return v___x_312_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; size_t v_sz_316_; size_t v___x_317_; lean_object* v___x_318_; 
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = l_Lean_Syntax_getArg(v_x_306_, v___x_313_);
v___x_315_ = l_Lean_Syntax_getArgs(v___x_314_);
lean_dec(v___x_314_);
v_sz_316_ = lean_array_size(v___x_315_);
v___x_317_ = ((size_t)0ULL);
v___x_318_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_316_, v___x_317_, v___x_315_);
if (!lean_is_scalar(v___x_318_))
{
lean_object* v_val_321_; lean_object* v___x_322_; lean_object* v_lbTk_323_; lean_object* v___x_324_; 
v_val_321_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_val_321_);
lean_dec_ref_known(v___x_318_, 1);
v___x_322_ = lean_unsigned_to_nat(0u);
v_lbTk_323_ = l_Lean_Syntax_getArg(v_x_306_, v___x_322_);
v___x_324_ = l_Lean_Fmt_fmt(v_lbTk_323_, v_a_307_, v_a_308_);
if (lean_ptr_tag(v___x_324_) == 0)
{
lean_object* v_a_325_; lean_object* v_a_326_; lean_object* v___x_327_; 
v_a_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_a_325_);
v_a_326_ = lean_ctor_get(v___x_324_, 1);
lean_inc(v_a_326_);
lean_dec_ref_known(v___x_324_, 2);
v___x_327_ = l_Lean_Fmt_fmtArray___redArg(v_val_321_, v_a_307_, v_a_326_);
if (lean_ptr_tag(v___x_327_) == 0)
{
lean_object* v_a_328_; lean_object* v_a_329_; lean_object* v___x_330_; lean_object* v_rbTk_331_; lean_object* v___x_332_; 
v_a_328_ = lean_ctor_get(v___x_327_, 0);
lean_inc(v_a_328_);
v_a_329_ = lean_ctor_get(v___x_327_, 1);
lean_inc(v_a_329_);
lean_dec_ref_known(v___x_327_, 2);
v___x_330_ = lean_unsigned_to_nat(2u);
v_rbTk_331_ = l_Lean_Syntax_getArg(v_x_306_, v___x_330_);
lean_dec(v_x_306_);
v___x_332_ = l_Lean_Fmt_fmt(v_rbTk_331_, v_a_307_, v_a_329_);
if (lean_ptr_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_354_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
v_a_334_ = lean_ctor_get(v___x_332_, 1);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_354_ == 0)
{
v___x_336_ = v___x_332_;
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_inc(v_a_333_);
lean_dec(v___x_332_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v_args_339_; lean_object* v___x_345_; uint8_t v___x_346_; 
v___x_345_ = lean_array_get_size(v_a_328_);
v___x_346_ = lean_nat_dec_lt(v___x_313_, v___x_345_);
if (v___x_346_ == 0)
{
v_args_339_ = v_a_328_;
goto v___jp_338_;
}
else
{
uint8_t v___x_347_; 
v___x_347_ = lean_nat_dec_lt(v___x_322_, v___x_345_);
if (v___x_347_ == 0)
{
v_args_339_ = v_a_328_;
goto v___jp_338_;
}
else
{
lean_object* v_xs_348_; lean_object* v_v_349_; lean_object* v___x_350_; lean_object* v_xs_x27_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v_xs_348_ = lean_ensure_exclusive_array(v_a_328_);
v_v_349_ = lean_array_fget_borrowed(v_xs_348_, v___x_322_);
v___x_350_ = lean_box(0);
v_xs_x27_351_ = lean_array_fset_exclusive_no_dec(v_xs_348_, v___x_322_, v___x_350_);
v___x_352_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_349_);
v___x_353_ = lean_array_fset(v_xs_x27_351_, v___x_322_, v___x_352_);
v_args_339_ = v___x_353_;
goto v___jp_338_;
}
}
v___jp_338_:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_340_ = l_Lean_Fmt_Layouts_fill(v_args_339_);
lean_dec_ref(v_args_339_);
v___x_341_ = l_Lean_Fmt_Layouts_parens(v_a_325_, v___x_340_, v_a_333_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v___x_341_);
v___x_343_ = v___x_336_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_a_334_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
}
else
{
lean_dec(v_a_328_);
lean_dec(v_a_325_);
return v___x_332_;
}
}
else
{
lean_object* v_a_355_; lean_object* v_a_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_363_; 
lean_dec(v_a_325_);
lean_dec(v_x_306_);
v_a_355_ = lean_ctor_get(v___x_327_, 0);
v_a_356_ = lean_ctor_get(v___x_327_, 1);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_327_);
if (v_isSharedCheck_363_ == 0)
{
v___x_358_ = v___x_327_;
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_a_356_);
lean_inc(v_a_355_);
lean_dec(v___x_327_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_361_; 
if (v_isShared_359_ == 0)
{
v___x_361_ = v___x_358_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_a_355_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_a_356_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
else
{
lean_dec(v_val_321_);
lean_dec(v_x_306_);
return v___x_324_;
}
}
else
{
lean_object* v___x_319_; lean_object* v___x_320_; 
lean_dec(v_x_306_);
v___x_319_ = l_Lean_Fmt_Error_partialFormatter;
v___x_320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v_a_308_);
return v___x_320_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen___boxed(lean_object* v_x_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_Fmt_fmtSyntaxParen(v_x_364_, v_a_365_, v_a_366_);
lean_dec_ref(v_a_365_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1(){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = l_Lean_Fmt_fmtAttribute;
v___x_375_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxParen___closed__2));
v___x_376_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1));
v___x_377_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_374_, v___x_375_, v___x_376_, v___x_377_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___boxed(lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1();
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat(lean_object* v_x_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_411_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__1));
lean_inc(v_x_391_);
v___x_412_ = l_Lean_Syntax_isOfKind(v_x_391_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec(v_x_391_);
v___x_413_ = l_Lean_Fmt_Error_partialFormatter;
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v_a_393_);
return v___x_414_;
}
else
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v_prec_x3f_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_415_ = lean_unsigned_to_nat(0u);
v___x_416_ = l_Lean_Syntax_getArg(v_x_391_, v___x_415_);
v___x_435_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_416_);
v___x_436_ = l_Lean_Syntax_isOfKind(v___x_416_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec(v___x_416_);
lean_dec(v_x_391_);
v___x_437_ = l_Lean_Fmt_Error_partialFormatter;
v___x_438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
lean_ctor_set(v___x_438_, 1, v_a_393_);
return v___x_438_;
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_439_ = lean_unsigned_to_nat(1u);
v___x_440_ = l_Lean_Syntax_getArg(v_x_391_, v___x_439_);
lean_dec(v_x_391_);
v___x_441_ = l_Lean_Syntax_isNone(v___x_440_);
if (v___x_441_ == 0)
{
uint8_t v___x_442_; 
lean_inc(v___x_440_);
v___x_442_ = l_Lean_Syntax_matchesNull(v___x_440_, v___x_439_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; 
lean_dec(v___x_440_);
lean_dec(v___x_416_);
v___x_443_ = l_Lean_Fmt_Error_partialFormatter;
v___x_444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_443_);
lean_ctor_set(v___x_444_, 1, v_a_393_);
return v___x_444_;
}
else
{
lean_object* v_prec_x3f_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v_prec_x3f_445_ = l_Lean_Syntax_getArg(v___x_440_, v___x_415_);
lean_dec(v___x_440_);
v___x_446_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_445_);
v___x_447_ = l_Lean_Syntax_isOfKind(v_prec_x3f_445_, v___x_446_);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; lean_object* v___x_449_; 
lean_dec(v_prec_x3f_445_);
lean_dec(v___x_416_);
v___x_448_ = l_Lean_Fmt_Error_partialFormatter;
v___x_449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
lean_ctor_set(v___x_449_, 1, v_a_393_);
return v___x_449_;
}
else
{
lean_object* v___x_450_; 
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v_prec_x3f_445_);
v_prec_x3f_418_ = v___x_450_;
v___y_419_ = v_a_392_;
v___y_420_ = v_a_393_;
goto v___jp_417_;
}
}
}
else
{
lean_object* v___x_451_; 
lean_dec(v___x_440_);
v___x_451_ = lean_box(0);
v_prec_x3f_418_ = v___x_451_;
v___y_419_ = v_a_392_;
v___y_420_ = v_a_393_;
goto v___jp_417_;
}
}
v___jp_417_:
{
lean_object* v___x_421_; 
v___x_421_ = l_Lean_Fmt_fmt(v___x_416_, v___y_419_, v___y_420_);
if (lean_ptr_tag(v___x_421_) == 0)
{
if (!lean_is_scalar(v_prec_x3f_418_))
{
lean_object* v_a_425_; lean_object* v_a_426_; lean_object* v_val_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_434_; 
v_a_425_ = lean_ctor_get(v___x_421_, 0);
lean_inc(v_a_425_);
v_a_426_ = lean_ctor_get(v___x_421_, 1);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_421_, 2);
v_val_427_ = lean_ctor_get(v_prec_x3f_418_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v_prec_x3f_418_);
if (v_isSharedCheck_434_ == 0)
{
v___x_429_ = v_prec_x3f_418_;
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_val_427_);
lean_dec(v_prec_x3f_418_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_432_; 
if (v_isShared_430_ == 0)
{
v___x_432_ = v___x_429_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_val_427_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
v___y_395_ = v___y_419_;
v___y_396_ = v_a_425_;
v___y_397_ = v_a_426_;
v___y_398_ = v___x_432_;
goto v___jp_394_;
}
}
}
else
{
lean_object* v_a_422_; lean_object* v_a_423_; lean_object* v___x_424_; 
v_a_422_ = lean_ctor_get(v___x_421_, 0);
lean_inc(v_a_422_);
v_a_423_ = lean_ctor_get(v___x_421_, 1);
lean_inc(v_a_423_);
lean_dec_ref_known(v___x_421_, 2);
v___x_424_ = lean_box(0);
v___y_395_ = v___y_419_;
v___y_396_ = v_a_422_;
v___y_397_ = v_a_423_;
v___y_398_ = v___x_424_;
goto v___jp_394_;
}
}
else
{
lean_dec(v_prec_x3f_418_);
return v___x_421_;
}
}
}
v___jp_394_:
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_Fmt_fmt_x3f(v___y_398_, v___y_395_, v___y_397_);
if (lean_ptr_tag(v___x_399_) == 0)
{
lean_object* v_a_400_; lean_object* v_a_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_410_; 
v_a_400_ = lean_ctor_get(v___x_399_, 0);
v_a_401_ = lean_ctor_get(v___x_399_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_399_);
if (v_isSharedCheck_410_ == 0)
{
v___x_403_ = v___x_399_;
v_isShared_404_ = v_isSharedCheck_410_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_a_401_);
lean_inc(v_a_400_);
lean_dec(v___x_399_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_410_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
uint8_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v___x_405_ = 0;
v___x_406_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_396_, v_a_400_, v___x_405_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_406_);
v___x_408_ = v___x_403_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_a_401_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
else
{
lean_dec_ref(v___y_396_);
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat___boxed(lean_object* v_x_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Lean_Fmt_fmtSyntaxCat(v_x_452_, v_a_453_, v_a_454_);
lean_dec_ref(v_a_453_);
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1(){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_462_ = l_Lean_Fmt_fmtAttribute;
v___x_463_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__1));
v___x_464_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1));
v___x_465_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxCat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_462_, v___x_463_, v___x_464_, v___x_465_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___boxed(lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1();
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary(lean_object* v_x_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_479_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnary___closed__1));
lean_inc(v_x_476_);
v___x_480_ = l_Lean_Syntax_isOfKind(v_x_476_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; 
lean_dec(v_x_476_);
v___x_481_ = l_Lean_Fmt_Error_partialFormatter;
v___x_482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
lean_ctor_set(v___x_482_, 1, v_a_478_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_483_ = lean_unsigned_to_nat(0u);
v___x_484_ = l_Lean_Syntax_getArg(v_x_476_, v___x_483_);
v___x_485_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_484_);
v___x_486_ = l_Lean_Syntax_isOfKind(v___x_484_, v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; 
lean_dec(v___x_484_);
lean_dec(v_x_476_);
v___x_487_ = l_Lean_Fmt_Error_partialFormatter;
v___x_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_487_);
lean_ctor_set(v___x_488_, 1, v_a_478_);
return v___x_488_;
}
else
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; size_t v_sz_492_; size_t v___x_493_; lean_object* v___x_494_; 
v___x_489_ = lean_unsigned_to_nat(2u);
v___x_490_ = l_Lean_Syntax_getArg(v_x_476_, v___x_489_);
v___x_491_ = l_Lean_Syntax_getArgs(v___x_490_);
lean_dec(v___x_490_);
v_sz_492_ = lean_array_size(v___x_491_);
v___x_493_ = ((size_t)0ULL);
v___x_494_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_492_, v___x_493_, v___x_491_);
if (!lean_is_scalar(v___x_494_))
{
lean_object* v_val_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_543_; 
v_val_497_ = lean_ctor_get(v___x_494_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_494_);
if (v_isSharedCheck_543_ == 0)
{
v___x_499_ = v___x_494_;
v_isShared_500_ = v_isSharedCheck_543_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_val_497_);
lean_dec(v___x_494_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_543_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Fmt_fmt(v___x_484_, v_a_477_, v_a_478_);
if (lean_ptr_tag(v___x_501_) == 0)
{
lean_object* v_a_502_; lean_object* v_a_503_; lean_object* v___x_504_; lean_object* v_lbTk_505_; lean_object* v___x_506_; 
v_a_502_ = lean_ctor_get(v___x_501_, 0);
lean_inc(v_a_502_);
v_a_503_ = lean_ctor_get(v___x_501_, 1);
lean_inc(v_a_503_);
lean_dec_ref_known(v___x_501_, 2);
v___x_504_ = lean_unsigned_to_nat(1u);
v_lbTk_505_ = l_Lean_Syntax_getArg(v_x_476_, v___x_504_);
v___x_506_ = l_Lean_Fmt_fmt(v_lbTk_505_, v_a_477_, v_a_503_);
if (lean_ptr_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v_a_508_; lean_object* v___x_509_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_a_507_);
v_a_508_ = lean_ctor_get(v___x_506_, 1);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_506_, 2);
v___x_509_ = l_Lean_Fmt_fmtArray___redArg(v_val_497_, v_a_477_, v_a_508_);
if (lean_ptr_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v_a_511_; lean_object* v___x_512_; lean_object* v_rbTk_513_; lean_object* v___x_514_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_a_510_);
v_a_511_ = lean_ctor_get(v___x_509_, 1);
lean_inc(v_a_511_);
lean_dec_ref_known(v___x_509_, 2);
v___x_512_ = lean_unsigned_to_nat(3u);
v_rbTk_513_ = l_Lean_Syntax_getArg(v_x_476_, v___x_512_);
lean_dec(v_x_476_);
v___x_514_ = l_Lean_Fmt_fmt(v_rbTk_513_, v_a_477_, v_a_511_);
if (lean_ptr_tag(v___x_514_) == 0)
{
lean_object* v_a_515_; lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_533_; 
v_a_515_ = lean_ctor_get(v___x_514_, 0);
v_a_516_ = lean_ctor_get(v___x_514_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_514_);
if (v_isSharedCheck_533_ == 0)
{
v___x_518_ = v___x_514_;
v_isShared_519_ = v_isSharedCheck_533_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_inc(v_a_515_);
lean_dec(v___x_514_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_533_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_525_; 
v___x_520_ = lean_mk_empty_array_with_capacity(v___x_489_);
v___x_521_ = lean_array_push(v___x_520_, v_a_502_);
v___x_522_ = lean_array_push(v___x_521_, v_a_507_);
v___x_523_ = l_Lean_Fmt_Layouts_atomic(v___x_522_);
lean_dec_ref(v___x_522_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 0, v_a_510_);
v___x_525_ = v___x_499_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_a_510_);
v___x_525_ = v_reuseFailAlloc_532_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_530_; 
v___x_526_ = lean_mk_empty_array_with_capacity(v___x_504_);
v___x_527_ = lean_array_push(v___x_526_, v___x_525_);
v___x_528_ = l_Lean_Fmt_Layouts_metaApplication(v___x_523_, v___x_527_, v_a_515_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_528_);
v___x_530_ = v___x_518_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_a_516_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
}
}
else
{
lean_dec(v_a_510_);
lean_dec(v_a_507_);
lean_dec(v_a_502_);
lean_del_object(v___x_499_);
return v___x_514_;
}
}
else
{
lean_object* v_a_534_; lean_object* v_a_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_542_; 
lean_dec(v_a_507_);
lean_dec(v_a_502_);
lean_del_object(v___x_499_);
lean_dec(v_x_476_);
v_a_534_ = lean_ctor_get(v___x_509_, 0);
v_a_535_ = lean_ctor_get(v___x_509_, 1);
v_isSharedCheck_542_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_542_ == 0)
{
v___x_537_ = v___x_509_;
v_isShared_538_ = v_isSharedCheck_542_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_a_535_);
lean_inc(v_a_534_);
lean_dec(v___x_509_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_542_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_540_; 
if (v_isShared_538_ == 0)
{
v___x_540_ = v___x_537_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_a_534_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v_a_535_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
}
}
else
{
lean_dec(v_a_502_);
lean_del_object(v___x_499_);
lean_dec(v_val_497_);
lean_dec(v_x_476_);
return v___x_506_;
}
}
else
{
lean_del_object(v___x_499_);
lean_dec(v_val_497_);
lean_dec(v_x_476_);
return v___x_501_;
}
}
}
else
{
lean_object* v___x_495_; lean_object* v___x_496_; 
lean_dec(v___x_484_);
lean_dec(v_x_476_);
v___x_495_ = l_Lean_Fmt_Error_partialFormatter;
v___x_496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
lean_ctor_set(v___x_496_, 1, v_a_478_);
return v___x_496_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary___boxed(lean_object* v_x_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Lean_Fmt_fmtSyntaxUnary(v_x_544_, v_a_545_, v_a_546_);
lean_dec_ref(v_a_545_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1(){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_554_ = l_Lean_Fmt_fmtAttribute;
v___x_555_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnary___closed__1));
v___x_556_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1));
v___x_557_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxUnary___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_554_, v___x_555_, v___x_556_, v___x_557_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___boxed(lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1();
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary(lean_object* v_x_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_571_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxBinary___closed__1));
lean_inc(v_x_568_);
v___x_572_ = l_Lean_Syntax_isOfKind(v_x_568_, v___x_571_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; lean_object* v___x_574_; 
lean_dec(v_x_568_);
v___x_573_ = l_Lean_Fmt_Error_partialFormatter;
v___x_574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
lean_ctor_set(v___x_574_, 1, v_a_570_);
return v___x_574_;
}
else
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = l_Lean_Syntax_getArg(v_x_568_, v___x_575_);
v___x_577_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_576_);
v___x_578_ = l_Lean_Syntax_isOfKind(v___x_576_, v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec(v___x_576_);
lean_dec(v_x_568_);
v___x_579_ = l_Lean_Fmt_Error_partialFormatter;
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v_a_570_);
return v___x_580_;
}
else
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; size_t v_sz_584_; size_t v___x_585_; lean_object* v___x_586_; 
v___x_581_ = lean_unsigned_to_nat(2u);
v___x_582_ = l_Lean_Syntax_getArg(v_x_568_, v___x_581_);
v___x_583_ = l_Lean_Syntax_getArgs(v___x_582_);
lean_dec(v___x_582_);
v_sz_584_ = lean_array_size(v___x_583_);
v___x_585_ = ((size_t)0ULL);
v___x_586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_584_, v___x_585_, v___x_583_);
if (!lean_is_scalar(v___x_586_))
{
lean_object* v_val_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_670_; 
v_val_589_ = lean_ctor_get(v___x_586_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_586_);
if (v_isSharedCheck_670_ == 0)
{
v___x_591_ = v___x_586_;
v_isShared_592_ = v_isSharedCheck_670_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_val_589_);
lean_dec(v___x_586_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_670_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; size_t v_sz_596_; lean_object* v___x_597_; 
v___x_593_ = lean_unsigned_to_nat(4u);
v___x_594_ = l_Lean_Syntax_getArg(v_x_568_, v___x_593_);
v___x_595_ = l_Lean_Syntax_getArgs(v___x_594_);
lean_dec(v___x_594_);
v_sz_596_ = lean_array_size(v___x_595_);
v___x_597_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_596_, v___x_585_, v___x_595_);
if (!lean_is_scalar(v___x_597_))
{
lean_object* v_val_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_669_; 
v_val_600_ = lean_ctor_get(v___x_597_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_669_ == 0)
{
v___x_602_ = v___x_597_;
v_isShared_603_ = v_isSharedCheck_669_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_val_600_);
lean_dec(v___x_597_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_669_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; 
v___x_604_ = l_Lean_Fmt_fmt(v___x_576_, v_a_569_, v_a_570_);
if (lean_ptr_tag(v___x_604_) == 0)
{
lean_object* v_a_605_; lean_object* v_a_606_; lean_object* v___x_607_; lean_object* v_lbTk_608_; lean_object* v___x_609_; 
v_a_605_ = lean_ctor_get(v___x_604_, 0);
lean_inc(v_a_605_);
v_a_606_ = lean_ctor_get(v___x_604_, 1);
lean_inc(v_a_606_);
lean_dec_ref_known(v___x_604_, 2);
v___x_607_ = lean_unsigned_to_nat(1u);
v_lbTk_608_ = l_Lean_Syntax_getArg(v_x_568_, v___x_607_);
v___x_609_ = l_Lean_Fmt_fmt(v_lbTk_608_, v_a_569_, v_a_606_);
if (lean_ptr_tag(v___x_609_) == 0)
{
lean_object* v_a_610_; lean_object* v_a_611_; lean_object* v___x_612_; 
v_a_610_ = lean_ctor_get(v___x_609_, 0);
lean_inc(v_a_610_);
v_a_611_ = lean_ctor_get(v___x_609_, 1);
lean_inc(v_a_611_);
lean_dec_ref_known(v___x_609_, 2);
v___x_612_ = l_Lean_Fmt_fmtArray___redArg(v_val_589_, v_a_569_, v_a_611_);
if (lean_ptr_tag(v___x_612_) == 0)
{
lean_object* v_a_613_; lean_object* v_a_614_; lean_object* v___x_615_; lean_object* v_commaTk_616_; lean_object* v___x_617_; 
v_a_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_a_613_);
v_a_614_ = lean_ctor_get(v___x_612_, 1);
lean_inc(v_a_614_);
lean_dec_ref_known(v___x_612_, 2);
v___x_615_ = lean_unsigned_to_nat(3u);
v_commaTk_616_ = l_Lean_Syntax_getArg(v_x_568_, v___x_615_);
v___x_617_ = l_Lean_Fmt_fmt(v_commaTk_616_, v_a_569_, v_a_614_);
if (lean_ptr_tag(v___x_617_) == 0)
{
lean_object* v_a_618_; lean_object* v_a_619_; lean_object* v___x_620_; 
v_a_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_a_618_);
v_a_619_ = lean_ctor_get(v___x_617_, 1);
lean_inc(v_a_619_);
lean_dec_ref_known(v___x_617_, 2);
v___x_620_ = l_Lean_Fmt_fmtArray___redArg(v_val_600_, v_a_569_, v_a_619_);
if (lean_ptr_tag(v___x_620_) == 0)
{
lean_object* v_a_621_; lean_object* v_a_622_; lean_object* v___x_623_; lean_object* v_rbTk_624_; lean_object* v___x_625_; 
v_a_621_ = lean_ctor_get(v___x_620_, 0);
lean_inc(v_a_621_);
v_a_622_ = lean_ctor_get(v___x_620_, 1);
lean_inc(v_a_622_);
lean_dec_ref_known(v___x_620_, 2);
v___x_623_ = lean_unsigned_to_nat(5u);
v_rbTk_624_ = l_Lean_Syntax_getArg(v_x_568_, v___x_623_);
lean_dec(v_x_568_);
v___x_625_ = l_Lean_Fmt_fmt(v_rbTk_624_, v_a_569_, v_a_622_);
if (lean_ptr_tag(v___x_625_) == 0)
{
lean_object* v_a_626_; lean_object* v_a_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_650_; 
v_a_626_ = lean_ctor_get(v___x_625_, 0);
v_a_627_ = lean_ctor_get(v___x_625_, 1);
v_isSharedCheck_650_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_650_ == 0)
{
v___x_629_ = v___x_625_;
v_isShared_630_ = v_isSharedCheck_650_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_a_627_);
lean_inc(v_a_626_);
lean_dec(v___x_625_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_650_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_631_ = lean_mk_empty_array_with_capacity(v___x_581_);
v___x_632_ = lean_array_push(v___x_631_, v_a_605_);
v___x_633_ = lean_array_push(v___x_632_, v_a_610_);
v___x_634_ = l_Lean_Fmt_Layouts_atomic(v___x_633_);
lean_dec_ref(v___x_633_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 0, v_a_613_);
v___x_636_ = v___x_602_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_a_613_);
v___x_636_ = v_reuseFailAlloc_649_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_object* v___x_638_; 
if (v_isShared_592_ == 0)
{
lean_ctor_set_tag(v___x_591_, 0);
lean_ctor_set(v___x_591_, 0, v_a_618_);
v___x_638_ = v___x_591_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_a_618_);
v___x_638_ = v_reuseFailAlloc_648_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_639_, 0, v_a_621_);
v___x_640_ = lean_mk_empty_array_with_capacity(v___x_615_);
v___x_641_ = lean_array_push(v___x_640_, v___x_636_);
v___x_642_ = lean_array_push(v___x_641_, v___x_638_);
v___x_643_ = lean_array_push(v___x_642_, v___x_639_);
v___x_644_ = l_Lean_Fmt_Layouts_metaApplication(v___x_634_, v___x_643_, v_a_626_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 0, v___x_644_);
v___x_646_ = v___x_629_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_a_627_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
}
}
else
{
lean_dec(v_a_621_);
lean_dec(v_a_618_);
lean_dec(v_a_613_);
lean_dec(v_a_610_);
lean_dec(v_a_605_);
lean_del_object(v___x_602_);
lean_del_object(v___x_591_);
return v___x_625_;
}
}
else
{
lean_object* v_a_651_; lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_659_; 
lean_dec(v_a_618_);
lean_dec(v_a_613_);
lean_dec(v_a_610_);
lean_dec(v_a_605_);
lean_del_object(v___x_602_);
lean_del_object(v___x_591_);
lean_dec(v_x_568_);
v_a_651_ = lean_ctor_get(v___x_620_, 0);
v_a_652_ = lean_ctor_get(v___x_620_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_620_);
if (v_isSharedCheck_659_ == 0)
{
v___x_654_ = v___x_620_;
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_inc(v_a_651_);
lean_dec(v___x_620_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_657_; 
if (v_isShared_655_ == 0)
{
v___x_657_ = v___x_654_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_a_651_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v_a_652_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
else
{
lean_dec(v_a_613_);
lean_dec(v_a_610_);
lean_dec(v_a_605_);
lean_del_object(v___x_602_);
lean_dec(v_val_600_);
lean_del_object(v___x_591_);
lean_dec(v_x_568_);
return v___x_617_;
}
}
else
{
lean_object* v_a_660_; lean_object* v_a_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_668_; 
lean_dec(v_a_610_);
lean_dec(v_a_605_);
lean_del_object(v___x_602_);
lean_dec(v_val_600_);
lean_del_object(v___x_591_);
lean_dec(v_x_568_);
v_a_660_ = lean_ctor_get(v___x_612_, 0);
v_a_661_ = lean_ctor_get(v___x_612_, 1);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_612_);
if (v_isSharedCheck_668_ == 0)
{
v___x_663_ = v___x_612_;
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_a_661_);
lean_inc(v_a_660_);
lean_dec(v___x_612_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_666_; 
if (v_isShared_664_ == 0)
{
v___x_666_ = v___x_663_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_a_660_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_a_661_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
lean_dec(v_a_605_);
lean_del_object(v___x_602_);
lean_dec(v_val_600_);
lean_del_object(v___x_591_);
lean_dec(v_val_589_);
lean_dec(v_x_568_);
return v___x_609_;
}
}
else
{
lean_del_object(v___x_602_);
lean_dec(v_val_600_);
lean_del_object(v___x_591_);
lean_dec(v_val_589_);
lean_dec(v_x_568_);
return v___x_604_;
}
}
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; 
lean_del_object(v___x_591_);
lean_dec(v_val_589_);
lean_dec(v___x_576_);
lean_dec(v_x_568_);
v___x_598_ = l_Lean_Fmt_Error_partialFormatter;
v___x_599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_598_);
lean_ctor_set(v___x_599_, 1, v_a_570_);
return v___x_599_;
}
}
}
else
{
lean_object* v___x_587_; lean_object* v___x_588_; 
lean_dec(v___x_576_);
lean_dec(v_x_568_);
v___x_587_ = l_Lean_Fmt_Error_partialFormatter;
v___x_588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
lean_ctor_set(v___x_588_, 1, v_a_570_);
return v___x_588_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary___boxed(lean_object* v_x_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Lean_Fmt_fmtSyntaxBinary(v_x_671_, v_a_672_, v_a_673_);
lean_dec_ref(v_a_672_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1(){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_681_ = l_Lean_Fmt_fmtAttribute;
v___x_682_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxBinary___closed__1));
v___x_683_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1));
v___x_684_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxBinary___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_681_, v___x_682_, v___x_683_, v___x_684_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___boxed(lean_object* v_a_687_){
_start:
{
lean_object* v_res_688_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1();
v_res_688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_688_, 0, _res.v0);
}
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy(lean_object* v_x_700_, lean_object* v_a_701_, lean_object* v_a_702_){
_start:
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__1));
lean_inc(v_x_700_);
v___x_704_ = l_Lean_Syntax_isOfKind(v_x_700_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; 
lean_dec(v_x_700_);
v___x_705_ = l_Lean_Fmt_Error_partialFormatter;
v___x_706_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
lean_ctor_set(v___x_706_, 1, v_a_702_);
return v___x_706_;
}
else
{
lean_object* v___x_707_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___x_768_; lean_object* v___x_769_; size_t v_sz_770_; size_t v___x_771_; lean_object* v___x_772_; 
v___x_707_ = lean_unsigned_to_nat(1u);
v___x_768_ = l_Lean_Syntax_getArg(v_x_700_, v___x_707_);
v___x_769_ = l_Lean_Syntax_getArgs(v___x_768_);
lean_dec(v___x_768_);
v_sz_770_ = lean_array_size(v___x_769_);
v___x_771_ = ((size_t)0ULL);
v___x_772_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_770_, v___x_771_, v___x_769_);
if (!lean_is_scalar(v___x_772_))
{
lean_object* v_val_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_857_; 
v_val_775_ = lean_ctor_get(v___x_772_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_857_ == 0)
{
v___x_777_ = v___x_772_;
v_isShared_778_ = v_isSharedCheck_857_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_val_775_);
lean_dec(v___x_772_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_857_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_779_ = lean_unsigned_to_nat(3u);
v___x_780_ = l_Lean_Syntax_getArg(v_x_700_, v___x_779_);
v___x_781_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_780_);
v___x_782_ = l_Lean_Syntax_isOfKind(v___x_780_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec(v___x_780_);
lean_del_object(v___x_777_);
lean_dec(v_val_775_);
lean_dec(v_x_700_);
v___x_783_ = l_Lean_Fmt_Error_partialFormatter;
v___x_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v_a_702_);
return v___x_784_;
}
else
{
lean_object* v___x_785_; lean_object* v_lbTk_786_; lean_object* v___x_787_; lean_object* v_comma_u2081Tk_788_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v_comma_u2083Tk_x3f_792_; lean_object* v_allowTrailingSepTk_x3f_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v_comma_u2082Tk_x3f_825_; lean_object* v_sepParserArgs_x3f_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v___x_844_; 
v___x_785_ = lean_unsigned_to_nat(0u);
v_lbTk_786_ = l_Lean_Syntax_getArg(v_x_700_, v___x_785_);
v___x_787_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_788_ = l_Lean_Syntax_getArg(v_x_700_, v___x_787_);
v___x_842_ = lean_unsigned_to_nat(4u);
v___x_843_ = l_Lean_Syntax_getArg(v_x_700_, v___x_842_);
v___x_844_ = l_Lean_Syntax_isNone(v___x_843_);
if (v___x_844_ == 0)
{
uint8_t v___x_845_; 
lean_inc(v___x_843_);
v___x_845_ = l_Lean_Syntax_matchesNull(v___x_843_, v___x_787_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; lean_object* v___x_847_; 
lean_dec(v___x_843_);
lean_dec(v_comma_u2081Tk_788_);
lean_dec(v_lbTk_786_);
lean_dec(v___x_780_);
lean_del_object(v___x_777_);
lean_dec(v_val_775_);
lean_dec(v_x_700_);
v___x_846_ = l_Lean_Fmt_Error_partialFormatter;
v___x_847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
lean_ctor_set(v___x_847_, 1, v_a_702_);
return v___x_847_;
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; size_t v_sz_850_; lean_object* v___x_851_; 
v___x_848_ = l_Lean_Syntax_getArg(v___x_843_, v___x_707_);
v___x_849_ = l_Lean_Syntax_getArgs(v___x_848_);
lean_dec(v___x_848_);
v_sz_850_ = lean_array_size(v___x_849_);
v___x_851_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_850_, v___x_771_, v___x_849_);
if (!lean_is_scalar(v___x_851_))
{
lean_object* v_comma_u2082Tk_x3f_854_; lean_object* v___x_855_; 
v_comma_u2082Tk_x3f_854_ = l_Lean_Syntax_getArg(v___x_843_, v___x_785_);
lean_dec(v___x_843_);
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v_comma_u2082Tk_x3f_854_);
v_comma_u2082Tk_x3f_825_ = v___x_855_;
v_sepParserArgs_x3f_826_ = v___x_851_;
v___y_827_ = v_a_701_;
v___y_828_ = v_a_702_;
goto v___jp_824_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; 
lean_dec(v___x_843_);
lean_dec(v_comma_u2081Tk_788_);
lean_dec(v_lbTk_786_);
lean_dec(v___x_780_);
lean_del_object(v___x_777_);
lean_dec(v_val_775_);
lean_dec(v_x_700_);
v___x_852_ = l_Lean_Fmt_Error_partialFormatter;
v___x_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
lean_ctor_set(v___x_853_, 1, v_a_702_);
return v___x_853_;
}
}
}
else
{
lean_object* v___x_856_; 
lean_dec(v___x_843_);
v___x_856_ = lean_box(0);
v_comma_u2082Tk_x3f_825_ = v___x_856_;
v_sepParserArgs_x3f_826_ = v___x_856_;
v___y_827_ = v_a_701_;
v___y_828_ = v_a_702_;
goto v___jp_824_;
}
v___jp_789_:
{
lean_object* v___x_796_; 
v___x_796_ = l_Lean_Fmt_fmt(v_lbTk_786_, v___y_794_, v___y_795_);
if (lean_ptr_tag(v___x_796_) == 0)
{
lean_object* v_a_797_; lean_object* v_a_798_; lean_object* v___x_799_; 
v_a_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_a_797_);
v_a_798_ = lean_ctor_get(v___x_796_, 1);
lean_inc(v_a_798_);
lean_dec_ref_known(v___x_796_, 2);
v___x_799_ = l_Lean_Fmt_fmtArray___redArg(v_val_775_, v___y_794_, v_a_798_);
if (lean_ptr_tag(v___x_799_) == 0)
{
lean_object* v_a_800_; lean_object* v_a_801_; lean_object* v___x_802_; 
v_a_800_ = lean_ctor_get(v___x_799_, 0);
lean_inc(v_a_800_);
v_a_801_ = lean_ctor_get(v___x_799_, 1);
lean_inc(v_a_801_);
lean_dec_ref_known(v___x_799_, 2);
v___x_802_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_788_, v___y_794_, v_a_801_);
if (lean_ptr_tag(v___x_802_) == 0)
{
lean_object* v_a_803_; lean_object* v_a_804_; lean_object* v___x_805_; 
v_a_803_ = lean_ctor_get(v___x_802_, 0);
lean_inc(v_a_803_);
v_a_804_ = lean_ctor_get(v___x_802_, 1);
lean_inc(v_a_804_);
lean_dec_ref_known(v___x_802_, 2);
v___x_805_ = l_Lean_Fmt_fmt(v___x_780_, v___y_794_, v_a_804_);
if (lean_ptr_tag(v___x_805_) == 0)
{
lean_object* v_a_806_; lean_object* v_a_807_; lean_object* v___x_808_; 
v_a_806_ = lean_ctor_get(v___x_805_, 0);
lean_inc(v_a_806_);
v_a_807_ = lean_ctor_get(v___x_805_, 1);
lean_inc(v_a_807_);
lean_dec_ref_known(v___x_805_, 2);
v___x_808_ = l_Lean_Fmt_fmt_x3f(v___y_790_, v___y_794_, v_a_807_);
if (lean_ptr_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v_a_810_; lean_object* v___x_811_; lean_object* v_rbTk_812_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
lean_inc(v_a_809_);
v_a_810_ = lean_ctor_get(v___x_808_, 1);
lean_inc(v_a_810_);
lean_dec_ref_known(v___x_808_, 2);
v___x_811_ = lean_unsigned_to_nat(6u);
v_rbTk_812_ = l_Lean_Syntax_getArg(v_x_700_, v___x_811_);
lean_dec(v_x_700_);
if (!lean_is_scalar(v___y_791_))
{
lean_object* v_val_814_; 
v_val_814_ = lean_ctor_get(v___y_791_, 0);
lean_inc(v_val_814_);
lean_dec_ref_known(v___y_791_, 1);
v___y_709_ = v_rbTk_812_;
v___y_710_ = v_comma_u2083Tk_x3f_792_;
v___y_711_ = v_a_803_;
v___y_712_ = v___y_794_;
v___y_713_ = v_a_797_;
v___y_714_ = v_a_810_;
v___y_715_ = v_allowTrailingSepTk_x3f_793_;
v___y_716_ = v_a_809_;
v___y_717_ = v_a_800_;
v___y_718_ = v_a_806_;
v___y_719_ = v_val_814_;
goto v___jp_708_;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__4));
v___y_709_ = v_rbTk_812_;
v___y_710_ = v_comma_u2083Tk_x3f_792_;
v___y_711_ = v_a_803_;
v___y_712_ = v___y_794_;
v___y_713_ = v_a_797_;
v___y_714_ = v_a_810_;
v___y_715_ = v_allowTrailingSepTk_x3f_793_;
v___y_716_ = v_a_809_;
v___y_717_ = v_a_800_;
v___y_718_ = v_a_806_;
v___y_719_ = v___x_813_;
goto v___jp_708_;
}
}
else
{
lean_dec(v_a_806_);
lean_dec(v_a_803_);
lean_dec(v_a_800_);
lean_dec(v_a_797_);
lean_dec(v_allowTrailingSepTk_x3f_793_);
lean_dec(v_comma_u2083Tk_x3f_792_);
lean_dec(v___y_791_);
lean_dec(v_x_700_);
return v___x_808_;
}
}
else
{
lean_dec(v_a_803_);
lean_dec(v_a_800_);
lean_dec(v_a_797_);
lean_dec(v_allowTrailingSepTk_x3f_793_);
lean_dec(v_comma_u2083Tk_x3f_792_);
lean_dec(v___y_791_);
lean_dec(v___y_790_);
lean_dec(v_x_700_);
return v___x_805_;
}
}
else
{
lean_dec(v_a_800_);
lean_dec(v_a_797_);
lean_dec(v_allowTrailingSepTk_x3f_793_);
lean_dec(v_comma_u2083Tk_x3f_792_);
lean_dec(v___y_791_);
lean_dec(v___y_790_);
lean_dec(v___x_780_);
lean_dec(v_x_700_);
return v___x_802_;
}
}
else
{
lean_object* v_a_815_; lean_object* v_a_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_823_; 
lean_dec(v_a_797_);
lean_dec(v_allowTrailingSepTk_x3f_793_);
lean_dec(v_comma_u2083Tk_x3f_792_);
lean_dec(v___y_791_);
lean_dec(v___y_790_);
lean_dec(v_comma_u2081Tk_788_);
lean_dec(v___x_780_);
lean_dec(v_x_700_);
v_a_815_ = lean_ctor_get(v___x_799_, 0);
v_a_816_ = lean_ctor_get(v___x_799_, 1);
v_isSharedCheck_823_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_823_ == 0)
{
v___x_818_ = v___x_799_;
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_a_816_);
lean_inc(v_a_815_);
lean_dec(v___x_799_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_a_815_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_a_816_);
v___x_821_ = v_reuseFailAlloc_822_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
return v___x_821_;
}
}
}
}
else
{
lean_dec(v_allowTrailingSepTk_x3f_793_);
lean_dec(v_comma_u2083Tk_x3f_792_);
lean_dec(v___y_791_);
lean_dec(v___y_790_);
lean_dec(v_comma_u2081Tk_788_);
lean_dec(v___x_780_);
lean_dec(v_val_775_);
lean_dec(v_x_700_);
return v___x_796_;
}
}
v___jp_824_:
{
lean_object* v___x_829_; lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_829_ = lean_unsigned_to_nat(5u);
v___x_830_ = l_Lean_Syntax_getArg(v_x_700_, v___x_829_);
v___x_831_ = l_Lean_Syntax_isNone(v___x_830_);
if (v___x_831_ == 0)
{
uint8_t v___x_832_; 
lean_inc(v___x_830_);
v___x_832_ = l_Lean_Syntax_matchesNull(v___x_830_, v___x_787_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___x_834_; 
lean_dec(v___x_830_);
lean_dec(v_sepParserArgs_x3f_826_);
lean_dec(v_comma_u2082Tk_x3f_825_);
lean_dec(v_comma_u2081Tk_788_);
lean_dec(v_lbTk_786_);
lean_dec(v___x_780_);
lean_del_object(v___x_777_);
lean_dec(v_val_775_);
lean_dec(v_x_700_);
v___x_833_ = l_Lean_Fmt_Error_partialFormatter;
v___x_834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_834_, 0, v___x_833_);
lean_ctor_set(v___x_834_, 1, v___y_828_);
return v___x_834_;
}
else
{
lean_object* v_comma_u2083Tk_x3f_835_; lean_object* v_allowTrailingSepTk_x3f_836_; lean_object* v___x_838_; 
v_comma_u2083Tk_x3f_835_ = l_Lean_Syntax_getArg(v___x_830_, v___x_785_);
v_allowTrailingSepTk_x3f_836_ = l_Lean_Syntax_getArg(v___x_830_, v___x_707_);
lean_dec(v___x_830_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v_comma_u2083Tk_x3f_835_);
v___x_838_ = v___x_777_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_comma_u2083Tk_x3f_835_);
v___x_838_ = v_reuseFailAlloc_840_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
lean_object* v___x_839_; 
v___x_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_839_, 0, v_allowTrailingSepTk_x3f_836_);
v___y_790_ = v_comma_u2082Tk_x3f_825_;
v___y_791_ = v_sepParserArgs_x3f_826_;
v_comma_u2083Tk_x3f_792_ = v___x_838_;
v_allowTrailingSepTk_x3f_793_ = v___x_839_;
v___y_794_ = v___y_827_;
v___y_795_ = v___y_828_;
goto v___jp_789_;
}
}
}
else
{
lean_object* v___x_841_; 
lean_dec(v___x_830_);
lean_del_object(v___x_777_);
v___x_841_ = lean_box(0);
v___y_790_ = v_comma_u2082Tk_x3f_825_;
v___y_791_ = v_sepParserArgs_x3f_826_;
v_comma_u2083Tk_x3f_792_ = v___x_841_;
v_allowTrailingSepTk_x3f_793_ = v___x_841_;
v___y_794_ = v___y_827_;
v___y_795_ = v___y_828_;
goto v___jp_789_;
}
}
}
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; 
lean_dec(v_x_700_);
v___x_773_ = l_Lean_Fmt_Error_partialFormatter;
v___x_774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v_a_702_);
return v___x_774_;
}
v___jp_708_:
{
lean_object* v___x_720_; 
v___x_720_ = l_Lean_Fmt_fmtArray___redArg(v___y_719_, v___y_712_, v___y_714_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v_a_722_; lean_object* v___x_723_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_721_);
v_a_722_ = lean_ctor_get(v___x_720_, 1);
lean_inc(v_a_722_);
lean_dec_ref_known(v___x_720_, 2);
v___x_723_ = l_Lean_Fmt_fmt_x3f(v___y_710_, v___y_712_, v_a_722_);
if (lean_ptr_tag(v___x_723_) == 0)
{
lean_object* v_a_724_; lean_object* v_a_725_; lean_object* v___x_726_; 
v_a_724_ = lean_ctor_get(v___x_723_, 0);
lean_inc(v_a_724_);
v_a_725_ = lean_ctor_get(v___x_723_, 1);
lean_inc(v_a_725_);
lean_dec_ref_known(v___x_723_, 2);
v___x_726_ = l_Lean_Fmt_fmt_x3f(v___y_715_, v___y_712_, v_a_725_);
if (lean_ptr_tag(v___x_726_) == 0)
{
lean_object* v_a_727_; lean_object* v_a_728_; lean_object* v___x_729_; 
v_a_727_ = lean_ctor_get(v___x_726_, 0);
lean_inc(v_a_727_);
v_a_728_ = lean_ctor_get(v___x_726_, 1);
lean_inc(v_a_728_);
lean_dec_ref_known(v___x_726_, 2);
v___x_729_ = l_Lean_Fmt_fmt(v___y_709_, v___y_712_, v_a_728_);
if (lean_ptr_tag(v___x_729_) == 0)
{
lean_object* v_a_730_; lean_object* v_a_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_758_; 
v_a_730_ = lean_ctor_get(v___x_729_, 0);
v_a_731_ = lean_ctor_get(v___x_729_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_729_);
if (v_isSharedCheck_758_ == 0)
{
v___x_733_ = v___x_729_;
v_isShared_734_ = v_isSharedCheck_758_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_a_731_);
lean_inc(v_a_730_);
lean_dec(v___x_729_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_758_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_735_, 0, v___y_717_);
v___x_736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_736_, 0, v___y_711_);
v___x_737_ = lean_mk_empty_array_with_capacity(v___x_707_);
lean_inc_ref(v___x_737_);
v___x_738_ = lean_array_push(v___x_737_, v___y_718_);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
v___x_740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_740_, 0, v___y_716_);
v___x_741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_741_, 0, v_a_721_);
v___x_742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_742_, 0, v_a_724_);
v___x_743_ = lean_array_push(v___x_737_, v_a_727_);
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
v___x_745_ = lean_unsigned_to_nat(7u);
v___x_746_ = lean_mk_empty_array_with_capacity(v___x_745_);
v___x_747_ = lean_array_push(v___x_746_, v___x_735_);
v___x_748_ = lean_array_push(v___x_747_, v___x_736_);
v___x_749_ = lean_array_push(v___x_748_, v___x_739_);
v___x_750_ = lean_array_push(v___x_749_, v___x_740_);
v___x_751_ = lean_array_push(v___x_750_, v___x_741_);
v___x_752_ = lean_array_push(v___x_751_, v___x_742_);
v___x_753_ = lean_array_push(v___x_752_, v___x_744_);
v___x_754_ = l_Lean_Fmt_Layouts_metaApplication(v___y_713_, v___x_753_, v_a_730_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 0, v___x_754_);
v___x_756_ = v___x_733_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_a_731_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
else
{
lean_dec(v_a_727_);
lean_dec(v_a_724_);
lean_dec(v_a_721_);
lean_dec_ref(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_711_);
return v___x_729_;
}
}
else
{
lean_dec(v_a_724_);
lean_dec(v_a_721_);
lean_dec_ref(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_709_);
return v___x_726_;
}
}
else
{
lean_dec(v_a_721_);
lean_dec_ref(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_709_);
return v___x_723_;
}
}
else
{
lean_object* v_a_759_; lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
lean_dec_ref(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec(v___y_709_);
v_a_759_ = lean_ctor_get(v___x_720_, 0);
v_a_760_ = lean_ctor_get(v___x_720_, 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_767_ == 0)
{
v___x_762_ = v___x_720_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_inc(v_a_759_);
lean_dec(v___x_720_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_a_759_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_a_760_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy___boxed(lean_object* v_x_858_, lean_object* v_a_859_, lean_object* v_a_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Lean_Fmt_fmtSyntaxSepBy(v_x_858_, v_a_859_, v_a_860_);
lean_dec_ref(v_a_859_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1(){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_868_ = l_Lean_Fmt_fmtAttribute;
v___x_869_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__1));
v___x_870_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1));
v___x_871_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxSepBy___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_868_, v___x_869_, v___x_870_, v___x_871_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___boxed(lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1();
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1(lean_object* v_x_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_885_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy1___closed__1));
lean_inc(v_x_882_);
v___x_886_ = l_Lean_Syntax_isOfKind(v_x_882_, v___x_885_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; lean_object* v___x_888_; 
lean_dec(v_x_882_);
v___x_887_ = l_Lean_Fmt_Error_partialFormatter;
v___x_888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
lean_ctor_set(v___x_888_, 1, v_a_884_);
return v___x_888_;
}
else
{
lean_object* v___x_889_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___x_950_; lean_object* v___x_951_; size_t v_sz_952_; size_t v___x_953_; lean_object* v___x_954_; 
v___x_889_ = lean_unsigned_to_nat(1u);
v___x_950_ = l_Lean_Syntax_getArg(v_x_882_, v___x_889_);
v___x_951_ = l_Lean_Syntax_getArgs(v___x_950_);
lean_dec(v___x_950_);
v_sz_952_ = lean_array_size(v___x_951_);
v___x_953_ = ((size_t)0ULL);
v___x_954_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_952_, v___x_953_, v___x_951_);
if (!lean_is_scalar(v___x_954_))
{
lean_object* v_val_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_1039_; 
v_val_957_ = lean_ctor_get(v___x_954_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_954_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_959_ = v___x_954_;
v_isShared_960_ = v_isSharedCheck_1039_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_val_957_);
lean_dec(v___x_954_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_1039_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; uint8_t v___x_964_; 
v___x_961_ = lean_unsigned_to_nat(3u);
v___x_962_ = l_Lean_Syntax_getArg(v_x_882_, v___x_961_);
v___x_963_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_962_);
v___x_964_ = l_Lean_Syntax_isOfKind(v___x_962_, v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; 
lean_dec(v___x_962_);
lean_del_object(v___x_959_);
lean_dec(v_val_957_);
lean_dec(v_x_882_);
v___x_965_ = l_Lean_Fmt_Error_partialFormatter;
v___x_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
lean_ctor_set(v___x_966_, 1, v_a_884_);
return v___x_966_;
}
else
{
lean_object* v___x_967_; lean_object* v_lbTk_968_; lean_object* v___x_969_; lean_object* v_comma_u2081Tk_970_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v_comma_u2083Tk_x3f_974_; lean_object* v_allowTrailingSepTk_x3f_975_; lean_object* v___y_976_; lean_object* v___y_977_; lean_object* v_comma_u2082Tk_x3f_1007_; lean_object* v_sepParserArgs_x3f_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___x_1024_; lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_967_ = lean_unsigned_to_nat(0u);
v_lbTk_968_ = l_Lean_Syntax_getArg(v_x_882_, v___x_967_);
v___x_969_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_970_ = l_Lean_Syntax_getArg(v_x_882_, v___x_969_);
v___x_1024_ = lean_unsigned_to_nat(4u);
v___x_1025_ = l_Lean_Syntax_getArg(v_x_882_, v___x_1024_);
v___x_1026_ = l_Lean_Syntax_isNone(v___x_1025_);
if (v___x_1026_ == 0)
{
uint8_t v___x_1027_; 
lean_inc(v___x_1025_);
v___x_1027_ = l_Lean_Syntax_matchesNull(v___x_1025_, v___x_969_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_dec(v___x_1025_);
lean_dec(v_comma_u2081Tk_970_);
lean_dec(v_lbTk_968_);
lean_dec(v___x_962_);
lean_del_object(v___x_959_);
lean_dec(v_val_957_);
lean_dec(v_x_882_);
v___x_1028_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v_a_884_);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; lean_object* v___x_1031_; size_t v_sz_1032_; lean_object* v___x_1033_; 
v___x_1030_ = l_Lean_Syntax_getArg(v___x_1025_, v___x_889_);
v___x_1031_ = l_Lean_Syntax_getArgs(v___x_1030_);
lean_dec(v___x_1030_);
v_sz_1032_ = lean_array_size(v___x_1031_);
v___x_1033_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_1032_, v___x_953_, v___x_1031_);
if (!lean_is_scalar(v___x_1033_))
{
lean_object* v_comma_u2082Tk_x3f_1036_; lean_object* v___x_1037_; 
v_comma_u2082Tk_x3f_1036_ = l_Lean_Syntax_getArg(v___x_1025_, v___x_967_);
lean_dec(v___x_1025_);
v___x_1037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1037_, 0, v_comma_u2082Tk_x3f_1036_);
v_comma_u2082Tk_x3f_1007_ = v___x_1037_;
v_sepParserArgs_x3f_1008_ = v___x_1033_;
v___y_1009_ = v_a_883_;
v___y_1010_ = v_a_884_;
goto v___jp_1006_;
}
else
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_dec(v___x_1025_);
lean_dec(v_comma_u2081Tk_970_);
lean_dec(v_lbTk_968_);
lean_dec(v___x_962_);
lean_del_object(v___x_959_);
lean_dec(v_val_957_);
lean_dec(v_x_882_);
v___x_1034_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_ctor_set(v___x_1035_, 1, v_a_884_);
return v___x_1035_;
}
}
}
else
{
lean_object* v___x_1038_; 
lean_dec(v___x_1025_);
v___x_1038_ = lean_box(0);
v_comma_u2082Tk_x3f_1007_ = v___x_1038_;
v_sepParserArgs_x3f_1008_ = v___x_1038_;
v___y_1009_ = v_a_883_;
v___y_1010_ = v_a_884_;
goto v___jp_1006_;
}
v___jp_971_:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_Fmt_fmt(v_lbTk_968_, v___y_976_, v___y_977_);
if (lean_ptr_tag(v___x_978_) == 0)
{
lean_object* v_a_979_; lean_object* v_a_980_; lean_object* v___x_981_; 
v_a_979_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_a_979_);
v_a_980_ = lean_ctor_get(v___x_978_, 1);
lean_inc(v_a_980_);
lean_dec_ref_known(v___x_978_, 2);
v___x_981_ = l_Lean_Fmt_fmtArray___redArg(v_val_957_, v___y_976_, v_a_980_);
if (lean_ptr_tag(v___x_981_) == 0)
{
lean_object* v_a_982_; lean_object* v_a_983_; lean_object* v___x_984_; 
v_a_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_a_982_);
v_a_983_ = lean_ctor_get(v___x_981_, 1);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_981_, 2);
v___x_984_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_970_, v___y_976_, v_a_983_);
if (lean_ptr_tag(v___x_984_) == 0)
{
lean_object* v_a_985_; lean_object* v_a_986_; lean_object* v___x_987_; 
v_a_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc(v_a_985_);
v_a_986_ = lean_ctor_get(v___x_984_, 1);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_984_, 2);
v___x_987_ = l_Lean_Fmt_fmt(v___x_962_, v___y_976_, v_a_986_);
if (lean_ptr_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; lean_object* v_a_989_; lean_object* v___x_990_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_988_);
v_a_989_ = lean_ctor_get(v___x_987_, 1);
lean_inc(v_a_989_);
lean_dec_ref_known(v___x_987_, 2);
v___x_990_ = l_Lean_Fmt_fmt_x3f(v___y_972_, v___y_976_, v_a_989_);
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v___x_993_; lean_object* v_rbTk_994_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
v_a_992_ = lean_ctor_get(v___x_990_, 1);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_990_, 2);
v___x_993_ = lean_unsigned_to_nat(6u);
v_rbTk_994_ = l_Lean_Syntax_getArg(v_x_882_, v___x_993_);
lean_dec(v_x_882_);
if (!lean_is_scalar(v___y_973_))
{
lean_object* v_val_996_; 
v_val_996_ = lean_ctor_get(v___y_973_, 0);
lean_inc(v_val_996_);
lean_dec_ref_known(v___y_973_, 1);
v___y_891_ = v_rbTk_994_;
v___y_892_ = v_comma_u2083Tk_x3f_974_;
v___y_893_ = v_a_979_;
v___y_894_ = v_allowTrailingSepTk_x3f_975_;
v___y_895_ = v_a_982_;
v___y_896_ = v_a_992_;
v___y_897_ = v_a_985_;
v___y_898_ = v___y_976_;
v___y_899_ = v_a_991_;
v___y_900_ = v_a_988_;
v___y_901_ = v_val_996_;
goto v___jp_890_;
}
else
{
lean_object* v___x_995_; 
v___x_995_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__4));
v___y_891_ = v_rbTk_994_;
v___y_892_ = v_comma_u2083Tk_x3f_974_;
v___y_893_ = v_a_979_;
v___y_894_ = v_allowTrailingSepTk_x3f_975_;
v___y_895_ = v_a_982_;
v___y_896_ = v_a_992_;
v___y_897_ = v_a_985_;
v___y_898_ = v___y_976_;
v___y_899_ = v_a_991_;
v___y_900_ = v_a_988_;
v___y_901_ = v___x_995_;
goto v___jp_890_;
}
}
else
{
lean_dec(v_a_988_);
lean_dec(v_a_985_);
lean_dec(v_a_982_);
lean_dec(v_a_979_);
lean_dec(v_allowTrailingSepTk_x3f_975_);
lean_dec(v_comma_u2083Tk_x3f_974_);
lean_dec(v___y_973_);
lean_dec(v_x_882_);
return v___x_990_;
}
}
else
{
lean_dec(v_a_985_);
lean_dec(v_a_982_);
lean_dec(v_a_979_);
lean_dec(v_allowTrailingSepTk_x3f_975_);
lean_dec(v_comma_u2083Tk_x3f_974_);
lean_dec(v___y_973_);
lean_dec(v___y_972_);
lean_dec(v_x_882_);
return v___x_987_;
}
}
else
{
lean_dec(v_a_982_);
lean_dec(v_a_979_);
lean_dec(v_allowTrailingSepTk_x3f_975_);
lean_dec(v_comma_u2083Tk_x3f_974_);
lean_dec(v___y_973_);
lean_dec(v___y_972_);
lean_dec(v___x_962_);
lean_dec(v_x_882_);
return v___x_984_;
}
}
else
{
lean_object* v_a_997_; lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1005_; 
lean_dec(v_a_979_);
lean_dec(v_allowTrailingSepTk_x3f_975_);
lean_dec(v_comma_u2083Tk_x3f_974_);
lean_dec(v___y_973_);
lean_dec(v___y_972_);
lean_dec(v_comma_u2081Tk_970_);
lean_dec(v___x_962_);
lean_dec(v_x_882_);
v_a_997_ = lean_ctor_get(v___x_981_, 0);
v_a_998_ = lean_ctor_get(v___x_981_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_1000_ = v___x_981_;
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_inc(v_a_997_);
lean_dec(v___x_981_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1003_; 
if (v_isShared_1001_ == 0)
{
v___x_1003_ = v___x_1000_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_a_997_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_a_998_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
else
{
lean_dec(v_allowTrailingSepTk_x3f_975_);
lean_dec(v_comma_u2083Tk_x3f_974_);
lean_dec(v___y_973_);
lean_dec(v___y_972_);
lean_dec(v_comma_u2081Tk_970_);
lean_dec(v___x_962_);
lean_dec(v_val_957_);
lean_dec(v_x_882_);
return v___x_978_;
}
}
v___jp_1006_:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1011_ = lean_unsigned_to_nat(5u);
v___x_1012_ = l_Lean_Syntax_getArg(v_x_882_, v___x_1011_);
v___x_1013_ = l_Lean_Syntax_isNone(v___x_1012_);
if (v___x_1013_ == 0)
{
uint8_t v___x_1014_; 
lean_inc(v___x_1012_);
v___x_1014_ = l_Lean_Syntax_matchesNull(v___x_1012_, v___x_969_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
lean_dec(v___x_1012_);
lean_dec(v_sepParserArgs_x3f_1008_);
lean_dec(v_comma_u2082Tk_x3f_1007_);
lean_dec(v_comma_u2081Tk_970_);
lean_dec(v_lbTk_968_);
lean_dec(v___x_962_);
lean_del_object(v___x_959_);
lean_dec(v_val_957_);
lean_dec(v_x_882_);
v___x_1015_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v___y_1010_);
return v___x_1016_;
}
else
{
lean_object* v_comma_u2083Tk_x3f_1017_; lean_object* v_allowTrailingSepTk_x3f_1018_; lean_object* v___x_1020_; 
v_comma_u2083Tk_x3f_1017_ = l_Lean_Syntax_getArg(v___x_1012_, v___x_967_);
v_allowTrailingSepTk_x3f_1018_ = l_Lean_Syntax_getArg(v___x_1012_, v___x_889_);
lean_dec(v___x_1012_);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 0, v_comma_u2083Tk_x3f_1017_);
v___x_1020_ = v___x_959_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_comma_u2083Tk_x3f_1017_);
v___x_1020_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1021_, 0, v_allowTrailingSepTk_x3f_1018_);
v___y_972_ = v_comma_u2082Tk_x3f_1007_;
v___y_973_ = v_sepParserArgs_x3f_1008_;
v_comma_u2083Tk_x3f_974_ = v___x_1020_;
v_allowTrailingSepTk_x3f_975_ = v___x_1021_;
v___y_976_ = v___y_1009_;
v___y_977_ = v___y_1010_;
goto v___jp_971_;
}
}
}
else
{
lean_object* v___x_1023_; 
lean_dec(v___x_1012_);
lean_del_object(v___x_959_);
v___x_1023_ = lean_box(0);
v___y_972_ = v_comma_u2082Tk_x3f_1007_;
v___y_973_ = v_sepParserArgs_x3f_1008_;
v_comma_u2083Tk_x3f_974_ = v___x_1023_;
v_allowTrailingSepTk_x3f_975_ = v___x_1023_;
v___y_976_ = v___y_1009_;
v___y_977_ = v___y_1010_;
goto v___jp_971_;
}
}
}
}
}
else
{
lean_object* v___x_955_; lean_object* v___x_956_; 
lean_dec(v_x_882_);
v___x_955_ = l_Lean_Fmt_Error_partialFormatter;
v___x_956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_955_);
lean_ctor_set(v___x_956_, 1, v_a_884_);
return v___x_956_;
}
v___jp_890_:
{
lean_object* v___x_902_; 
v___x_902_ = l_Lean_Fmt_fmtArray___redArg(v___y_901_, v___y_898_, v___y_896_);
if (lean_ptr_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; lean_object* v_a_904_; lean_object* v___x_905_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_903_);
v_a_904_ = lean_ctor_get(v___x_902_, 1);
lean_inc(v_a_904_);
lean_dec_ref_known(v___x_902_, 2);
v___x_905_ = l_Lean_Fmt_fmt_x3f(v___y_892_, v___y_898_, v_a_904_);
if (lean_ptr_tag(v___x_905_) == 0)
{
lean_object* v_a_906_; lean_object* v_a_907_; lean_object* v___x_908_; 
v_a_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc(v_a_906_);
v_a_907_ = lean_ctor_get(v___x_905_, 1);
lean_inc(v_a_907_);
lean_dec_ref_known(v___x_905_, 2);
v___x_908_ = l_Lean_Fmt_fmt_x3f(v___y_894_, v___y_898_, v_a_907_);
if (lean_ptr_tag(v___x_908_) == 0)
{
lean_object* v_a_909_; lean_object* v_a_910_; lean_object* v___x_911_; 
v_a_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc(v_a_909_);
v_a_910_ = lean_ctor_get(v___x_908_, 1);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_908_, 2);
v___x_911_ = l_Lean_Fmt_fmt(v___y_891_, v___y_898_, v_a_910_);
if (lean_ptr_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; lean_object* v_a_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_940_; 
v_a_912_ = lean_ctor_get(v___x_911_, 0);
v_a_913_ = lean_ctor_get(v___x_911_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v___x_911_);
if (v_isSharedCheck_940_ == 0)
{
v___x_915_ = v___x_911_;
v_isShared_916_ = v_isSharedCheck_940_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_a_913_);
lean_inc(v_a_912_);
lean_dec(v___x_911_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_940_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_938_; 
v___x_917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_917_, 0, v___y_895_);
v___x_918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_918_, 0, v___y_897_);
v___x_919_ = lean_mk_empty_array_with_capacity(v___x_889_);
lean_inc_ref(v___x_919_);
v___x_920_ = lean_array_push(v___x_919_, v___y_900_);
v___x_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
v___x_922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_922_, 0, v___y_899_);
v___x_923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_923_, 0, v_a_903_);
v___x_924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_924_, 0, v_a_906_);
v___x_925_ = lean_array_push(v___x_919_, v_a_909_);
v___x_926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
v___x_927_ = lean_unsigned_to_nat(7u);
v___x_928_ = lean_mk_empty_array_with_capacity(v___x_927_);
v___x_929_ = lean_array_push(v___x_928_, v___x_917_);
v___x_930_ = lean_array_push(v___x_929_, v___x_918_);
v___x_931_ = lean_array_push(v___x_930_, v___x_921_);
v___x_932_ = lean_array_push(v___x_931_, v___x_922_);
v___x_933_ = lean_array_push(v___x_932_, v___x_923_);
v___x_934_ = lean_array_push(v___x_933_, v___x_924_);
v___x_935_ = lean_array_push(v___x_934_, v___x_926_);
v___x_936_ = l_Lean_Fmt_Layouts_metaApplication(v___y_893_, v___x_935_, v_a_912_);
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 0, v___x_936_);
v___x_938_ = v___x_915_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_a_913_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
else
{
lean_dec(v_a_909_);
lean_dec(v_a_906_);
lean_dec(v_a_903_);
lean_dec_ref(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v___y_895_);
lean_dec_ref(v___y_893_);
return v___x_911_;
}
}
else
{
lean_dec(v_a_906_);
lean_dec(v_a_903_);
lean_dec_ref(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v___y_895_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_891_);
return v___x_908_;
}
}
else
{
lean_dec(v_a_903_);
lean_dec_ref(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_891_);
return v___x_905_;
}
}
else
{
lean_object* v_a_941_; lean_object* v_a_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_949_; 
lean_dec_ref(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
lean_dec(v___y_891_);
v_a_941_ = lean_ctor_get(v___x_902_, 0);
v_a_942_ = lean_ctor_get(v___x_902_, 1);
v_isSharedCheck_949_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_949_ == 0)
{
v___x_944_ = v___x_902_;
v_isShared_945_ = v_isSharedCheck_949_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_a_942_);
lean_inc(v_a_941_);
lean_dec(v___x_902_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_949_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v___x_947_; 
if (v_isShared_945_ == 0)
{
v___x_947_ = v___x_944_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_a_941_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_a_942_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1___boxed(lean_object* v_x_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l_Lean_Fmt_fmtSyntaxSepBy1(v_x_1040_, v_a_1041_, v_a_1042_);
lean_dec_ref(v_a_1041_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1(){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1050_ = l_Lean_Fmt_fmtAttribute;
v___x_1051_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy1___closed__1));
v___x_1052_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1));
v___x_1053_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxSepBy1___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1050_, v___x_1051_, v___x_1052_, v___x_1053_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___boxed(lean_object* v_a_1056_){
_start:
{
lean_object* v_res_1057_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1();
v_res_1057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1057_, 0, _res.v0);
}
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom(lean_object* v_x_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1067_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAtom___closed__1));
lean_inc(v_x_1064_);
v___x_1068_ = l_Lean_Syntax_isOfKind(v_x_1064_, v___x_1067_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
lean_dec(v_x_1064_);
v___x_1069_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
lean_ctor_set(v___x_1070_, 1, v_a_1066_);
return v___x_1070_;
}
else
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; uint8_t v___x_1074_; 
v___x_1071_ = lean_unsigned_to_nat(0u);
v___x_1072_ = l_Lean_Syntax_getArg(v_x_1064_, v___x_1071_);
lean_dec(v_x_1064_);
v___x_1073_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1072_);
v___x_1074_ = l_Lean_Syntax_isOfKind(v___x_1072_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
lean_dec(v___x_1072_);
v___x_1075_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
lean_ctor_set(v___x_1076_, 1, v_a_1066_);
return v___x_1076_;
}
else
{
lean_object* v___x_1077_; 
v___x_1077_ = l_Lean_Fmt_fmt(v___x_1072_, v_a_1065_, v_a_1066_);
return v___x_1077_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom___boxed(lean_object* v_x_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Lean_Fmt_fmtSyntaxAtom(v_x_1078_, v_a_1079_, v_a_1080_);
lean_dec_ref(v_a_1079_);
return v_res_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1(){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1088_ = l_Lean_Fmt_fmtAttribute;
v___x_1089_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAtom___closed__1));
v___x_1090_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1));
v___x_1091_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxAtom___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1088_, v___x_1089_, v___x_1090_, v___x_1091_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___boxed(lean_object* v_a_1094_){
_start:
{
lean_object* v_res_1095_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1();
v_res_1095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1095_, 0, _res.v0);
}
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved(lean_object* v_x_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_){
_start:
{
lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxNonReserved___closed__1));
lean_inc(v_x_1102_);
v___x_1106_ = l_Lean_Syntax_isOfKind(v_x_1102_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_dec(v_x_1102_);
v___x_1107_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v_a_1104_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1109_ = lean_unsigned_to_nat(1u);
v___x_1110_ = l_Lean_Syntax_getArg(v_x_1102_, v___x_1109_);
v___x_1111_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1110_);
v___x_1112_ = l_Lean_Syntax_isOfKind(v___x_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
lean_dec(v___x_1110_);
lean_dec(v_x_1102_);
v___x_1113_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
lean_ctor_set(v___x_1114_, 1, v_a_1104_);
return v___x_1114_;
}
else
{
lean_object* v___x_1115_; lean_object* v_ampTk_1116_; lean_object* v___x_1117_; 
v___x_1115_ = lean_unsigned_to_nat(0u);
v_ampTk_1116_ = l_Lean_Syntax_getArg(v_x_1102_, v___x_1115_);
lean_dec(v_x_1102_);
v___x_1117_ = l_Lean_Fmt_fmt(v_ampTk_1116_, v_a_1103_, v_a_1104_);
if (lean_ptr_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; lean_object* v_a_1119_; lean_object* v___x_1120_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_a_1118_);
v_a_1119_ = lean_ctor_get(v___x_1117_, 1);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1117_, 2);
v___x_1120_ = l_Lean_Fmt_fmt(v___x_1110_, v_a_1103_, v_a_1119_);
if (lean_ptr_tag(v___x_1120_) == 0)
{
lean_object* v_a_1121_; lean_object* v_a_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1134_; 
v_a_1121_ = lean_ctor_get(v___x_1120_, 0);
v_a_1122_ = lean_ctor_get(v___x_1120_, 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1124_ = v___x_1120_;
v_isShared_1125_ = v_isSharedCheck_1134_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_a_1122_);
lean_inc(v_a_1121_);
lean_dec(v___x_1120_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1134_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v___x_1126_ = lean_unsigned_to_nat(2u);
v___x_1127_ = lean_mk_empty_array_with_capacity(v___x_1126_);
v___x_1128_ = lean_array_push(v___x_1127_, v_a_1118_);
v___x_1129_ = lean_array_push(v___x_1128_, v_a_1121_);
v___x_1130_ = l_Lean_Fmt_Layouts_atomic(v___x_1129_);
lean_dec_ref(v___x_1129_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v___x_1130_);
v___x_1132_ = v___x_1124_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_a_1122_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
else
{
lean_dec(v_a_1118_);
return v___x_1120_;
}
}
else
{
lean_dec(v___x_1110_);
return v___x_1117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved___boxed(lean_object* v_x_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l_Lean_Fmt_fmtSyntaxNonReserved(v_x_1135_, v_a_1136_, v_a_1137_);
lean_dec_ref(v_a_1136_);
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1(){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1145_ = l_Lean_Fmt_fmtAttribute;
v___x_1146_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxNonReserved___closed__1));
v___x_1147_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1));
v___x_1148_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxNonReserved___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1145_, v___x_1146_, v___x_1147_, v___x_1148_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___boxed(lean_object* v_a_1151_){
_start:
{
lean_object* v_res_1152_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1();
v_res_1152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1152_, 0, _res.v0);
}
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom(lean_object* v_x_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1162_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1));
lean_inc(v_x_1159_);
v___x_1163_ = l_Lean_Syntax_isOfKind(v_x_1159_, v___x_1162_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_dec(v_x_1159_);
v___x_1164_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1164_);
lean_ctor_set(v___x_1165_, 1, v_a_1161_);
return v___x_1165_;
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v___x_1166_ = lean_unsigned_to_nat(1u);
v___x_1167_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1166_);
v___x_1168_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1167_);
v___x_1169_ = l_Lean_Syntax_isOfKind(v___x_1167_, v___x_1168_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
lean_dec(v___x_1167_);
lean_dec(v_x_1159_);
v___x_1170_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v_a_1161_);
return v___x_1171_;
}
else
{
lean_object* v___x_1172_; lean_object* v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = lean_unsigned_to_nat(3u);
v___x_1173_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1172_);
lean_inc(v___x_1173_);
v___x_1174_ = l_Lean_Syntax_isOfKind(v___x_1173_, v___x_1168_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; lean_object* v___x_1176_; 
lean_dec(v___x_1173_);
lean_dec(v___x_1167_);
lean_dec(v_x_1159_);
v___x_1175_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
lean_ctor_set(v___x_1176_, 1, v_a_1161_);
return v___x_1176_;
}
else
{
lean_object* v___x_1177_; lean_object* v_lbTk_1178_; lean_object* v___x_1179_; lean_object* v_comma_u2081Tk_1180_; lean_object* v_comma_u2082Tk_x3f_1182_; lean_object* v_preserveForPPTk_x3f_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___x_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
v___x_1177_ = lean_unsigned_to_nat(0u);
v_lbTk_1178_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1177_);
v___x_1179_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_1180_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1179_);
v___x_1232_ = lean_unsigned_to_nat(4u);
v___x_1233_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1232_);
v___x_1234_ = l_Lean_Syntax_isNone(v___x_1233_);
if (v___x_1234_ == 0)
{
uint8_t v___x_1235_; 
lean_inc(v___x_1233_);
v___x_1235_ = l_Lean_Syntax_matchesNull(v___x_1233_, v___x_1179_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1236_; lean_object* v___x_1237_; 
lean_dec(v___x_1233_);
lean_dec(v_comma_u2081Tk_1180_);
lean_dec(v_lbTk_1178_);
lean_dec(v___x_1173_);
lean_dec(v___x_1167_);
lean_dec(v_x_1159_);
v___x_1236_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
lean_ctor_set(v___x_1237_, 1, v_a_1161_);
return v___x_1237_;
}
else
{
lean_object* v_comma_u2082Tk_x3f_1238_; lean_object* v_preserveForPPTk_x3f_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v_comma_u2082Tk_x3f_1238_ = l_Lean_Syntax_getArg(v___x_1233_, v___x_1177_);
v_preserveForPPTk_x3f_1239_ = l_Lean_Syntax_getArg(v___x_1233_, v___x_1166_);
lean_dec(v___x_1233_);
v___x_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1240_, 0, v_comma_u2082Tk_x3f_1238_);
v___x_1241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1241_, 0, v_preserveForPPTk_x3f_1239_);
v_comma_u2082Tk_x3f_1182_ = v___x_1240_;
v_preserveForPPTk_x3f_1183_ = v___x_1241_;
v___y_1184_ = v_a_1160_;
v___y_1185_ = v_a_1161_;
goto v___jp_1181_;
}
}
else
{
lean_object* v___x_1242_; 
lean_dec(v___x_1233_);
v___x_1242_ = lean_box(0);
v_comma_u2082Tk_x3f_1182_ = v___x_1242_;
v_preserveForPPTk_x3f_1183_ = v___x_1242_;
v___y_1184_ = v_a_1160_;
v___y_1185_ = v_a_1161_;
goto v___jp_1181_;
}
v___jp_1181_:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_Fmt_fmt(v_lbTk_1178_, v___y_1184_, v___y_1185_);
if (lean_ptr_tag(v___x_1186_) == 0)
{
lean_object* v_a_1187_; lean_object* v_a_1188_; lean_object* v___x_1189_; 
v_a_1187_ = lean_ctor_get(v___x_1186_, 0);
lean_inc(v_a_1187_);
v_a_1188_ = lean_ctor_get(v___x_1186_, 1);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1186_, 2);
v___x_1189_ = l_Lean_Fmt_fmt(v___x_1167_, v___y_1184_, v_a_1188_);
if (lean_ptr_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v_a_1191_; lean_object* v___x_1192_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_a_1190_);
v_a_1191_ = lean_ctor_get(v___x_1189_, 1);
lean_inc(v_a_1191_);
lean_dec_ref_known(v___x_1189_, 2);
v___x_1192_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_1180_, v___y_1184_, v_a_1191_);
if (lean_ptr_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v_a_1194_; lean_object* v___x_1195_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
lean_inc(v_a_1193_);
v_a_1194_ = lean_ctor_get(v___x_1192_, 1);
lean_inc(v_a_1194_);
lean_dec_ref_known(v___x_1192_, 2);
v___x_1195_ = l_Lean_Fmt_fmt(v___x_1173_, v___y_1184_, v_a_1194_);
if (lean_ptr_tag(v___x_1195_) == 0)
{
lean_object* v_a_1196_; lean_object* v_a_1197_; lean_object* v___x_1198_; 
v_a_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_a_1196_);
v_a_1197_ = lean_ctor_get(v___x_1195_, 1);
lean_inc(v_a_1197_);
lean_dec_ref_known(v___x_1195_, 2);
v___x_1198_ = l_Lean_Fmt_fmt_x3f(v_comma_u2082Tk_x3f_1182_, v___y_1184_, v_a_1197_);
if (lean_ptr_tag(v___x_1198_) == 0)
{
lean_object* v_a_1199_; lean_object* v_a_1200_; lean_object* v___x_1201_; 
v_a_1199_ = lean_ctor_get(v___x_1198_, 0);
lean_inc(v_a_1199_);
v_a_1200_ = lean_ctor_get(v___x_1198_, 1);
lean_inc(v_a_1200_);
lean_dec_ref_known(v___x_1198_, 2);
v___x_1201_ = l_Lean_Fmt_fmt_x3f(v_preserveForPPTk_x3f_1183_, v___y_1184_, v_a_1200_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; lean_object* v_a_1203_; lean_object* v___x_1204_; lean_object* v_rbTk_1205_; lean_object* v___x_1206_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1202_);
v_a_1203_ = lean_ctor_get(v___x_1201_, 1);
lean_inc(v_a_1203_);
lean_dec_ref_known(v___x_1201_, 2);
v___x_1204_ = lean_unsigned_to_nat(5u);
v_rbTk_1205_ = l_Lean_Syntax_getArg(v_x_1159_, v___x_1204_);
lean_dec(v_x_1159_);
v___x_1206_ = l_Lean_Fmt_fmt(v_rbTk_1205_, v___y_1184_, v_a_1203_);
if (lean_ptr_tag(v___x_1206_) == 0)
{
lean_object* v_a_1207_; lean_object* v_a_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1231_; 
v_a_1207_ = lean_ctor_get(v___x_1206_, 0);
v_a_1208_ = lean_ctor_get(v___x_1206_, 1);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1206_);
if (v_isSharedCheck_1231_ == 0)
{
v___x_1210_ = v___x_1206_;
v_isShared_1211_ = v_isSharedCheck_1231_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_a_1208_);
lean_inc(v_a_1207_);
lean_dec(v___x_1206_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1231_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1212_ = lean_mk_empty_array_with_capacity(v___x_1166_);
lean_inc_ref_n(v___x_1212_, 2);
v___x_1213_ = lean_array_push(v___x_1212_, v_a_1190_);
v___x_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
v___x_1215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1215_, 0, v_a_1193_);
v___x_1216_ = lean_array_push(v___x_1212_, v_a_1196_);
v___x_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1216_);
v___x_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1218_, 0, v_a_1199_);
v___x_1219_ = lean_array_push(v___x_1212_, v_a_1202_);
v___x_1220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
v___x_1221_ = lean_mk_empty_array_with_capacity(v___x_1204_);
v___x_1222_ = lean_array_push(v___x_1221_, v___x_1214_);
v___x_1223_ = lean_array_push(v___x_1222_, v___x_1215_);
v___x_1224_ = lean_array_push(v___x_1223_, v___x_1217_);
v___x_1225_ = lean_array_push(v___x_1224_, v___x_1218_);
v___x_1226_ = lean_array_push(v___x_1225_, v___x_1220_);
v___x_1227_ = l_Lean_Fmt_Layouts_metaApplication(v_a_1187_, v___x_1226_, v_a_1207_);
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 0, v___x_1227_);
v___x_1229_ = v___x_1210_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v_a_1208_);
v___x_1229_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
return v___x_1229_;
}
}
}
else
{
lean_dec(v_a_1202_);
lean_dec(v_a_1199_);
lean_dec(v_a_1196_);
lean_dec(v_a_1193_);
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
return v___x_1206_;
}
}
else
{
lean_dec(v_a_1199_);
lean_dec(v_a_1196_);
lean_dec(v_a_1193_);
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_x_1159_);
return v___x_1201_;
}
}
else
{
lean_dec(v_a_1196_);
lean_dec(v_a_1193_);
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_preserveForPPTk_x3f_1183_);
lean_dec(v_x_1159_);
return v___x_1198_;
}
}
else
{
lean_dec(v_a_1193_);
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_preserveForPPTk_x3f_1183_);
lean_dec(v_comma_u2082Tk_x3f_1182_);
lean_dec(v_x_1159_);
return v___x_1195_;
}
}
else
{
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_preserveForPPTk_x3f_1183_);
lean_dec(v_comma_u2082Tk_x3f_1182_);
lean_dec(v___x_1173_);
lean_dec(v_x_1159_);
return v___x_1192_;
}
}
else
{
lean_dec(v_a_1187_);
lean_dec(v_preserveForPPTk_x3f_1183_);
lean_dec(v_comma_u2082Tk_x3f_1182_);
lean_dec(v_comma_u2081Tk_1180_);
lean_dec(v___x_1173_);
lean_dec(v_x_1159_);
return v___x_1189_;
}
}
else
{
lean_dec(v_preserveForPPTk_x3f_1183_);
lean_dec(v_comma_u2082Tk_x3f_1182_);
lean_dec(v_comma_u2081Tk_1180_);
lean_dec(v___x_1173_);
lean_dec(v___x_1167_);
lean_dec(v_x_1159_);
return v___x_1186_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom___boxed(lean_object* v_x_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l_Lean_Fmt_fmtSyntaxUnicodeAtom(v_x_1243_, v_a_1244_, v_a_1245_);
lean_dec_ref(v_a_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1(){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1253_ = l_Lean_Fmt_fmtAttribute;
v___x_1254_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1));
v___x_1255_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1));
v___x_1256_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1253_, v___x_1254_, v___x_1255_, v___x_1256_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___boxed(lean_object* v_a_1259_){
_start:
{
lean_object* v_res_1260_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1();
v_res_1260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1260_, 0, _res.v0);
}
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName(lean_object* v_x_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_x_1268_);
v___x_1272_ = l_Lean_Syntax_isOfKind(v_x_1268_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
lean_dec(v_x_1268_);
v___x_1273_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v_a_1270_);
return v___x_1274_;
}
else
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1275_ = lean_unsigned_to_nat(3u);
v___x_1276_ = l_Lean_Syntax_getArg(v_x_1268_, v___x_1275_);
v___x_1277_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_1276_);
v___x_1278_ = l_Lean_Syntax_isOfKind(v___x_1276_, v___x_1277_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
lean_dec(v___x_1276_);
lean_dec(v_x_1268_);
v___x_1279_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v_a_1270_);
return v___x_1280_;
}
else
{
lean_object* v___x_1281_; lean_object* v_lbTk_1282_; lean_object* v___x_1283_; lean_object* v_nameTk_1284_; lean_object* v___x_1285_; lean_object* v_colonEqTk_1286_; lean_object* v___x_1287_; lean_object* v_rbTk_1288_; lean_object* v___x_1289_; 
v___x_1281_ = lean_unsigned_to_nat(0u);
v_lbTk_1282_ = l_Lean_Syntax_getArg(v_x_1268_, v___x_1281_);
v___x_1283_ = lean_unsigned_to_nat(1u);
v_nameTk_1284_ = l_Lean_Syntax_getArg(v_x_1268_, v___x_1283_);
v___x_1285_ = lean_unsigned_to_nat(2u);
v_colonEqTk_1286_ = l_Lean_Syntax_getArg(v_x_1268_, v___x_1285_);
v___x_1287_ = lean_unsigned_to_nat(4u);
v_rbTk_1288_ = l_Lean_Syntax_getArg(v_x_1268_, v___x_1287_);
lean_dec(v_x_1268_);
v___x_1289_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_1282_, v_nameTk_1284_, v_colonEqTk_1286_, v___x_1276_, v_rbTk_1288_, v_a_1269_, v_a_1270_);
return v___x_1289_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName___boxed(lean_object* v_x_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l_Lean_Fmt_fmtNamedName(v_x_1290_, v_a_1291_, v_a_1292_);
lean_dec_ref(v_a_1291_);
return v_res_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1(){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1300_ = l_Lean_Fmt_fmtAttribute;
v___x_1301_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
v___x_1302_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1));
v___x_1303_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNamedName___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1300_, v___x_1301_, v___x_1302_, v___x_1303_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___boxed(lean_object* v_a_1306_){
_start:
{
lean_object* v_res_1307_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1();
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec(lean_object* v_x_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1334_ = ((lean_object*)(l_Lean_Fmt_fmtIdentPrec___closed__1));
lean_inc(v_x_1314_);
v___x_1335_ = l_Lean_Syntax_isOfKind(v_x_1314_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
lean_dec(v_x_1314_);
v___x_1336_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
lean_ctor_set(v___x_1337_, 1, v_a_1316_);
return v___x_1337_;
}
else
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v_prec_x3f_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___x_1358_; uint8_t v___x_1359_; 
v___x_1338_ = lean_unsigned_to_nat(0u);
v___x_1339_ = l_Lean_Syntax_getArg(v_x_1314_, v___x_1338_);
v___x_1358_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_1339_);
v___x_1359_ = l_Lean_Syntax_isOfKind(v___x_1339_, v___x_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
lean_dec(v___x_1339_);
lean_dec(v_x_1314_);
v___x_1360_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v_a_1316_);
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; lean_object* v___x_1363_; uint8_t v___x_1364_; 
v___x_1362_ = lean_unsigned_to_nat(1u);
v___x_1363_ = l_Lean_Syntax_getArg(v_x_1314_, v___x_1362_);
lean_dec(v_x_1314_);
v___x_1364_ = l_Lean_Syntax_isNone(v___x_1363_);
if (v___x_1364_ == 0)
{
uint8_t v___x_1365_; 
lean_inc(v___x_1363_);
v___x_1365_ = l_Lean_Syntax_matchesNull(v___x_1363_, v___x_1362_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
lean_dec(v___x_1363_);
lean_dec(v___x_1339_);
v___x_1366_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1366_);
lean_ctor_set(v___x_1367_, 1, v_a_1316_);
return v___x_1367_;
}
else
{
lean_object* v_prec_x3f_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; 
v_prec_x3f_1368_ = l_Lean_Syntax_getArg(v___x_1363_, v___x_1338_);
lean_dec(v___x_1363_);
v___x_1369_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_1368_);
v___x_1370_ = l_Lean_Syntax_isOfKind(v_prec_x3f_1368_, v___x_1369_);
if (v___x_1370_ == 0)
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
lean_dec(v_prec_x3f_1368_);
lean_dec(v___x_1339_);
v___x_1371_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v_a_1316_);
return v___x_1372_;
}
else
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1373_, 0, v_prec_x3f_1368_);
v_prec_x3f_1341_ = v___x_1373_;
v___y_1342_ = v_a_1315_;
v___y_1343_ = v_a_1316_;
goto v___jp_1340_;
}
}
}
else
{
lean_object* v___x_1374_; 
lean_dec(v___x_1363_);
v___x_1374_ = lean_box(0);
v_prec_x3f_1341_ = v___x_1374_;
v___y_1342_ = v_a_1315_;
v___y_1343_ = v_a_1316_;
goto v___jp_1340_;
}
}
v___jp_1340_:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Lean_Fmt_fmt(v___x_1339_, v___y_1342_, v___y_1343_);
if (lean_ptr_tag(v___x_1344_) == 0)
{
if (!lean_is_scalar(v_prec_x3f_1341_))
{
lean_object* v_a_1348_; lean_object* v_a_1349_; lean_object* v_val_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
v_a_1348_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1348_);
v_a_1349_ = lean_ctor_get(v___x_1344_, 1);
lean_inc(v_a_1349_);
lean_dec_ref_known(v___x_1344_, 2);
v_val_1350_ = lean_ctor_get(v_prec_x3f_1341_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_prec_x3f_1341_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v_prec_x3f_1341_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_val_1350_);
lean_dec(v_prec_x3f_1341_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_val_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
v___y_1318_ = v_a_1349_;
v___y_1319_ = v_a_1348_;
v___y_1320_ = v___y_1342_;
v___y_1321_ = v___x_1355_;
goto v___jp_1317_;
}
}
}
else
{
lean_object* v_a_1345_; lean_object* v_a_1346_; lean_object* v___x_1347_; 
v_a_1345_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1345_);
v_a_1346_ = lean_ctor_get(v___x_1344_, 1);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1344_, 2);
v___x_1347_ = lean_box(0);
v___y_1318_ = v_a_1346_;
v___y_1319_ = v_a_1345_;
v___y_1320_ = v___y_1342_;
v___y_1321_ = v___x_1347_;
goto v___jp_1317_;
}
}
else
{
lean_dec(v_prec_x3f_1341_);
return v___x_1344_;
}
}
}
v___jp_1317_:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Lean_Fmt_fmt_x3f(v___y_1321_, v___y_1320_, v___y_1318_);
if (lean_ptr_tag(v___x_1322_) == 0)
{
lean_object* v_a_1323_; lean_object* v_a_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1333_; 
v_a_1323_ = lean_ctor_get(v___x_1322_, 0);
v_a_1324_ = lean_ctor_get(v___x_1322_, 1);
v_isSharedCheck_1333_ = !lean_is_exclusive(v___x_1322_);
if (v_isSharedCheck_1333_ == 0)
{
v___x_1326_ = v___x_1322_;
v_isShared_1327_ = v_isSharedCheck_1333_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_a_1324_);
lean_inc(v_a_1323_);
lean_dec(v___x_1322_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1333_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
uint8_t v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1331_; 
v___x_1328_ = 0;
v___x_1329_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_1319_, v_a_1323_, v___x_1328_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 0, v___x_1329_);
v___x_1331_ = v___x_1326_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v_a_1324_);
v___x_1331_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
return v___x_1331_;
}
}
}
else
{
lean_dec_ref(v___y_1319_);
return v___x_1322_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec___boxed(lean_object* v_x_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_){
_start:
{
lean_object* v_res_1378_; 
v_res_1378_ = l_Lean_Fmt_fmtIdentPrec(v_x_1375_, v_a_1376_, v_a_1377_);
lean_dec_ref(v_a_1376_);
return v_res_1378_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1(){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1385_ = l_Lean_Fmt_fmtAttribute;
v___x_1386_ = ((lean_object*)(l_Lean_Fmt_fmtIdentPrec___closed__1));
v___x_1387_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1));
v___x_1388_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIdentPrec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1385_, v___x_1386_, v___x_1387_, v___x_1388_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___boxed(lean_object* v_a_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1();
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix(lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Lean_Fmt_fmtAtomic(v_a_1393_, v_a_1394_, v_a_1395_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix___boxed(lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l_Lean_Fmt_fmtPrefix(v_a_1397_, v_a_1398_, v_a_1399_);
lean_dec_ref(v_a_1398_);
return v_res_1400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1(){
_start:
{
lean_object* v___f_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___f_1414_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1415_ = l_Lean_Fmt_fmtAttribute;
v___x_1416_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2));
v___x_1417_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1415_, v___x_1416_, v___x_1417_, v___f_1414_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___boxed(lean_object* v_a_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1();
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix(lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_){
_start:
{
lean_object* v___x_1425_; 
v___x_1425_ = l_Lean_Fmt_fmtAtomic(v_a_1422_, v_a_1423_, v_a_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix___boxed(lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_Lean_Fmt_fmtInfix(v_a_1426_, v_a_1427_, v_a_1428_);
lean_dec_ref(v_a_1427_);
return v_res_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1(){
_start:
{
lean_object* v___f_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___f_1442_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1443_ = l_Lean_Fmt_fmtAttribute;
v___x_1444_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1));
v___x_1445_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1443_, v___x_1444_, v___x_1445_, v___f_1442_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___boxed(lean_object* v_a_1448_){
_start:
{
lean_object* v_res_1449_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1();
v_res_1449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1449_, 0, _res.v0);
}
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl(lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_Fmt_fmtAtomic(v_a_1450_, v_a_1451_, v_a_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl___boxed(lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l_Lean_Fmt_fmtInfixl(v_a_1454_, v_a_1455_, v_a_1456_);
lean_dec_ref(v_a_1455_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1(){
_start:
{
lean_object* v___f_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___f_1470_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1471_ = l_Lean_Fmt_fmtAttribute;
v___x_1472_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1));
v___x_1473_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1471_, v___x_1472_, v___x_1473_, v___f_1470_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___boxed(lean_object* v_a_1476_){
_start:
{
lean_object* v_res_1477_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1();
v_res_1477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1477_, 0, _res.v0);
}
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr(lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_Fmt_fmtAtomic(v_a_1478_, v_a_1479_, v_a_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr___boxed(lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Fmt_fmtInfixr(v_a_1482_, v_a_1483_, v_a_1484_);
lean_dec_ref(v_a_1483_);
return v_res_1485_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1(){
_start:
{
lean_object* v___f_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___f_1498_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1499_ = l_Lean_Fmt_fmtAttribute;
v___x_1500_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1));
v___x_1501_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1499_, v___x_1500_, v___x_1501_, v___f_1498_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___boxed(lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1();
v_res_1505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1505_, 0, _res.v0);
}
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix(lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_Fmt_fmtAtomic(v_a_1506_, v_a_1507_, v_a_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix___boxed(lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l_Lean_Fmt_fmtPostfix(v_a_1510_, v_a_1511_, v_a_1512_);
lean_dec_ref(v_a_1511_);
return v_res_1513_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1(){
_start:
{
lean_object* v___f_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___f_1526_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1527_ = l_Lean_Fmt_fmtAttribute;
v___x_1528_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1));
v___x_1529_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1527_, v___x_1528_, v___x_1529_, v___f_1526_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___boxed(lean_object* v_a_1532_){
_start:
{
lean_object* v_res_1533_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1();
v_res_1533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1533_, 0, _res.v0);
}
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix(lean_object* v_x_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_){
_start:
{
lean_object* v___x_1568_; uint8_t v___x_1569_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v_namedPrio_x3f_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; 
v___x_1568_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__1));
lean_inc(v_x_1565_);
v___x_1569_ = l_Lean_Syntax_isOfKind(v_x_1565_, v___x_1568_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
lean_dec(v_x_1565_);
v___x_1658_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1658_);
lean_ctor_set(v___x_1659_, 1, v_a_1567_);
return v___x_1659_;
}
else
{
lean_object* v___x_1660_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v_namedName_x3f_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1686_; lean_object* v___y_1687_; lean_object* v_attributes_x3f_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v_docComment_x3f_1719_; lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1660_ = lean_unsigned_to_nat(0u);
v___x_1735_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1660_);
v___x_1736_ = l_Lean_Syntax_isNone(v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; uint8_t v___x_1738_; 
v___x_1737_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1735_);
v___x_1738_ = l_Lean_Syntax_matchesNull(v___x_1735_, v___x_1737_);
if (v___x_1738_ == 0)
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_dec(v___x_1735_);
lean_dec(v_x_1565_);
v___x_1739_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
lean_ctor_set(v___x_1740_, 1, v_a_1567_);
return v___x_1740_;
}
else
{
lean_object* v_docComment_x3f_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; 
v_docComment_x3f_1741_ = l_Lean_Syntax_getArg(v___x_1735_, v___x_1660_);
lean_dec(v___x_1735_);
v___x_1742_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_1741_);
v___x_1743_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1741_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v_docComment_x3f_1741_);
lean_dec(v_x_1565_);
v___x_1744_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v_a_1567_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1746_, 0, v_docComment_x3f_1741_);
v_docComment_x3f_1719_ = v___x_1746_;
v___y_1720_ = v_a_1566_;
v___y_1721_ = v_a_1567_;
goto v___jp_1718_;
}
}
}
else
{
lean_object* v___x_1747_; 
lean_dec(v___x_1735_);
v___x_1747_ = lean_box(0);
v_docComment_x3f_1719_ = v___x_1747_;
v___y_1720_ = v_a_1566_;
v___y_1721_ = v_a_1567_;
goto v___jp_1718_;
}
v___jp_1661_:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; uint8_t v___x_1674_; 
v___x_1672_ = lean_unsigned_to_nat(6u);
v___x_1673_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1672_);
v___x_1674_ = l_Lean_Syntax_isNone(v___x_1673_);
if (v___x_1674_ == 0)
{
uint8_t v___x_1675_; 
lean_inc(v___x_1673_);
v___x_1675_ = l_Lean_Syntax_matchesNull(v___x_1673_, v___y_1666_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_dec(v___x_1673_);
lean_dec(v_namedName_x3f_1669_);
lean_dec(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec(v_x_1565_);
v___x_1676_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
lean_ctor_set(v___x_1677_, 1, v___y_1671_);
return v___x_1677_;
}
else
{
lean_object* v_namedPrio_x3f_1678_; lean_object* v___x_1679_; uint8_t v___x_1680_; 
v_namedPrio_x3f_1678_ = l_Lean_Syntax_getArg(v___x_1673_, v___x_1660_);
lean_dec(v___x_1673_);
v___x_1679_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_1678_);
v___x_1680_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_1678_, v___x_1679_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
lean_dec(v_namedPrio_x3f_1678_);
lean_dec(v_namedName_x3f_1669_);
lean_dec(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec(v_x_1565_);
v___x_1681_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v___y_1671_);
return v___x_1682_;
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_namedPrio_x3f_1678_);
v___y_1632_ = v___y_1662_;
v___y_1633_ = v___y_1664_;
v___y_1634_ = v___y_1663_;
v___y_1635_ = v_namedName_x3f_1669_;
v___y_1636_ = v___y_1665_;
v___y_1637_ = v___y_1666_;
v___y_1638_ = v___y_1667_;
v___y_1639_ = v___y_1668_;
v_namedPrio_x3f_1640_ = v___x_1683_;
v___y_1641_ = v___y_1670_;
v___y_1642_ = v___y_1671_;
goto v___jp_1631_;
}
}
}
else
{
lean_object* v___x_1684_; 
lean_dec(v___x_1673_);
v___x_1684_ = lean_box(0);
v___y_1632_ = v___y_1662_;
v___y_1633_ = v___y_1664_;
v___y_1634_ = v___y_1663_;
v___y_1635_ = v_namedName_x3f_1669_;
v___y_1636_ = v___y_1665_;
v___y_1637_ = v___y_1666_;
v___y_1638_ = v___y_1667_;
v___y_1639_ = v___y_1668_;
v_namedPrio_x3f_1640_ = v___x_1684_;
v___y_1641_ = v___y_1670_;
v___y_1642_ = v___y_1671_;
goto v___jp_1631_;
}
}
v___jp_1685_:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; uint8_t v___x_1694_; 
v___x_1691_ = lean_unsigned_to_nat(2u);
v___x_1692_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1691_);
v___x_1693_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_1692_);
v___x_1694_ = l_Lean_Syntax_isOfKind(v___x_1692_, v___x_1693_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
lean_dec(v___x_1692_);
lean_dec(v_attributes_x3f_1688_);
lean_dec(v___y_1686_);
lean_dec(v_x_1565_);
v___x_1695_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1695_);
lean_ctor_set(v___x_1696_, 1, v___y_1690_);
return v___x_1696_;
}
else
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; uint8_t v___x_1700_; 
v___x_1697_ = lean_unsigned_to_nat(4u);
v___x_1698_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1697_);
v___x_1699_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v___x_1698_);
v___x_1700_ = l_Lean_Syntax_isOfKind(v___x_1698_, v___x_1699_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1701_; lean_object* v___x_1702_; 
lean_dec(v___x_1698_);
lean_dec(v___x_1692_);
lean_dec(v_attributes_x3f_1688_);
lean_dec(v___y_1686_);
lean_dec(v_x_1565_);
v___x_1701_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1702_, 0, v___x_1701_);
lean_ctor_set(v___x_1702_, 1, v___y_1690_);
return v___x_1702_;
}
else
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1703_ = lean_unsigned_to_nat(3u);
v___x_1704_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1703_);
v___x_1705_ = lean_unsigned_to_nat(5u);
v___x_1706_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1705_);
v___x_1707_ = l_Lean_Syntax_isNone(v___x_1706_);
if (v___x_1707_ == 0)
{
uint8_t v___x_1708_; 
lean_inc(v___x_1706_);
v___x_1708_ = l_Lean_Syntax_matchesNull(v___x_1706_, v___y_1687_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
lean_dec(v___x_1706_);
lean_dec(v___x_1704_);
lean_dec(v___x_1698_);
lean_dec(v___x_1692_);
lean_dec(v_attributes_x3f_1688_);
lean_dec(v___y_1686_);
lean_dec(v_x_1565_);
v___x_1709_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
lean_ctor_set(v___x_1710_, 1, v___y_1690_);
return v___x_1710_;
}
else
{
lean_object* v_namedName_x3f_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v_namedName_x3f_1711_ = l_Lean_Syntax_getArg(v___x_1706_, v___x_1660_);
lean_dec(v___x_1706_);
v___x_1712_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_1711_);
v___x_1713_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_1711_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
lean_dec(v_namedName_x3f_1711_);
lean_dec(v___x_1704_);
lean_dec(v___x_1698_);
lean_dec(v___x_1692_);
lean_dec(v_attributes_x3f_1688_);
lean_dec(v___y_1686_);
lean_dec(v_x_1565_);
v___x_1714_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___y_1690_);
return v___x_1715_;
}
else
{
lean_object* v___x_1716_; 
v___x_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1716_, 0, v_namedName_x3f_1711_);
v___y_1662_ = v___x_1691_;
v___y_1663_ = v_attributes_x3f_1688_;
v___y_1664_ = v___y_1686_;
v___y_1665_ = v___x_1704_;
v___y_1666_ = v___y_1687_;
v___y_1667_ = v___x_1698_;
v___y_1668_ = v___x_1692_;
v_namedName_x3f_1669_ = v___x_1716_;
v___y_1670_ = v___y_1689_;
v___y_1671_ = v___y_1690_;
goto v___jp_1661_;
}
}
}
else
{
lean_object* v___x_1717_; 
lean_dec(v___x_1706_);
v___x_1717_ = lean_box(0);
v___y_1662_ = v___x_1691_;
v___y_1663_ = v_attributes_x3f_1688_;
v___y_1664_ = v___y_1686_;
v___y_1665_ = v___x_1704_;
v___y_1666_ = v___y_1687_;
v___y_1667_ = v___x_1698_;
v___y_1668_ = v___x_1692_;
v_namedName_x3f_1669_ = v___x_1717_;
v___y_1670_ = v___y_1689_;
v___y_1671_ = v___y_1690_;
goto v___jp_1661_;
}
}
}
}
v___jp_1718_:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v___x_1722_ = lean_unsigned_to_nat(1u);
v___x_1723_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1722_);
v___x_1724_ = l_Lean_Syntax_isNone(v___x_1723_);
if (v___x_1724_ == 0)
{
uint8_t v___x_1725_; 
lean_inc(v___x_1723_);
v___x_1725_ = l_Lean_Syntax_matchesNull(v___x_1723_, v___x_1722_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
lean_dec(v___x_1723_);
lean_dec(v_docComment_x3f_1719_);
lean_dec(v_x_1565_);
v___x_1726_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1726_);
lean_ctor_set(v___x_1727_, 1, v___y_1721_);
return v___x_1727_;
}
else
{
lean_object* v_attributes_x3f_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; 
v_attributes_x3f_1728_ = l_Lean_Syntax_getArg(v___x_1723_, v___x_1660_);
lean_dec(v___x_1723_);
v___x_1729_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_1728_);
v___x_1730_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_1728_, v___x_1729_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; lean_object* v___x_1732_; 
lean_dec(v_attributes_x3f_1728_);
lean_dec(v_docComment_x3f_1719_);
lean_dec(v_x_1565_);
v___x_1731_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1731_);
lean_ctor_set(v___x_1732_, 1, v___y_1721_);
return v___x_1732_;
}
else
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1733_, 0, v_attributes_x3f_1728_);
v___y_1686_ = v_docComment_x3f_1719_;
v___y_1687_ = v___x_1722_;
v_attributes_x3f_1688_ = v___x_1733_;
v___y_1689_ = v___y_1720_;
v___y_1690_ = v___y_1721_;
goto v___jp_1685_;
}
}
}
else
{
lean_object* v___x_1734_; 
lean_dec(v___x_1723_);
v___x_1734_ = lean_box(0);
v___y_1686_ = v_docComment_x3f_1719_;
v___y_1687_ = v___x_1722_;
v_attributes_x3f_1688_ = v___x_1734_;
v___y_1689_ = v___y_1720_;
v___y_1690_ = v___y_1721_;
goto v___jp_1685_;
}
}
}
v___jp_1570_:
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Fmt_fmt_x3f(v___y_1584_, v___y_1579_, v___y_1580_);
if (lean_ptr_tag(v___x_1585_) == 0)
{
lean_object* v_a_1586_; lean_object* v_a_1587_; lean_object* v___x_1588_; 
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
v_a_1587_ = lean_ctor_get(v___x_1585_, 1);
lean_inc(v_a_1587_);
lean_dec_ref_known(v___x_1585_, 2);
v___x_1588_ = l_Lean_Fmt_fmt(v___y_1571_, v___y_1579_, v_a_1587_);
if (lean_ptr_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; lean_object* v_a_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc(v_a_1589_);
v_a_1590_ = lean_ctor_get(v___x_1588_, 1);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1588_, 2);
v___x_1591_ = lean_mk_empty_array_with_capacity(v___y_1578_);
lean_inc_ref(v___x_1591_);
v___x_1592_ = lean_array_push(v___x_1591_, v_a_1589_);
v___x_1593_ = l_Lean_Fmt_Layouts_fill(v___x_1592_);
lean_dec_ref(v___x_1592_);
v___x_1594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___y_1581_);
v___x_1595_ = lean_array_push(v___x_1591_, v___x_1594_);
v___x_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___y_1574_);
v___x_1597_ = lean_mk_empty_array_with_capacity(v___y_1576_);
v___x_1598_ = lean_array_push(v___x_1597_, v___y_1582_);
v___x_1599_ = lean_array_push(v___x_1598_, v_a_1586_);
v___x_1600_ = lean_box(0);
v___x_1601_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_1577_, v___y_1572_, v___x_1595_, v___y_1573_, v___x_1596_, v___x_1599_, v___x_1593_, v___x_1600_, v___x_1600_, v___y_1575_, v___y_1583_, v___x_1569_, v___y_1579_, v_a_1590_);
lean_dec_ref(v___x_1599_);
lean_dec_ref(v___x_1595_);
return v___x_1601_;
}
else
{
lean_dec(v_a_1586_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
lean_dec(v___y_1581_);
lean_dec(v___y_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec(v___y_1572_);
return v___x_1588_;
}
}
else
{
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
lean_dec(v___y_1581_);
lean_dec(v___y_1577_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec(v___y_1571_);
return v___x_1585_;
}
}
v___jp_1602_:
{
lean_object* v___x_1617_; 
v___x_1617_ = l_Lean_Fmt_fmt_x3f(v___y_1616_, v___y_1612_, v___y_1609_);
if (lean_ptr_tag(v___x_1617_) == 0)
{
if (!lean_is_scalar(v___y_1615_))
{
lean_object* v_a_1621_; lean_object* v_a_1622_; lean_object* v_val_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1630_; 
v_a_1621_ = lean_ctor_get(v___x_1617_, 0);
lean_inc(v_a_1621_);
v_a_1622_ = lean_ctor_get(v___x_1617_, 1);
lean_inc(v_a_1622_);
lean_dec_ref_known(v___x_1617_, 2);
v_val_1623_ = lean_ctor_get(v___y_1615_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___y_1615_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1625_ = v___y_1615_;
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_val_1623_);
lean_dec(v___y_1615_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_val_1623_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
v___y_1571_ = v___y_1603_;
v___y_1572_ = v___y_1604_;
v___y_1573_ = v___y_1605_;
v___y_1574_ = v___y_1606_;
v___y_1575_ = v___y_1607_;
v___y_1576_ = v___y_1608_;
v___y_1577_ = v___y_1610_;
v___y_1578_ = v___y_1611_;
v___y_1579_ = v___y_1612_;
v___y_1580_ = v_a_1622_;
v___y_1581_ = v___y_1613_;
v___y_1582_ = v_a_1621_;
v___y_1583_ = v___y_1614_;
v___y_1584_ = v___x_1628_;
goto v___jp_1570_;
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v_a_1619_; lean_object* v___x_1620_; 
v_a_1618_ = lean_ctor_get(v___x_1617_, 0);
lean_inc(v_a_1618_);
v_a_1619_ = lean_ctor_get(v___x_1617_, 1);
lean_inc(v_a_1619_);
lean_dec_ref_known(v___x_1617_, 2);
v___x_1620_ = lean_box(0);
v___y_1571_ = v___y_1603_;
v___y_1572_ = v___y_1604_;
v___y_1573_ = v___y_1605_;
v___y_1574_ = v___y_1606_;
v___y_1575_ = v___y_1607_;
v___y_1576_ = v___y_1608_;
v___y_1577_ = v___y_1610_;
v___y_1578_ = v___y_1611_;
v___y_1579_ = v___y_1612_;
v___y_1580_ = v_a_1619_;
v___y_1581_ = v___y_1613_;
v___y_1582_ = v_a_1618_;
v___y_1583_ = v___y_1614_;
v___y_1584_ = v___x_1620_;
goto v___jp_1570_;
}
}
else
{
lean_dec(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec(v___y_1610_);
lean_dec(v___y_1607_);
lean_dec(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec(v___y_1604_);
lean_dec(v___y_1603_);
return v___x_1617_;
}
}
v___jp_1631_:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v_darrowTk_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1643_ = lean_unsigned_to_nat(7u);
v___x_1644_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1643_);
v___x_1645_ = lean_unsigned_to_nat(8u);
v_darrowTk_1646_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1645_);
v___x_1647_ = lean_unsigned_to_nat(9u);
v___x_1648_ = l_Lean_Syntax_getArg(v_x_1565_, v___x_1647_);
lean_dec(v_x_1565_);
if (!lean_is_scalar(v___y_1635_))
{
lean_object* v_val_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
v_val_1650_ = lean_ctor_get(v___y_1635_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___y_1635_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1652_ = v___y_1635_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_val_1650_);
lean_dec(v___y_1635_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_val_1650_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
v___y_1603_ = v___x_1644_;
v___y_1604_ = v___y_1634_;
v___y_1605_ = v___y_1636_;
v___y_1606_ = v___y_1638_;
v___y_1607_ = v_darrowTk_1646_;
v___y_1608_ = v___y_1632_;
v___y_1609_ = v___y_1642_;
v___y_1610_ = v___y_1633_;
v___y_1611_ = v___y_1637_;
v___y_1612_ = v___y_1641_;
v___y_1613_ = v___y_1639_;
v___y_1614_ = v___x_1648_;
v___y_1615_ = v_namedPrio_x3f_1640_;
v___y_1616_ = v___x_1655_;
goto v___jp_1602_;
}
}
}
else
{
lean_object* v___x_1649_; 
v___x_1649_ = lean_box(0);
v___y_1603_ = v___x_1644_;
v___y_1604_ = v___y_1634_;
v___y_1605_ = v___y_1636_;
v___y_1606_ = v___y_1638_;
v___y_1607_ = v_darrowTk_1646_;
v___y_1608_ = v___y_1632_;
v___y_1609_ = v___y_1642_;
v___y_1610_ = v___y_1633_;
v___y_1611_ = v___y_1637_;
v___y_1612_ = v___y_1641_;
v___y_1613_ = v___y_1639_;
v___y_1614_ = v___x_1648_;
v___y_1615_ = v_namedPrio_x3f_1640_;
v___y_1616_ = v___x_1649_;
goto v___jp_1602_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix___boxed(lean_object* v_x_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_Lean_Fmt_fmtMixfix(v_x_1748_, v_a_1749_, v_a_1750_);
lean_dec_ref(v_a_1749_);
return v_res_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1(){
_start:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1758_ = l_Lean_Fmt_fmtAttribute;
v___x_1759_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__1));
v___x_1760_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1));
v___x_1761_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMixfix___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1758_, v___x_1759_, v___x_1760_, v___x_1761_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___boxed(lean_object* v_a_1764_){
_start:
{
lean_object* v_res_1765_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1();
v_res_1765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1765_, 0, _res.v0);
}
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(size_t v_sz_1766_, size_t v_i_1767_, lean_object* v_bs_1768_){
_start:
{
uint8_t v___x_1769_; 
v___x_1769_ = lean_usize_dec_lt(v_i_1767_, v_sz_1766_);
if (v___x_1769_ == 0)
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1770_, 0, v_bs_1768_);
return v___x_1770_;
}
else
{
lean_object* v_v_1771_; lean_object* v___x_1772_; lean_object* v_bs_x27_1773_; size_t v___x_1774_; size_t v___x_1775_; lean_object* v___x_1776_; 
v_v_1771_ = lean_array_uget(v_bs_1768_, v_i_1767_);
v___x_1772_ = lean_unsigned_to_nat(0u);
v_bs_x27_1773_ = lean_array_uset(v_bs_1768_, v_i_1767_, v___x_1772_);
v___x_1774_ = ((size_t)1ULL);
v___x_1775_ = lean_usize_add(v_i_1767_, v___x_1774_);
v___x_1776_ = lean_array_uset(v_bs_x27_1773_, v_i_1767_, v_v_1771_);
v_i_1767_ = v___x_1775_;
v_bs_1768_ = v___x_1776_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0___boxed(lean_object* v_sz_1778_, lean_object* v_i_1779_, lean_object* v_bs_1780_){
_start:
{
size_t v_sz_boxed_1781_; size_t v_i_boxed_1782_; lean_object* v_res_1783_; 
v_sz_boxed_1781_ = lean_unbox_usize(v_sz_1778_);
lean_dec(v_sz_1778_);
v_i_boxed_1782_ = lean_unbox_usize(v_i_1779_);
lean_dec(v_i_1779_);
v_res_1783_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(v_sz_boxed_1781_, v_i_boxed_1782_, v_bs_1780_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation(lean_object* v_x_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v___x_1793_; uint8_t v___x_1794_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v___y_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v___y_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1891_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; lean_object* v_namedPrio_x3f_1895_; lean_object* v___y_1896_; lean_object* v___y_1897_; 
v___x_1793_ = ((lean_object*)(l_Lean_Fmt_fmtNotation___closed__1));
lean_inc(v_x_1790_);
v___x_1794_ = l_Lean_Syntax_isOfKind(v_x_1790_, v___x_1793_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
lean_dec(v_x_1790_);
v___x_1920_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
lean_ctor_set(v___x_1921_, 1, v_a_1792_);
return v___x_1921_;
}
else
{
lean_object* v___x_1922_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v_namedName_x3f_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v_prec_x3f_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v_attributes_x3f_1973_; lean_object* v___y_1974_; lean_object* v___y_1975_; lean_object* v_docComment_x3f_1998_; lean_object* v___y_1999_; lean_object* v___y_2000_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_1922_ = lean_unsigned_to_nat(0u);
v___x_2014_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1922_);
v___x_2015_ = l_Lean_Syntax_isNone(v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2014_);
v___x_2017_ = l_Lean_Syntax_matchesNull(v___x_2014_, v___x_2016_);
if (v___x_2017_ == 0)
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
lean_dec(v___x_2014_);
lean_dec(v_x_1790_);
v___x_2018_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2018_);
lean_ctor_set(v___x_2019_, 1, v_a_1792_);
return v___x_2019_;
}
else
{
lean_object* v_docComment_x3f_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; 
v_docComment_x3f_2020_ = l_Lean_Syntax_getArg(v___x_2014_, v___x_1922_);
lean_dec(v___x_2014_);
v___x_2021_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2020_);
v___x_2022_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2020_, v___x_2021_);
if (v___x_2022_ == 0)
{
lean_object* v___x_2023_; lean_object* v___x_2024_; 
lean_dec(v_docComment_x3f_2020_);
lean_dec(v_x_1790_);
v___x_2023_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2023_);
lean_ctor_set(v___x_2024_, 1, v_a_1792_);
return v___x_2024_;
}
else
{
lean_object* v___x_2025_; 
v___x_2025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2025_, 0, v_docComment_x3f_2020_);
v_docComment_x3f_1998_ = v___x_2025_;
v___y_1999_ = v_a_1791_;
v___y_2000_ = v_a_1792_;
goto v___jp_1997_;
}
}
}
else
{
lean_object* v___x_2026_; 
lean_dec(v___x_2014_);
v___x_2026_ = lean_box(0);
v_docComment_x3f_1998_ = v___x_2026_;
v___y_1999_ = v_a_1791_;
v___y_2000_ = v_a_1792_;
goto v___jp_1997_;
}
v___jp_1923_:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1934_ = lean_unsigned_to_nat(6u);
v___x_1935_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1934_);
v___x_1936_ = l_Lean_Syntax_isNone(v___x_1935_);
if (v___x_1936_ == 0)
{
uint8_t v___x_1937_; 
lean_inc(v___x_1935_);
v___x_1937_ = l_Lean_Syntax_matchesNull(v___x_1935_, v___y_1926_);
if (v___x_1937_ == 0)
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
lean_dec(v___x_1935_);
lean_dec(v_namedName_x3f_1931_);
lean_dec(v___y_1930_);
lean_dec(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec(v___y_1925_);
lean_dec(v___y_1924_);
lean_dec(v_x_1790_);
v___x_1938_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1938_);
lean_ctor_set(v___x_1939_, 1, v___y_1933_);
return v___x_1939_;
}
else
{
lean_object* v_namedPrio_x3f_1940_; lean_object* v___x_1941_; uint8_t v___x_1942_; 
v_namedPrio_x3f_1940_ = l_Lean_Syntax_getArg(v___x_1935_, v___x_1922_);
lean_dec(v___x_1935_);
v___x_1941_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_1940_);
v___x_1942_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_1940_, v___x_1941_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
lean_dec(v_namedPrio_x3f_1940_);
lean_dec(v_namedName_x3f_1931_);
lean_dec(v___y_1930_);
lean_dec(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec(v___y_1925_);
lean_dec(v___y_1924_);
lean_dec(v_x_1790_);
v___x_1943_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1943_);
lean_ctor_set(v___x_1944_, 1, v___y_1933_);
return v___x_1944_;
}
else
{
lean_object* v___x_1945_; 
v___x_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1945_, 0, v_namedPrio_x3f_1940_);
v___y_1887_ = v_namedName_x3f_1931_;
v___y_1888_ = v___y_1924_;
v___y_1889_ = v___y_1925_;
v___y_1890_ = v___y_1927_;
v___y_1891_ = v___y_1926_;
v___y_1892_ = v___y_1928_;
v___y_1893_ = v___y_1929_;
v___y_1894_ = v___y_1930_;
v_namedPrio_x3f_1895_ = v___x_1945_;
v___y_1896_ = v___y_1932_;
v___y_1897_ = v___y_1933_;
goto v___jp_1886_;
}
}
}
else
{
lean_object* v___x_1946_; 
lean_dec(v___x_1935_);
v___x_1946_ = lean_box(0);
v___y_1887_ = v_namedName_x3f_1931_;
v___y_1888_ = v___y_1924_;
v___y_1889_ = v___y_1925_;
v___y_1890_ = v___y_1927_;
v___y_1891_ = v___y_1926_;
v___y_1892_ = v___y_1928_;
v___y_1893_ = v___y_1929_;
v___y_1894_ = v___y_1930_;
v_namedPrio_x3f_1895_ = v___x_1946_;
v___y_1896_ = v___y_1932_;
v___y_1897_ = v___y_1933_;
goto v___jp_1886_;
}
}
v___jp_1947_:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1957_ = lean_unsigned_to_nat(5u);
v___x_1958_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1957_);
v___x_1959_ = l_Lean_Syntax_isNone(v___x_1958_);
if (v___x_1959_ == 0)
{
uint8_t v___x_1960_; 
lean_inc(v___x_1958_);
v___x_1960_ = l_Lean_Syntax_matchesNull(v___x_1958_, v___y_1950_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_dec(v___x_1958_);
lean_dec(v_prec_x3f_1954_);
lean_dec(v___y_1953_);
lean_dec(v___y_1951_);
lean_dec(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec(v_x_1790_);
v___x_1961_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
lean_ctor_set(v___x_1962_, 1, v___y_1956_);
return v___x_1962_;
}
else
{
lean_object* v_namedName_x3f_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; 
v_namedName_x3f_1963_ = l_Lean_Syntax_getArg(v___x_1958_, v___x_1922_);
lean_dec(v___x_1958_);
v___x_1964_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_1963_);
v___x_1965_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_1963_, v___x_1964_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
lean_dec(v_namedName_x3f_1963_);
lean_dec(v_prec_x3f_1954_);
lean_dec(v___y_1953_);
lean_dec(v___y_1951_);
lean_dec(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec(v_x_1790_);
v___x_1966_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
lean_ctor_set(v___x_1967_, 1, v___y_1956_);
return v___x_1967_;
}
else
{
lean_object* v___x_1968_; 
v___x_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1968_, 0, v_namedName_x3f_1963_);
v___y_1924_ = v___y_1948_;
v___y_1925_ = v___y_1949_;
v___y_1926_ = v___y_1950_;
v___y_1927_ = v_prec_x3f_1954_;
v___y_1928_ = v___y_1951_;
v___y_1929_ = v___y_1952_;
v___y_1930_ = v___y_1953_;
v_namedName_x3f_1931_ = v___x_1968_;
v___y_1932_ = v___y_1955_;
v___y_1933_ = v___y_1956_;
goto v___jp_1923_;
}
}
}
else
{
lean_object* v___x_1969_; 
lean_dec(v___x_1958_);
v___x_1969_ = lean_box(0);
v___y_1924_ = v___y_1948_;
v___y_1925_ = v___y_1949_;
v___y_1926_ = v___y_1950_;
v___y_1927_ = v_prec_x3f_1954_;
v___y_1928_ = v___y_1951_;
v___y_1929_ = v___y_1952_;
v___y_1930_ = v___y_1953_;
v_namedName_x3f_1931_ = v___x_1969_;
v___y_1932_ = v___y_1955_;
v___y_1933_ = v___y_1956_;
goto v___jp_1923_;
}
}
v___jp_1970_:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1976_ = lean_unsigned_to_nat(2u);
v___x_1977_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1976_);
v___x_1978_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_1977_);
v___x_1979_ = l_Lean_Syntax_isOfKind(v___x_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
lean_dec(v___x_1977_);
lean_dec(v_attributes_x3f_1973_);
lean_dec(v___y_1972_);
lean_dec(v_x_1790_);
v___x_1980_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v___y_1975_);
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; lean_object* v_notationTk_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1982_ = lean_unsigned_to_nat(3u);
v_notationTk_1983_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1982_);
v___x_1984_ = lean_unsigned_to_nat(4u);
v___x_1985_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1984_);
v___x_1986_ = l_Lean_Syntax_isNone(v___x_1985_);
if (v___x_1986_ == 0)
{
uint8_t v___x_1987_; 
lean_inc(v___x_1985_);
v___x_1987_ = l_Lean_Syntax_matchesNull(v___x_1985_, v___y_1971_);
if (v___x_1987_ == 0)
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
lean_dec(v___x_1985_);
lean_dec(v_notationTk_1983_);
lean_dec(v___x_1977_);
lean_dec(v_attributes_x3f_1973_);
lean_dec(v___y_1972_);
lean_dec(v_x_1790_);
v___x_1988_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
lean_ctor_set(v___x_1989_, 1, v___y_1975_);
return v___x_1989_;
}
else
{
lean_object* v_prec_x3f_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; 
v_prec_x3f_1990_ = l_Lean_Syntax_getArg(v___x_1985_, v___x_1922_);
lean_dec(v___x_1985_);
v___x_1991_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_1990_);
v___x_1992_ = l_Lean_Syntax_isOfKind(v_prec_x3f_1990_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
lean_dec(v_prec_x3f_1990_);
lean_dec(v_notationTk_1983_);
lean_dec(v___x_1977_);
lean_dec(v_attributes_x3f_1973_);
lean_dec(v___y_1972_);
lean_dec(v_x_1790_);
v___x_1993_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1994_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v___y_1975_);
return v___x_1994_;
}
else
{
lean_object* v___x_1995_; 
v___x_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1995_, 0, v_prec_x3f_1990_);
v___y_1948_ = v_attributes_x3f_1973_;
v___y_1949_ = v___x_1977_;
v___y_1950_ = v___y_1971_;
v___y_1951_ = v___y_1972_;
v___y_1952_ = v___x_1976_;
v___y_1953_ = v_notationTk_1983_;
v_prec_x3f_1954_ = v___x_1995_;
v___y_1955_ = v___y_1974_;
v___y_1956_ = v___y_1975_;
goto v___jp_1947_;
}
}
}
else
{
lean_object* v___x_1996_; 
lean_dec(v___x_1985_);
v___x_1996_ = lean_box(0);
v___y_1948_ = v_attributes_x3f_1973_;
v___y_1949_ = v___x_1977_;
v___y_1950_ = v___y_1971_;
v___y_1951_ = v___y_1972_;
v___y_1952_ = v___x_1976_;
v___y_1953_ = v_notationTk_1983_;
v_prec_x3f_1954_ = v___x_1996_;
v___y_1955_ = v___y_1974_;
v___y_1956_ = v___y_1975_;
goto v___jp_1947_;
}
}
}
v___jp_1997_:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v___x_2001_ = lean_unsigned_to_nat(1u);
v___x_2002_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_2001_);
v___x_2003_ = l_Lean_Syntax_isNone(v___x_2002_);
if (v___x_2003_ == 0)
{
uint8_t v___x_2004_; 
lean_inc(v___x_2002_);
v___x_2004_ = l_Lean_Syntax_matchesNull(v___x_2002_, v___x_2001_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
lean_dec(v___x_2002_);
lean_dec(v_docComment_x3f_1998_);
lean_dec(v_x_1790_);
v___x_2005_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
lean_ctor_set(v___x_2006_, 1, v___y_2000_);
return v___x_2006_;
}
else
{
lean_object* v_attributes_x3f_2007_; lean_object* v___x_2008_; uint8_t v___x_2009_; 
v_attributes_x3f_2007_ = l_Lean_Syntax_getArg(v___x_2002_, v___x_1922_);
lean_dec(v___x_2002_);
v___x_2008_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_2007_);
v___x_2009_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2007_, v___x_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
lean_dec(v_attributes_x3f_2007_);
lean_dec(v_docComment_x3f_1998_);
lean_dec(v_x_1790_);
v___x_2010_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
lean_ctor_set(v___x_2011_, 1, v___y_2000_);
return v___x_2011_;
}
else
{
lean_object* v___x_2012_; 
v___x_2012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2012_, 0, v_attributes_x3f_2007_);
v___y_1971_ = v___x_2001_;
v___y_1972_ = v_docComment_x3f_1998_;
v_attributes_x3f_1973_ = v___x_2012_;
v___y_1974_ = v___y_1999_;
v___y_1975_ = v___y_2000_;
goto v___jp_1970_;
}
}
}
else
{
lean_object* v___x_2013_; 
lean_dec(v___x_2002_);
v___x_2013_ = lean_box(0);
v___y_1971_ = v___x_2001_;
v___y_1972_ = v_docComment_x3f_1998_;
v_attributes_x3f_1973_ = v___x_2013_;
v___y_1974_ = v___y_1999_;
v___y_1975_ = v___y_2000_;
goto v___jp_1970_;
}
}
}
v___jp_1795_:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1809_ = lean_mk_empty_array_with_capacity(v___y_1804_);
v___x_1810_ = lean_array_push(v___x_1809_, v___y_1800_);
v___x_1811_ = lean_array_push(v___x_1810_, v___y_1806_);
v___x_1812_ = lean_box(0);
v___x_1813_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_1803_, v___y_1799_, v___y_1798_, v___y_1805_, v___y_1808_, v___x_1811_, v___y_1802_, v___x_1812_, v___x_1812_, v___y_1796_, v___y_1797_, v___x_1794_, v___y_1801_, v___y_1807_);
lean_dec_ref(v___x_1811_);
lean_dec_ref(v___y_1798_);
return v___x_1813_;
}
v___jp_1814_:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Lean_Fmt_fmt_x3f(v___y_1828_, v___y_1816_, v___y_1825_);
if (lean_ptr_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; lean_object* v_a_1831_; lean_object* v___x_1832_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1830_);
v_a_1831_ = lean_ctor_get(v___x_1829_, 1);
lean_inc(v_a_1831_);
lean_dec_ref_known(v___x_1829_, 2);
v___x_1832_ = l_Lean_Fmt_fmtArray___redArg(v___y_1817_, v___y_1816_, v_a_1831_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v_a_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1833_);
v_a_1834_ = lean_ctor_get(v___x_1832_, 1);
lean_inc(v_a_1834_);
lean_dec_ref_known(v___x_1832_, 2);
v___x_1835_ = l_Lean_Fmt_Layouts_fill(v_a_1833_);
lean_dec(v_a_1833_);
v___x_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1836_, 0, v___y_1820_);
v___x_1837_ = lean_mk_empty_array_with_capacity(v___y_1822_);
v___x_1838_ = lean_array_push(v___x_1837_, v___x_1836_);
if (!lean_is_scalar(v___y_1823_))
{
lean_object* v_val_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1847_; 
v_val_1840_ = lean_ctor_get(v___y_1823_, 0);
v_isSharedCheck_1847_ = !lean_is_exclusive(v___y_1823_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1842_ = v___y_1823_;
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_val_1840_);
lean_dec(v___y_1823_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1845_; 
if (v_isShared_1843_ == 0)
{
v___x_1845_ = v___x_1842_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_val_1840_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
v___y_1796_ = v___y_1815_;
v___y_1797_ = v___y_1818_;
v___y_1798_ = v___x_1838_;
v___y_1799_ = v___y_1819_;
v___y_1800_ = v___y_1821_;
v___y_1801_ = v___y_1816_;
v___y_1802_ = v___x_1835_;
v___y_1803_ = v___y_1824_;
v___y_1804_ = v___y_1826_;
v___y_1805_ = v___y_1827_;
v___y_1806_ = v_a_1830_;
v___y_1807_ = v_a_1834_;
v___y_1808_ = v___x_1845_;
goto v___jp_1795_;
}
}
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_box(0);
v___y_1796_ = v___y_1815_;
v___y_1797_ = v___y_1818_;
v___y_1798_ = v___x_1838_;
v___y_1799_ = v___y_1819_;
v___y_1800_ = v___y_1821_;
v___y_1801_ = v___y_1816_;
v___y_1802_ = v___x_1835_;
v___y_1803_ = v___y_1824_;
v___y_1804_ = v___y_1826_;
v___y_1805_ = v___y_1827_;
v___y_1806_ = v_a_1830_;
v___y_1807_ = v_a_1834_;
v___y_1808_ = v___x_1839_;
goto v___jp_1795_;
}
}
else
{
lean_object* v_a_1848_; lean_object* v_a_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1856_; 
lean_dec(v_a_1830_);
lean_dec(v___y_1827_);
lean_dec(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1821_);
lean_dec(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec(v___y_1815_);
v_a_1848_ = lean_ctor_get(v___x_1832_, 0);
v_a_1849_ = lean_ctor_get(v___x_1832_, 1);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1851_ = v___x_1832_;
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_a_1849_);
lean_inc(v_a_1848_);
lean_dec(v___x_1832_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1854_; 
if (v_isShared_1852_ == 0)
{
v___x_1854_ = v___x_1851_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_a_1848_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v_a_1849_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
return v___x_1854_;
}
}
}
}
else
{
lean_dec(v___y_1827_);
lean_dec(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1821_);
lean_dec(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1815_);
return v___x_1829_;
}
}
v___jp_1857_:
{
lean_object* v___x_1872_; 
v___x_1872_ = l_Lean_Fmt_fmt_x3f(v___y_1871_, v___y_1859_, v___y_1864_);
if (lean_ptr_tag(v___x_1872_) == 0)
{
if (!lean_is_scalar(v___y_1870_))
{
lean_object* v_a_1876_; lean_object* v_a_1877_; lean_object* v_val_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1885_; 
v_a_1876_ = lean_ctor_get(v___x_1872_, 0);
lean_inc(v_a_1876_);
v_a_1877_ = lean_ctor_get(v___x_1872_, 1);
lean_inc(v_a_1877_);
lean_dec_ref_known(v___x_1872_, 2);
v_val_1878_ = lean_ctor_get(v___y_1870_, 0);
v_isSharedCheck_1885_ = !lean_is_exclusive(v___y_1870_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1880_ = v___y_1870_;
v_isShared_1881_ = v_isSharedCheck_1885_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_val_1878_);
lean_dec(v___y_1870_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1885_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v___x_1883_; 
if (v_isShared_1881_ == 0)
{
v___x_1883_ = v___x_1880_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v_val_1878_);
v___x_1883_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
v___y_1815_ = v___y_1858_;
v___y_1816_ = v___y_1859_;
v___y_1817_ = v___y_1860_;
v___y_1818_ = v___y_1861_;
v___y_1819_ = v___y_1862_;
v___y_1820_ = v___y_1863_;
v___y_1821_ = v_a_1876_;
v___y_1822_ = v___y_1865_;
v___y_1823_ = v___y_1866_;
v___y_1824_ = v___y_1867_;
v___y_1825_ = v_a_1877_;
v___y_1826_ = v___y_1868_;
v___y_1827_ = v___y_1869_;
v___y_1828_ = v___x_1883_;
goto v___jp_1814_;
}
}
}
else
{
lean_object* v_a_1873_; lean_object* v_a_1874_; lean_object* v___x_1875_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
lean_inc(v_a_1873_);
v_a_1874_ = lean_ctor_get(v___x_1872_, 1);
lean_inc(v_a_1874_);
lean_dec_ref_known(v___x_1872_, 2);
v___x_1875_ = lean_box(0);
v___y_1815_ = v___y_1858_;
v___y_1816_ = v___y_1859_;
v___y_1817_ = v___y_1860_;
v___y_1818_ = v___y_1861_;
v___y_1819_ = v___y_1862_;
v___y_1820_ = v___y_1863_;
v___y_1821_ = v_a_1873_;
v___y_1822_ = v___y_1865_;
v___y_1823_ = v___y_1866_;
v___y_1824_ = v___y_1867_;
v___y_1825_ = v_a_1874_;
v___y_1826_ = v___y_1868_;
v___y_1827_ = v___y_1869_;
v___y_1828_ = v___x_1875_;
goto v___jp_1814_;
}
}
else
{
lean_dec(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec(v___y_1867_);
lean_dec(v___y_1866_);
lean_dec(v___y_1863_);
lean_dec(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1858_);
return v___x_1872_;
}
}
v___jp_1886_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; size_t v_sz_1901_; size_t v___x_1902_; lean_object* v___x_1903_; 
v___x_1898_ = lean_unsigned_to_nat(7u);
v___x_1899_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1898_);
v___x_1900_ = l_Lean_Syntax_getArgs(v___x_1899_);
lean_dec(v___x_1899_);
v_sz_1901_ = lean_array_size(v___x_1900_);
v___x_1902_ = ((size_t)0ULL);
v___x_1903_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(v_sz_1901_, v___x_1902_, v___x_1900_);
if (!lean_is_scalar(v___x_1903_))
{
lean_object* v_val_1906_; lean_object* v___x_1907_; lean_object* v_darrowTk_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v_val_1906_ = lean_ctor_get(v___x_1903_, 0);
lean_inc(v_val_1906_);
lean_dec_ref_known(v___x_1903_, 1);
v___x_1907_ = lean_unsigned_to_nat(8u);
v_darrowTk_1908_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1907_);
v___x_1909_ = lean_unsigned_to_nat(9u);
v___x_1910_ = l_Lean_Syntax_getArg(v_x_1790_, v___x_1909_);
lean_dec(v_x_1790_);
if (!lean_is_scalar(v___y_1887_))
{
lean_object* v_val_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1919_; 
v_val_1912_ = lean_ctor_get(v___y_1887_, 0);
v_isSharedCheck_1919_ = !lean_is_exclusive(v___y_1887_);
if (v_isSharedCheck_1919_ == 0)
{
v___x_1914_ = v___y_1887_;
v_isShared_1915_ = v_isSharedCheck_1919_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_val_1912_);
lean_dec(v___y_1887_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1919_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1917_; 
if (v_isShared_1915_ == 0)
{
v___x_1917_ = v___x_1914_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_val_1912_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
v___y_1858_ = v_darrowTk_1908_;
v___y_1859_ = v___y_1896_;
v___y_1860_ = v_val_1906_;
v___y_1861_ = v___x_1910_;
v___y_1862_ = v___y_1888_;
v___y_1863_ = v___y_1889_;
v___y_1864_ = v___y_1897_;
v___y_1865_ = v___y_1891_;
v___y_1866_ = v___y_1890_;
v___y_1867_ = v___y_1892_;
v___y_1868_ = v___y_1893_;
v___y_1869_ = v___y_1894_;
v___y_1870_ = v_namedPrio_x3f_1895_;
v___y_1871_ = v___x_1917_;
goto v___jp_1857_;
}
}
}
else
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_box(0);
v___y_1858_ = v_darrowTk_1908_;
v___y_1859_ = v___y_1896_;
v___y_1860_ = v_val_1906_;
v___y_1861_ = v___x_1910_;
v___y_1862_ = v___y_1888_;
v___y_1863_ = v___y_1889_;
v___y_1864_ = v___y_1897_;
v___y_1865_ = v___y_1891_;
v___y_1866_ = v___y_1890_;
v___y_1867_ = v___y_1892_;
v___y_1868_ = v___y_1893_;
v___y_1869_ = v___y_1894_;
v___y_1870_ = v_namedPrio_x3f_1895_;
v___y_1871_ = v___x_1911_;
goto v___jp_1857_;
}
}
else
{
lean_object* v___x_1904_; lean_object* v___x_1905_; 
lean_dec(v_namedPrio_x3f_1895_);
lean_dec(v___y_1894_);
lean_dec(v___y_1892_);
lean_dec(v___y_1890_);
lean_dec(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec(v_x_1790_);
v___x_1904_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1904_);
lean_ctor_set(v___x_1905_, 1, v___y_1897_);
return v___x_1905_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation___boxed(lean_object* v_x_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l_Lean_Fmt_fmtNotation(v_x_2027_, v_a_2028_, v_a_2029_);
lean_dec_ref(v_a_2028_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1(){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2037_ = l_Lean_Fmt_fmtAttribute;
v___x_2038_ = ((lean_object*)(l_Lean_Fmt_fmtNotation___closed__1));
v___x_2039_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1));
v___x_2040_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNotation___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2037_, v___x_2038_, v___x_2039_, v___x_2040_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___boxed(lean_object* v_a_2043_){
_start:
{
lean_object* v_res_2044_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1();
v_res_2044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2044_, 0, _res.v0);
}
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules(lean_object* v_x_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v_lbTk_x3f_2088_; lean_object* v_kindTk_x3f_2089_; lean_object* v_colonEqTk_x3f_2090_; lean_object* v_kindId_x3f_2091_; lean_object* v_rbTk_x3f_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___x_2111_; uint8_t v___x_2112_; 
v___x_2079_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__0));
v___x_2080_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__1));
v___x_2111_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__2));
lean_inc(v_x_2052_);
v___x_2112_ = l_Lean_Syntax_isOfKind(v_x_2052_, v___x_2111_);
if (v___x_2112_ == 0)
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
lean_dec(v_x_2052_);
v___x_2113_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2113_);
lean_ctor_set(v___x_2114_, 1, v_a_2054_);
return v___x_2114_;
}
else
{
lean_object* v___x_2115_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v_attributes_x3f_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; lean_object* v_docComment_x3f_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2115_ = lean_unsigned_to_nat(0u);
v___x_2170_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2115_);
v___x_2171_ = l_Lean_Syntax_isNone(v___x_2170_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; uint8_t v___x_2173_; 
v___x_2172_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2170_);
v___x_2173_ = l_Lean_Syntax_matchesNull(v___x_2170_, v___x_2172_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; lean_object* v___x_2175_; 
lean_dec(v___x_2170_);
lean_dec(v_x_2052_);
v___x_2174_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2174_);
lean_ctor_set(v___x_2175_, 1, v_a_2054_);
return v___x_2175_;
}
else
{
lean_object* v_docComment_x3f_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; 
v_docComment_x3f_2176_ = l_Lean_Syntax_getArg(v___x_2170_, v___x_2115_);
lean_dec(v___x_2170_);
v___x_2177_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2176_);
v___x_2178_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2176_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
lean_dec(v_docComment_x3f_2176_);
lean_dec(v_x_2052_);
v___x_2179_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2179_);
lean_ctor_set(v___x_2180_, 1, v_a_2054_);
return v___x_2180_;
}
else
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2181_, 0, v_docComment_x3f_2176_);
v_docComment_x3f_2154_ = v___x_2181_;
v___y_2155_ = v_a_2053_;
v___y_2156_ = v_a_2054_;
goto v___jp_2153_;
}
}
}
else
{
lean_object* v___x_2182_; 
lean_dec(v___x_2170_);
v___x_2182_ = lean_box(0);
v_docComment_x3f_2154_ = v___x_2182_;
v___y_2155_ = v_a_2053_;
v___y_2156_ = v_a_2054_;
goto v___jp_2153_;
}
v___jp_2116_:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; uint8_t v___x_2126_; 
v___x_2122_ = lean_unsigned_to_nat(2u);
v___x_2123_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2122_);
v___x_2124_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__4));
v___x_2125_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_2123_);
v___x_2126_ = l_Lean_Syntax_isOfKind(v___x_2123_, v___x_2125_);
if (v___x_2126_ == 0)
{
lean_object* v___x_2127_; lean_object* v___x_2128_; 
lean_dec(v___x_2123_);
lean_dec(v_attributes_x3f_2119_);
lean_dec(v___y_2118_);
lean_dec(v_x_2052_);
v___x_2127_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2127_);
lean_ctor_set(v___x_2128_, 1, v___y_2121_);
return v___x_2128_;
}
else
{
lean_object* v___x_2129_; lean_object* v_macroRulesTk_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2129_ = lean_unsigned_to_nat(3u);
v_macroRulesTk_2130_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2129_);
v___x_2131_ = lean_unsigned_to_nat(4u);
v___x_2132_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2131_);
v___x_2133_ = l_Lean_Syntax_isNone(v___x_2132_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; uint8_t v___x_2135_; 
v___x_2134_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2132_);
v___x_2135_ = l_Lean_Syntax_matchesNull(v___x_2132_, v___x_2134_);
if (v___x_2135_ == 0)
{
lean_object* v___x_2136_; lean_object* v___x_2137_; 
lean_dec(v___x_2132_);
lean_dec(v_macroRulesTk_2130_);
lean_dec(v___x_2123_);
lean_dec(v_attributes_x3f_2119_);
lean_dec(v___y_2118_);
lean_dec(v_x_2052_);
v___x_2136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2136_);
lean_ctor_set(v___x_2137_, 1, v___y_2121_);
return v___x_2137_;
}
else
{
lean_object* v_kindId_x3f_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v_kindId_x3f_2138_ = l_Lean_Syntax_getArg(v___x_2132_, v___x_2129_);
v___x_2139_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_kindId_x3f_2138_);
v___x_2140_ = l_Lean_Syntax_isOfKind(v_kindId_x3f_2138_, v___x_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
lean_dec(v_kindId_x3f_2138_);
lean_dec(v___x_2132_);
lean_dec(v_macroRulesTk_2130_);
lean_dec(v___x_2123_);
lean_dec(v_attributes_x3f_2119_);
lean_dec(v___y_2118_);
lean_dec(v_x_2052_);
v___x_2141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2141_);
lean_ctor_set(v___x_2142_, 1, v___y_2121_);
return v___x_2142_;
}
else
{
lean_object* v_lbTk_x3f_2143_; lean_object* v_kindTk_x3f_2144_; lean_object* v_colonEqTk_x3f_2145_; lean_object* v_rbTk_x3f_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v_lbTk_x3f_2143_ = l_Lean_Syntax_getArg(v___x_2132_, v___x_2115_);
v_kindTk_x3f_2144_ = l_Lean_Syntax_getArg(v___x_2132_, v___y_2117_);
v_colonEqTk_x3f_2145_ = l_Lean_Syntax_getArg(v___x_2132_, v___x_2122_);
v_rbTk_x3f_2146_ = l_Lean_Syntax_getArg(v___x_2132_, v___x_2131_);
lean_dec(v___x_2132_);
v___x_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2147_, 0, v_lbTk_x3f_2143_);
v___x_2148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2148_, 0, v_kindTk_x3f_2144_);
v___x_2149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2149_, 0, v_colonEqTk_x3f_2145_);
v___x_2150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2150_, 0, v_kindId_x3f_2138_);
v___x_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2151_, 0, v_rbTk_x3f_2146_);
v___y_2082_ = v_macroRulesTk_2130_;
v___y_2083_ = v___y_2117_;
v___y_2084_ = v___x_2124_;
v___y_2085_ = v___x_2123_;
v___y_2086_ = v___y_2118_;
v___y_2087_ = v_attributes_x3f_2119_;
v_lbTk_x3f_2088_ = v___x_2147_;
v_kindTk_x3f_2089_ = v___x_2148_;
v_colonEqTk_x3f_2090_ = v___x_2149_;
v_kindId_x3f_2091_ = v___x_2150_;
v_rbTk_x3f_2092_ = v___x_2151_;
v___y_2093_ = v___y_2120_;
v___y_2094_ = v___y_2121_;
goto v___jp_2081_;
}
}
}
else
{
lean_object* v___x_2152_; 
lean_dec(v___x_2132_);
v___x_2152_ = lean_box(0);
v___y_2082_ = v_macroRulesTk_2130_;
v___y_2083_ = v___y_2117_;
v___y_2084_ = v___x_2124_;
v___y_2085_ = v___x_2123_;
v___y_2086_ = v___y_2118_;
v___y_2087_ = v_attributes_x3f_2119_;
v_lbTk_x3f_2088_ = v___x_2152_;
v_kindTk_x3f_2089_ = v___x_2152_;
v_colonEqTk_x3f_2090_ = v___x_2152_;
v_kindId_x3f_2091_ = v___x_2152_;
v_rbTk_x3f_2092_ = v___x_2152_;
v___y_2093_ = v___y_2120_;
v___y_2094_ = v___y_2121_;
goto v___jp_2081_;
}
}
}
v___jp_2153_:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v___x_2157_ = lean_unsigned_to_nat(1u);
v___x_2158_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2157_);
v___x_2159_ = l_Lean_Syntax_isNone(v___x_2158_);
if (v___x_2159_ == 0)
{
uint8_t v___x_2160_; 
lean_inc(v___x_2158_);
v___x_2160_ = l_Lean_Syntax_matchesNull(v___x_2158_, v___x_2157_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
lean_dec(v___x_2158_);
lean_dec(v_docComment_x3f_2154_);
lean_dec(v_x_2052_);
v___x_2161_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2162_, 0, v___x_2161_);
lean_ctor_set(v___x_2162_, 1, v___y_2156_);
return v___x_2162_;
}
else
{
lean_object* v_attributes_x3f_2163_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
v_attributes_x3f_2163_ = l_Lean_Syntax_getArg(v___x_2158_, v___x_2115_);
lean_dec(v___x_2158_);
v___x_2164_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_2163_);
v___x_2165_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2163_, v___x_2164_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
lean_dec(v_attributes_x3f_2163_);
lean_dec(v_docComment_x3f_2154_);
lean_dec(v_x_2052_);
v___x_2166_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2166_);
lean_ctor_set(v___x_2167_, 1, v___y_2156_);
return v___x_2167_;
}
else
{
lean_object* v___x_2168_; 
v___x_2168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2168_, 0, v_attributes_x3f_2163_);
v___y_2117_ = v___x_2157_;
v___y_2118_ = v_docComment_x3f_2154_;
v_attributes_x3f_2119_ = v___x_2168_;
v___y_2120_ = v___y_2155_;
v___y_2121_ = v___y_2156_;
goto v___jp_2116_;
}
}
}
else
{
lean_object* v___x_2169_; 
lean_dec(v___x_2158_);
v___x_2169_ = lean_box(0);
v___y_2117_ = v___x_2157_;
v___y_2118_ = v_docComment_x3f_2154_;
v_attributes_x3f_2119_ = v___x_2169_;
v___y_2120_ = v___y_2155_;
v___y_2121_ = v___y_2156_;
goto v___jp_2116_;
}
}
}
v___jp_2055_:
{
lean_object* v___x_2069_; 
v___x_2069_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2059_, v___y_2066_, v___y_2065_, v___y_2068_, v___y_2060_, v___y_2061_, v___y_2058_);
if (lean_ptr_tag(v___x_2069_) == 0)
{
lean_object* v_a_2070_; lean_object* v_a_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v_a_2070_ = lean_ctor_get(v___x_2069_, 0);
lean_inc(v_a_2070_);
v_a_2071_ = lean_ctor_get(v___x_2069_, 1);
lean_inc(v_a_2071_);
lean_dec_ref_known(v___x_2069_, 2);
v___x_2072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2072_, 0, v___y_2064_);
v___x_2073_ = lean_mk_empty_array_with_capacity(v___y_2057_);
lean_inc_ref(v___x_2073_);
v___x_2074_ = lean_array_push(v___x_2073_, v___x_2072_);
v___x_2075_ = lean_box(0);
v___x_2076_ = lean_array_push(v___x_2073_, v_a_2070_);
v___x_2077_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_2078_ = l_Lean_Fmt_fmtMetaMatchDeclaration(v___y_2063_, v___y_2067_, v___x_2074_, v___y_2056_, v___x_2075_, v___x_2076_, v___x_2077_, v___x_2075_, v___x_2075_, v___y_2062_, v___y_2061_, v_a_2071_);
lean_dec_ref(v___x_2076_);
lean_dec_ref(v___x_2074_);
return v___x_2078_;
}
else
{
lean_dec(v___y_2067_);
lean_dec(v___y_2064_);
lean_dec(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec(v___y_2056_);
return v___x_2069_;
}
}
v___jp_2081_:
{
lean_object* v___x_2095_; lean_object* v_alts_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2095_ = lean_unsigned_to_nat(5u);
v_alts_2096_ = l_Lean_Syntax_getArg(v_x_2052_, v___x_2095_);
lean_dec(v_x_2052_);
v___x_2097_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__0));
lean_inc_ref(v___y_2084_);
v___x_2098_ = l_Lean_Name_mkStr4(v___x_2079_, v___x_2080_, v___y_2084_, v___x_2097_);
lean_inc(v_alts_2096_);
v___x_2099_ = l_Lean_Syntax_isOfKind(v_alts_2096_, v___x_2098_);
lean_dec(v___x_2098_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_dec(v_alts_2096_);
lean_dec(v_rbTk_x3f_2092_);
lean_dec(v_kindId_x3f_2091_);
lean_dec(v_colonEqTk_x3f_2090_);
lean_dec(v_kindTk_x3f_2089_);
lean_dec(v_lbTk_x3f_2088_);
lean_dec(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec(v___y_2085_);
lean_dec(v___y_2082_);
v___x_2100_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2100_);
lean_ctor_set(v___x_2101_, 1, v___y_2094_);
return v___x_2101_;
}
else
{
if (!lean_is_scalar(v_kindId_x3f_2091_))
{
lean_object* v_val_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2110_; 
v_val_2103_ = lean_ctor_get(v_kindId_x3f_2091_, 0);
v_isSharedCheck_2110_ = !lean_is_exclusive(v_kindId_x3f_2091_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_2105_ = v_kindId_x3f_2091_;
v_isShared_2106_ = v_isSharedCheck_2110_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_val_2103_);
lean_dec(v_kindId_x3f_2091_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2110_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2108_; 
if (v_isShared_2106_ == 0)
{
v___x_2108_ = v___x_2105_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v_val_2103_);
v___x_2108_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
v___y_2056_ = v___y_2082_;
v___y_2057_ = v___y_2083_;
v___y_2058_ = v___y_2094_;
v___y_2059_ = v_lbTk_x3f_2088_;
v___y_2060_ = v_rbTk_x3f_2092_;
v___y_2061_ = v___y_2093_;
v___y_2062_ = v_alts_2096_;
v___y_2063_ = v___y_2086_;
v___y_2064_ = v___y_2085_;
v___y_2065_ = v_colonEqTk_x3f_2090_;
v___y_2066_ = v_kindTk_x3f_2089_;
v___y_2067_ = v___y_2087_;
v___y_2068_ = v___x_2108_;
goto v___jp_2055_;
}
}
}
else
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_box(0);
v___y_2056_ = v___y_2082_;
v___y_2057_ = v___y_2083_;
v___y_2058_ = v___y_2094_;
v___y_2059_ = v_lbTk_x3f_2088_;
v___y_2060_ = v_rbTk_x3f_2092_;
v___y_2061_ = v___y_2093_;
v___y_2062_ = v_alts_2096_;
v___y_2063_ = v___y_2086_;
v___y_2064_ = v___y_2085_;
v___y_2065_ = v_colonEqTk_x3f_2090_;
v___y_2066_ = v_kindTk_x3f_2089_;
v___y_2067_ = v___y_2087_;
v___y_2068_ = v___x_2102_;
goto v___jp_2055_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules___boxed(lean_object* v_x_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Lean_Fmt_fmtMacroRules(v_x_2183_, v_a_2184_, v_a_2185_);
lean_dec_ref(v_a_2184_);
return v_res_2186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1(){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2193_ = l_Lean_Fmt_fmtAttribute;
v___x_2194_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__2));
v___x_2195_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1));
v___x_2196_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroRules___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2193_, v___x_2194_, v___x_2195_, v___x_2196_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___boxed(lean_object* v_a_2199_){
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1();
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd(lean_object* v_x_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_){
_start:
{
lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v___y_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v_namedPrio_x3f_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v___x_2344_; uint8_t v___x_2345_; 
v___x_2344_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCmd___closed__1));
lean_inc(v_x_2207_);
v___x_2345_ = l_Lean_Syntax_isOfKind(v_x_2207_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec(v_x_2207_);
v___x_2346_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
lean_ctor_set(v___x_2347_, 1, v_a_2209_);
return v___x_2347_;
}
else
{
lean_object* v___x_2348_; lean_object* v___y_2350_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2356_; lean_object* v_namedName_x3f_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v___y_2379_; lean_object* v_prec_x3f_2380_; lean_object* v___y_2381_; lean_object* v___y_2382_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v_attributes_x3f_2399_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v_docComment_x3f_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; lean_object* v___x_2440_; uint8_t v___x_2441_; 
v___x_2348_ = lean_unsigned_to_nat(0u);
v___x_2440_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2348_);
v___x_2441_ = l_Lean_Syntax_isNone(v___x_2440_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; uint8_t v___x_2443_; 
v___x_2442_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2440_);
v___x_2443_ = l_Lean_Syntax_matchesNull(v___x_2440_, v___x_2442_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
lean_dec(v___x_2440_);
lean_dec(v_x_2207_);
v___x_2444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2444_);
lean_ctor_set(v___x_2445_, 1, v_a_2209_);
return v___x_2445_;
}
else
{
lean_object* v_docComment_x3f_2446_; lean_object* v___x_2447_; uint8_t v___x_2448_; 
v_docComment_x3f_2446_ = l_Lean_Syntax_getArg(v___x_2440_, v___x_2348_);
lean_dec(v___x_2440_);
v___x_2447_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2446_);
v___x_2448_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2446_, v___x_2447_);
if (v___x_2448_ == 0)
{
lean_object* v___x_2449_; lean_object* v___x_2450_; 
lean_dec(v_docComment_x3f_2446_);
lean_dec(v_x_2207_);
v___x_2449_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2449_);
lean_ctor_set(v___x_2450_, 1, v_a_2209_);
return v___x_2450_;
}
else
{
lean_object* v___x_2451_; 
v___x_2451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2451_, 0, v_docComment_x3f_2446_);
v_docComment_x3f_2424_ = v___x_2451_;
v___y_2425_ = v_a_2208_;
v___y_2426_ = v_a_2209_;
goto v___jp_2423_;
}
}
}
else
{
lean_object* v___x_2452_; 
lean_dec(v___x_2440_);
v___x_2452_ = lean_box(0);
v_docComment_x3f_2424_ = v___x_2452_;
v___y_2425_ = v_a_2208_;
v___y_2426_ = v_a_2209_;
goto v___jp_2423_;
}
v___jp_2349_:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; uint8_t v___x_2362_; 
v___x_2360_ = lean_unsigned_to_nat(6u);
v___x_2361_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2360_);
v___x_2362_ = l_Lean_Syntax_isNone(v___x_2361_);
if (v___x_2362_ == 0)
{
uint8_t v___x_2363_; 
lean_inc(v___x_2361_);
v___x_2363_ = l_Lean_Syntax_matchesNull(v___x_2361_, v___y_2351_);
if (v___x_2363_ == 0)
{
lean_object* v___x_2364_; lean_object* v___x_2365_; 
lean_dec(v___x_2361_);
lean_dec(v_namedName_x3f_2357_);
lean_dec(v___y_2356_);
lean_dec(v___y_2354_);
lean_dec(v___y_2353_);
lean_dec(v___y_2352_);
lean_dec(v___y_2350_);
lean_dec(v_x_2207_);
v___x_2364_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
lean_ctor_set(v___x_2365_, 1, v___y_2359_);
return v___x_2365_;
}
else
{
lean_object* v_namedPrio_x3f_2366_; lean_object* v___x_2367_; uint8_t v___x_2368_; 
v_namedPrio_x3f_2366_ = l_Lean_Syntax_getArg(v___x_2361_, v___x_2348_);
lean_dec(v___x_2361_);
v___x_2367_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_2366_);
v___x_2368_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_2366_, v___x_2367_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
lean_dec(v_namedPrio_x3f_2366_);
lean_dec(v_namedName_x3f_2357_);
lean_dec(v___y_2356_);
lean_dec(v___y_2354_);
lean_dec(v___y_2353_);
lean_dec(v___y_2352_);
lean_dec(v___y_2350_);
lean_dec(v_x_2207_);
v___x_2369_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
lean_ctor_set(v___x_2370_, 1, v___y_2359_);
return v___x_2370_;
}
else
{
lean_object* v___x_2371_; 
v___x_2371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2371_, 0, v_namedPrio_x3f_2366_);
v___y_2307_ = v___y_2350_;
v___y_2308_ = v___y_2351_;
v___y_2309_ = v_namedName_x3f_2357_;
v___y_2310_ = v___y_2353_;
v___y_2311_ = v___y_2352_;
v___y_2312_ = v___y_2354_;
v___y_2313_ = v___y_2356_;
v___y_2314_ = v___y_2355_;
v_namedPrio_x3f_2315_ = v___x_2371_;
v___y_2316_ = v___y_2358_;
v___y_2317_ = v___y_2359_;
goto v___jp_2306_;
}
}
}
else
{
lean_object* v___x_2372_; 
lean_dec(v___x_2361_);
v___x_2372_ = lean_box(0);
v___y_2307_ = v___y_2350_;
v___y_2308_ = v___y_2351_;
v___y_2309_ = v_namedName_x3f_2357_;
v___y_2310_ = v___y_2353_;
v___y_2311_ = v___y_2352_;
v___y_2312_ = v___y_2354_;
v___y_2313_ = v___y_2356_;
v___y_2314_ = v___y_2355_;
v_namedPrio_x3f_2315_ = v___x_2372_;
v___y_2316_ = v___y_2358_;
v___y_2317_ = v___y_2359_;
goto v___jp_2306_;
}
}
v___jp_2373_:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; uint8_t v___x_2385_; 
v___x_2383_ = lean_unsigned_to_nat(5u);
v___x_2384_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2383_);
v___x_2385_ = l_Lean_Syntax_isNone(v___x_2384_);
if (v___x_2385_ == 0)
{
uint8_t v___x_2386_; 
lean_inc(v___x_2384_);
v___x_2386_ = l_Lean_Syntax_matchesNull(v___x_2384_, v___y_2375_);
if (v___x_2386_ == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
lean_dec(v___x_2384_);
lean_dec(v_prec_x3f_2380_);
lean_dec(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec(v___y_2376_);
lean_dec(v___y_2374_);
lean_dec(v_x_2207_);
v___x_2387_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2387_);
lean_ctor_set(v___x_2388_, 1, v___y_2382_);
return v___x_2388_;
}
else
{
lean_object* v_namedName_x3f_2389_; lean_object* v___x_2390_; uint8_t v___x_2391_; 
v_namedName_x3f_2389_ = l_Lean_Syntax_getArg(v___x_2384_, v___x_2348_);
lean_dec(v___x_2384_);
v___x_2390_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_2389_);
v___x_2391_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_2389_, v___x_2390_);
if (v___x_2391_ == 0)
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
lean_dec(v_namedName_x3f_2389_);
lean_dec(v_prec_x3f_2380_);
lean_dec(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec(v___y_2376_);
lean_dec(v___y_2374_);
lean_dec(v_x_2207_);
v___x_2392_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2392_);
lean_ctor_set(v___x_2393_, 1, v___y_2382_);
return v___x_2393_;
}
else
{
lean_object* v___x_2394_; 
v___x_2394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2394_, 0, v_namedName_x3f_2389_);
v___y_2350_ = v___y_2374_;
v___y_2351_ = v___y_2375_;
v___y_2352_ = v___y_2376_;
v___y_2353_ = v_prec_x3f_2380_;
v___y_2354_ = v___y_2377_;
v___y_2355_ = v___y_2379_;
v___y_2356_ = v___y_2378_;
v_namedName_x3f_2357_ = v___x_2394_;
v___y_2358_ = v___y_2381_;
v___y_2359_ = v___y_2382_;
goto v___jp_2349_;
}
}
}
else
{
lean_object* v___x_2395_; 
lean_dec(v___x_2384_);
v___x_2395_ = lean_box(0);
v___y_2350_ = v___y_2374_;
v___y_2351_ = v___y_2375_;
v___y_2352_ = v___y_2376_;
v___y_2353_ = v_prec_x3f_2380_;
v___y_2354_ = v___y_2377_;
v___y_2355_ = v___y_2379_;
v___y_2356_ = v___y_2378_;
v_namedName_x3f_2357_ = v___x_2395_;
v___y_2358_ = v___y_2381_;
v___y_2359_ = v___y_2382_;
goto v___jp_2349_;
}
}
v___jp_2396_:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
v___x_2402_ = lean_unsigned_to_nat(2u);
v___x_2403_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2402_);
v___x_2404_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_2403_);
v___x_2405_ = l_Lean_Syntax_isOfKind(v___x_2403_, v___x_2404_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; lean_object* v___x_2407_; 
lean_dec(v___x_2403_);
lean_dec(v_attributes_x3f_2399_);
lean_dec(v___y_2397_);
lean_dec(v_x_2207_);
v___x_2406_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2406_);
lean_ctor_set(v___x_2407_, 1, v___y_2401_);
return v___x_2407_;
}
else
{
lean_object* v___x_2408_; lean_object* v_syntaxTk_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; uint8_t v___x_2412_; 
v___x_2408_ = lean_unsigned_to_nat(3u);
v_syntaxTk_2409_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2408_);
v___x_2410_ = lean_unsigned_to_nat(4u);
v___x_2411_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2410_);
v___x_2412_ = l_Lean_Syntax_isNone(v___x_2411_);
if (v___x_2412_ == 0)
{
uint8_t v___x_2413_; 
lean_inc(v___x_2411_);
v___x_2413_ = l_Lean_Syntax_matchesNull(v___x_2411_, v___y_2398_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; lean_object* v___x_2415_; 
lean_dec(v___x_2411_);
lean_dec(v_syntaxTk_2409_);
lean_dec(v___x_2403_);
lean_dec(v_attributes_x3f_2399_);
lean_dec(v___y_2397_);
lean_dec(v_x_2207_);
v___x_2414_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
lean_ctor_set(v___x_2415_, 1, v___y_2401_);
return v___x_2415_;
}
else
{
lean_object* v_prec_x3f_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; 
v_prec_x3f_2416_ = l_Lean_Syntax_getArg(v___x_2411_, v___x_2348_);
lean_dec(v___x_2411_);
v___x_2417_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_2416_);
v___x_2418_ = l_Lean_Syntax_isOfKind(v_prec_x3f_2416_, v___x_2417_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2419_; lean_object* v___x_2420_; 
lean_dec(v_prec_x3f_2416_);
lean_dec(v_syntaxTk_2409_);
lean_dec(v___x_2403_);
lean_dec(v_attributes_x3f_2399_);
lean_dec(v___y_2397_);
lean_dec(v_x_2207_);
v___x_2419_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___y_2401_);
return v___x_2420_;
}
else
{
lean_object* v___x_2421_; 
v___x_2421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2421_, 0, v_prec_x3f_2416_);
v___y_2374_ = v___y_2397_;
v___y_2375_ = v___y_2398_;
v___y_2376_ = v_attributes_x3f_2399_;
v___y_2377_ = v___x_2403_;
v___y_2378_ = v_syntaxTk_2409_;
v___y_2379_ = v___x_2402_;
v_prec_x3f_2380_ = v___x_2421_;
v___y_2381_ = v___y_2400_;
v___y_2382_ = v___y_2401_;
goto v___jp_2373_;
}
}
}
else
{
lean_object* v___x_2422_; 
lean_dec(v___x_2411_);
v___x_2422_ = lean_box(0);
v___y_2374_ = v___y_2397_;
v___y_2375_ = v___y_2398_;
v___y_2376_ = v_attributes_x3f_2399_;
v___y_2377_ = v___x_2403_;
v___y_2378_ = v_syntaxTk_2409_;
v___y_2379_ = v___x_2402_;
v_prec_x3f_2380_ = v___x_2422_;
v___y_2381_ = v___y_2400_;
v___y_2382_ = v___y_2401_;
goto v___jp_2373_;
}
}
}
v___jp_2423_:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; 
v___x_2427_ = lean_unsigned_to_nat(1u);
v___x_2428_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2427_);
v___x_2429_ = l_Lean_Syntax_isNone(v___x_2428_);
if (v___x_2429_ == 0)
{
uint8_t v___x_2430_; 
lean_inc(v___x_2428_);
v___x_2430_ = l_Lean_Syntax_matchesNull(v___x_2428_, v___x_2427_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
lean_dec(v___x_2428_);
lean_dec(v_docComment_x3f_2424_);
lean_dec(v_x_2207_);
v___x_2431_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
lean_ctor_set(v___x_2432_, 1, v___y_2426_);
return v___x_2432_;
}
else
{
lean_object* v_attributes_x3f_2433_; lean_object* v___x_2434_; uint8_t v___x_2435_; 
v_attributes_x3f_2433_ = l_Lean_Syntax_getArg(v___x_2428_, v___x_2348_);
lean_dec(v___x_2428_);
v___x_2434_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_2433_);
v___x_2435_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2433_, v___x_2434_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
lean_dec(v_attributes_x3f_2433_);
lean_dec(v_docComment_x3f_2424_);
lean_dec(v_x_2207_);
v___x_2436_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
lean_ctor_set(v___x_2437_, 1, v___y_2426_);
return v___x_2437_;
}
else
{
lean_object* v___x_2438_; 
v___x_2438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2438_, 0, v_attributes_x3f_2433_);
v___y_2397_ = v_docComment_x3f_2424_;
v___y_2398_ = v___x_2427_;
v_attributes_x3f_2399_ = v___x_2438_;
v___y_2400_ = v___y_2425_;
v___y_2401_ = v___y_2426_;
goto v___jp_2396_;
}
}
}
else
{
lean_object* v___x_2439_; 
lean_dec(v___x_2428_);
v___x_2439_ = lean_box(0);
v___y_2397_ = v_docComment_x3f_2424_;
v___y_2398_ = v___x_2427_;
v_attributes_x3f_2399_ = v___x_2439_;
v___y_2400_ = v___y_2425_;
v___y_2401_ = v___y_2426_;
goto v___jp_2396_;
}
}
}
v___jp_2210_:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2225_ = lean_mk_empty_array_with_capacity(v___y_2218_);
v___x_2226_ = lean_array_push(v___x_2225_, v___y_2216_);
v___x_2227_ = lean_array_push(v___x_2226_, v___y_2219_);
v___x_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2228_, 0, v___y_2217_);
v___x_2229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2229_, 0, v___y_2213_);
v___x_2230_ = l_Lean_Fmt_fmtMetaDeclarationSignature(v___y_2223_, v___y_2224_, v___x_2227_, v___y_2221_, v___x_2228_, v___x_2229_, v___y_2220_, v___y_2214_);
lean_dec_ref(v___x_2227_);
if (lean_ptr_tag(v___x_2230_) == 0)
{
lean_object* v_a_2231_; lean_object* v_a_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v_a_2231_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_a_2231_);
v_a_2232_ = lean_ctor_get(v___x_2230_, 1);
lean_inc(v_a_2232_);
lean_dec_ref_known(v___x_2230_, 2);
v___x_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2233_, 0, v___y_2222_);
v___x_2234_ = lean_mk_empty_array_with_capacity(v___y_2212_);
v___x_2235_ = lean_array_push(v___x_2234_, v___x_2233_);
v___x_2236_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2211_, v___y_2215_, v___x_2235_, v_a_2231_, v___y_2220_, v_a_2232_);
lean_dec_ref(v___x_2235_);
return v___x_2236_;
}
else
{
lean_dec(v___y_2222_);
lean_dec(v___y_2215_);
lean_dec(v___y_2211_);
return v___x_2230_;
}
}
v___jp_2237_:
{
lean_object* v___x_2252_; 
v___x_2252_ = l_Lean_Fmt_fmt_x3f(v___y_2251_, v___y_2247_, v___y_2248_);
if (lean_ptr_tag(v___x_2252_) == 0)
{
lean_object* v_a_2253_; lean_object* v_a_2254_; lean_object* v___x_2255_; 
v_a_2253_ = lean_ctor_get(v___x_2252_, 0);
lean_inc(v_a_2253_);
v_a_2254_ = lean_ctor_get(v___x_2252_, 1);
lean_inc(v_a_2254_);
lean_dec_ref_known(v___x_2252_, 2);
v___x_2255_ = l_Lean_Fmt_fmtArray___redArg(v___y_2245_, v___y_2247_, v_a_2254_);
if (lean_ptr_tag(v___x_2255_) == 0)
{
lean_object* v_a_2256_; lean_object* v_a_2257_; lean_object* v___x_2258_; 
v_a_2256_ = lean_ctor_get(v___x_2255_, 0);
lean_inc(v_a_2256_);
v_a_2257_ = lean_ctor_get(v___x_2255_, 1);
lean_inc(v_a_2257_);
lean_dec_ref_known(v___x_2255_, 2);
v___x_2258_ = l_Lean_Fmt_Layouts_fill(v_a_2256_);
lean_dec(v_a_2256_);
if (!lean_is_scalar(v___y_2242_))
{
lean_object* v_val_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2267_; 
v_val_2260_ = lean_ctor_get(v___y_2242_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v___y_2242_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2262_ = v___y_2242_;
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_val_2260_);
lean_dec(v___y_2242_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v___x_2265_; 
if (v_isShared_2263_ == 0)
{
v___x_2265_ = v___x_2262_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_val_2260_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
v___y_2211_ = v___y_2238_;
v___y_2212_ = v___y_2239_;
v___y_2213_ = v___y_2240_;
v___y_2214_ = v_a_2257_;
v___y_2215_ = v___y_2241_;
v___y_2216_ = v___y_2243_;
v___y_2217_ = v___y_2244_;
v___y_2218_ = v___y_2246_;
v___y_2219_ = v_a_2253_;
v___y_2220_ = v___y_2247_;
v___y_2221_ = v___x_2258_;
v___y_2222_ = v___y_2249_;
v___y_2223_ = v___y_2250_;
v___y_2224_ = v___x_2265_;
goto v___jp_2210_;
}
}
}
else
{
lean_object* v___x_2259_; 
v___x_2259_ = lean_box(0);
v___y_2211_ = v___y_2238_;
v___y_2212_ = v___y_2239_;
v___y_2213_ = v___y_2240_;
v___y_2214_ = v_a_2257_;
v___y_2215_ = v___y_2241_;
v___y_2216_ = v___y_2243_;
v___y_2217_ = v___y_2244_;
v___y_2218_ = v___y_2246_;
v___y_2219_ = v_a_2253_;
v___y_2220_ = v___y_2247_;
v___y_2221_ = v___x_2258_;
v___y_2222_ = v___y_2249_;
v___y_2223_ = v___y_2250_;
v___y_2224_ = v___x_2259_;
goto v___jp_2210_;
}
}
else
{
lean_object* v_a_2268_; lean_object* v_a_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2276_; 
lean_dec(v_a_2253_);
lean_dec(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec(v___y_2241_);
lean_dec(v___y_2240_);
lean_dec(v___y_2238_);
v_a_2268_ = lean_ctor_get(v___x_2255_, 0);
v_a_2269_ = lean_ctor_get(v___x_2255_, 1);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2255_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2271_ = v___x_2255_;
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_a_2269_);
lean_inc(v_a_2268_);
lean_dec(v___x_2255_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___x_2274_; 
if (v_isShared_2272_ == 0)
{
v___x_2274_ = v___x_2271_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v_a_2268_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v_a_2269_);
v___x_2274_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
return v___x_2274_;
}
}
}
}
else
{
lean_dec(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec(v___y_2241_);
lean_dec(v___y_2240_);
lean_dec(v___y_2238_);
return v___x_2252_;
}
}
v___jp_2277_:
{
lean_object* v___x_2292_; 
v___x_2292_ = l_Lean_Fmt_fmt_x3f(v___y_2291_, v___y_2288_, v___y_2283_);
if (lean_ptr_tag(v___x_2292_) == 0)
{
if (!lean_is_scalar(v___y_2287_))
{
lean_object* v_a_2296_; lean_object* v_a_2297_; lean_object* v_val_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2305_; 
v_a_2296_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_a_2296_);
v_a_2297_ = lean_ctor_get(v___x_2292_, 1);
lean_inc(v_a_2297_);
lean_dec_ref_known(v___x_2292_, 2);
v_val_2298_ = lean_ctor_get(v___y_2287_, 0);
v_isSharedCheck_2305_ = !lean_is_exclusive(v___y_2287_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2300_ = v___y_2287_;
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_val_2298_);
lean_dec(v___y_2287_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2303_; 
if (v_isShared_2301_ == 0)
{
v___x_2303_ = v___x_2300_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_val_2298_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
v___y_2238_ = v___y_2278_;
v___y_2239_ = v___y_2279_;
v___y_2240_ = v___y_2280_;
v___y_2241_ = v___y_2281_;
v___y_2242_ = v___y_2282_;
v___y_2243_ = v_a_2296_;
v___y_2244_ = v___y_2284_;
v___y_2245_ = v___y_2285_;
v___y_2246_ = v___y_2286_;
v___y_2247_ = v___y_2288_;
v___y_2248_ = v_a_2297_;
v___y_2249_ = v___y_2289_;
v___y_2250_ = v___y_2290_;
v___y_2251_ = v___x_2303_;
goto v___jp_2237_;
}
}
}
else
{
lean_object* v_a_2293_; lean_object* v_a_2294_; lean_object* v___x_2295_; 
v_a_2293_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_a_2293_);
v_a_2294_ = lean_ctor_get(v___x_2292_, 1);
lean_inc(v_a_2294_);
lean_dec_ref_known(v___x_2292_, 2);
v___x_2295_ = lean_box(0);
v___y_2238_ = v___y_2278_;
v___y_2239_ = v___y_2279_;
v___y_2240_ = v___y_2280_;
v___y_2241_ = v___y_2281_;
v___y_2242_ = v___y_2282_;
v___y_2243_ = v_a_2293_;
v___y_2244_ = v___y_2284_;
v___y_2245_ = v___y_2285_;
v___y_2246_ = v___y_2286_;
v___y_2247_ = v___y_2288_;
v___y_2248_ = v_a_2294_;
v___y_2249_ = v___y_2289_;
v___y_2250_ = v___y_2290_;
v___y_2251_ = v___x_2295_;
goto v___jp_2237_;
}
}
else
{
lean_dec(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec(v___y_2280_);
lean_dec(v___y_2278_);
return v___x_2292_;
}
}
v___jp_2306_:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; size_t v_sz_2321_; size_t v___x_2322_; lean_object* v___x_2323_; 
v___x_2318_ = lean_unsigned_to_nat(7u);
v___x_2319_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2318_);
v___x_2320_ = l_Lean_Syntax_getArgs(v___x_2319_);
lean_dec(v___x_2319_);
v_sz_2321_ = lean_array_size(v___x_2320_);
v___x_2322_ = ((size_t)0ULL);
v___x_2323_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_2321_, v___x_2322_, v___x_2320_);
if (!lean_is_scalar(v___x_2323_))
{
lean_object* v_val_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; uint8_t v___x_2330_; 
v_val_2326_ = lean_ctor_get(v___x_2323_, 0);
lean_inc(v_val_2326_);
lean_dec_ref_known(v___x_2323_, 1);
v___x_2327_ = lean_unsigned_to_nat(9u);
v___x_2328_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2327_);
v___x_2329_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2328_);
v___x_2330_ = l_Lean_Syntax_isOfKind(v___x_2328_, v___x_2329_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
lean_dec(v___x_2328_);
lean_dec(v_val_2326_);
lean_dec(v_namedPrio_x3f_2315_);
lean_dec(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v___y_2307_);
lean_dec(v_x_2207_);
v___x_2331_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
lean_ctor_set(v___x_2332_, 1, v___y_2317_);
return v___x_2332_;
}
else
{
lean_object* v___x_2333_; lean_object* v_colonTk_2334_; 
v___x_2333_ = lean_unsigned_to_nat(8u);
v_colonTk_2334_ = l_Lean_Syntax_getArg(v_x_2207_, v___x_2333_);
lean_dec(v_x_2207_);
if (!lean_is_scalar(v___y_2309_))
{
lean_object* v_val_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2343_; 
v_val_2336_ = lean_ctor_get(v___y_2309_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v___y_2309_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2338_ = v___y_2309_;
v_isShared_2339_ = v_isSharedCheck_2343_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_val_2336_);
lean_dec(v___y_2309_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2343_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2341_; 
if (v_isShared_2339_ == 0)
{
v___x_2341_ = v___x_2338_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v_val_2336_);
v___x_2341_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
v___y_2278_ = v___y_2307_;
v___y_2279_ = v___y_2308_;
v___y_2280_ = v___x_2328_;
v___y_2281_ = v___y_2311_;
v___y_2282_ = v___y_2310_;
v___y_2283_ = v___y_2317_;
v___y_2284_ = v_colonTk_2334_;
v___y_2285_ = v_val_2326_;
v___y_2286_ = v___y_2314_;
v___y_2287_ = v_namedPrio_x3f_2315_;
v___y_2288_ = v___y_2316_;
v___y_2289_ = v___y_2312_;
v___y_2290_ = v___y_2313_;
v___y_2291_ = v___x_2341_;
goto v___jp_2277_;
}
}
}
else
{
lean_object* v___x_2335_; 
v___x_2335_ = lean_box(0);
v___y_2278_ = v___y_2307_;
v___y_2279_ = v___y_2308_;
v___y_2280_ = v___x_2328_;
v___y_2281_ = v___y_2311_;
v___y_2282_ = v___y_2310_;
v___y_2283_ = v___y_2317_;
v___y_2284_ = v_colonTk_2334_;
v___y_2285_ = v_val_2326_;
v___y_2286_ = v___y_2314_;
v___y_2287_ = v_namedPrio_x3f_2315_;
v___y_2288_ = v___y_2316_;
v___y_2289_ = v___y_2312_;
v___y_2290_ = v___y_2313_;
v___y_2291_ = v___x_2335_;
goto v___jp_2277_;
}
}
}
else
{
lean_object* v___x_2324_; lean_object* v___x_2325_; 
lean_dec(v_namedPrio_x3f_2315_);
lean_dec(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v___y_2307_);
lean_dec(v_x_2207_);
v___x_2324_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2325_, 0, v___x_2324_);
lean_ctor_set(v___x_2325_, 1, v___y_2317_);
return v___x_2325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd___boxed(lean_object* v_x_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_){
_start:
{
lean_object* v_res_2456_; 
v_res_2456_ = l_Lean_Fmt_fmtSyntaxCmd(v_x_2453_, v_a_2454_, v_a_2455_);
lean_dec_ref(v_a_2454_);
return v_res_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1(){
_start:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2463_ = l_Lean_Fmt_fmtAttribute;
v___x_2464_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCmd___closed__1));
v___x_2465_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1));
v___x_2466_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2463_, v___x_2464_, v___x_2465_, v___x_2466_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___boxed(lean_object* v_a_2469_){
_start:
{
lean_object* v_res_2470_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1();
v_res_2470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2470_, 0, _res.v0);
}
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev(lean_object* v_x_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_){
_start:
{
lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___x_2491_; uint8_t v___x_2492_; lean_object* v___y_2494_; lean_object* v_visibility_x3f_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; 
v___x_2491_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAbbrev___closed__1));
lean_inc(v_x_2477_);
v___x_2492_ = l_Lean_Syntax_isOfKind(v_x_2477_, v___x_2491_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2556_; lean_object* v___x_2557_; 
lean_dec(v_x_2477_);
v___x_2556_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2556_);
lean_ctor_set(v___x_2557_, 1, v_a_2479_);
return v___x_2557_;
}
else
{
lean_object* v___x_2558_; lean_object* v_docComment_x3f_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v___x_2558_ = lean_unsigned_to_nat(0u);
v___x_2572_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2558_);
v___x_2573_ = l_Lean_Syntax_isNone(v___x_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; uint8_t v___x_2575_; 
v___x_2574_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2572_);
v___x_2575_ = l_Lean_Syntax_matchesNull(v___x_2572_, v___x_2574_);
if (v___x_2575_ == 0)
{
lean_object* v___x_2576_; lean_object* v___x_2577_; 
lean_dec(v___x_2572_);
lean_dec(v_x_2477_);
v___x_2576_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
lean_ctor_set(v___x_2577_, 1, v_a_2479_);
return v___x_2577_;
}
else
{
lean_object* v_docComment_x3f_2578_; lean_object* v___x_2579_; uint8_t v___x_2580_; 
v_docComment_x3f_2578_ = l_Lean_Syntax_getArg(v___x_2572_, v___x_2558_);
lean_dec(v___x_2572_);
v___x_2579_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2578_);
v___x_2580_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2578_, v___x_2579_);
if (v___x_2580_ == 0)
{
lean_object* v___x_2581_; lean_object* v___x_2582_; 
lean_dec(v_docComment_x3f_2578_);
lean_dec(v_x_2477_);
v___x_2581_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2581_);
lean_ctor_set(v___x_2582_, 1, v_a_2479_);
return v___x_2582_;
}
else
{
lean_object* v___x_2583_; 
v___x_2583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2583_, 0, v_docComment_x3f_2578_);
v_docComment_x3f_2560_ = v___x_2583_;
v___y_2561_ = v_a_2478_;
v___y_2562_ = v_a_2479_;
goto v___jp_2559_;
}
}
}
else
{
lean_object* v___x_2584_; 
lean_dec(v___x_2572_);
v___x_2584_ = lean_box(0);
v_docComment_x3f_2560_ = v___x_2584_;
v___y_2561_ = v_a_2478_;
v___y_2562_ = v_a_2479_;
goto v___jp_2559_;
}
v___jp_2559_:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2563_ = lean_unsigned_to_nat(1u);
v___x_2564_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2563_);
v___x_2565_ = l_Lean_Syntax_isNone(v___x_2564_);
if (v___x_2565_ == 0)
{
uint8_t v___x_2566_; 
lean_inc(v___x_2564_);
v___x_2566_ = l_Lean_Syntax_matchesNull(v___x_2564_, v___x_2563_);
if (v___x_2566_ == 0)
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
lean_dec(v___x_2564_);
lean_dec(v_docComment_x3f_2560_);
lean_dec(v_x_2477_);
v___x_2567_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2567_);
lean_ctor_set(v___x_2568_, 1, v___y_2562_);
return v___x_2568_;
}
else
{
lean_object* v_visibility_x3f_2569_; lean_object* v___x_2570_; 
v_visibility_x3f_2569_ = l_Lean_Syntax_getArg(v___x_2564_, v___x_2558_);
lean_dec(v___x_2564_);
v___x_2570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2570_, 0, v_visibility_x3f_2569_);
v___y_2494_ = v_docComment_x3f_2560_;
v_visibility_x3f_2495_ = v___x_2570_;
v___y_2496_ = v___y_2561_;
v___y_2497_ = v___y_2562_;
goto v___jp_2493_;
}
}
else
{
lean_object* v___x_2571_; 
lean_dec(v___x_2564_);
v___x_2571_ = lean_box(0);
v___y_2494_ = v_docComment_x3f_2560_;
v_visibility_x3f_2495_ = v___x_2571_;
v___y_2496_ = v___y_2561_;
v___y_2497_ = v___y_2562_;
goto v___jp_2493_;
}
}
}
v___jp_2480_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2487_ = lean_unsigned_to_nat(1u);
v___x_2488_ = lean_mk_empty_array_with_capacity(v___x_2487_);
v___x_2489_ = lean_array_push(v___x_2488_, v___y_2486_);
v___x_2490_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2481_, v___y_2484_, v___x_2489_, v___y_2485_, v___y_2483_, v___y_2482_);
lean_dec_ref(v___x_2489_);
return v___x_2490_;
}
v___jp_2493_:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; uint8_t v___x_2501_; 
v___x_2498_ = lean_unsigned_to_nat(3u);
v___x_2499_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2498_);
v___x_2500_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2499_);
v___x_2501_ = l_Lean_Syntax_isOfKind(v___x_2499_, v___x_2500_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
lean_dec(v___x_2499_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
lean_dec(v_x_2477_);
v___x_2502_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v___y_2497_);
return v___x_2503_;
}
else
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; size_t v_sz_2507_; size_t v___x_2508_; lean_object* v___x_2509_; 
v___x_2504_ = lean_unsigned_to_nat(5u);
v___x_2505_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2504_);
v___x_2506_ = l_Lean_Syntax_getArgs(v___x_2505_);
lean_dec(v___x_2505_);
v_sz_2507_ = lean_array_size(v___x_2506_);
v___x_2508_ = ((size_t)0ULL);
v___x_2509_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_2507_, v___x_2508_, v___x_2506_);
if (!lean_is_scalar(v___x_2509_))
{
lean_object* v_val_2512_; lean_object* v___x_2513_; lean_object* v_syntaxTk_2514_; lean_object* v___x_2515_; 
v_val_2512_ = lean_ctor_get(v___x_2509_, 0);
lean_inc(v_val_2512_);
lean_dec_ref_known(v___x_2509_, 1);
v___x_2513_ = lean_unsigned_to_nat(2u);
v_syntaxTk_2514_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2513_);
v___x_2515_ = l_Lean_Fmt_fmt(v_syntaxTk_2514_, v___y_2496_, v___y_2497_);
if (lean_ptr_tag(v___x_2515_) == 0)
{
lean_object* v_a_2516_; lean_object* v_a_2517_; lean_object* v___x_2518_; 
v_a_2516_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_a_2516_);
v_a_2517_ = lean_ctor_get(v___x_2515_, 1);
lean_inc(v_a_2517_);
lean_dec_ref_known(v___x_2515_, 2);
v___x_2518_ = l_Lean_Fmt_fmt(v___x_2499_, v___y_2496_, v_a_2517_);
if (lean_ptr_tag(v___x_2518_) == 0)
{
lean_object* v_a_2519_; lean_object* v_a_2520_; lean_object* v___x_2521_; lean_object* v_colonEqTk_2522_; uint8_t v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v_a_2519_ = lean_ctor_get(v___x_2518_, 0);
lean_inc(v_a_2519_);
v_a_2520_ = lean_ctor_get(v___x_2518_, 1);
lean_inc(v_a_2520_);
lean_dec_ref_known(v___x_2518_, 2);
v___x_2521_ = lean_unsigned_to_nat(4u);
v_colonEqTk_2522_ = l_Lean_Syntax_getArg(v_x_2477_, v___x_2521_);
lean_dec(v_x_2477_);
v___x_2523_ = 0;
v___x_2524_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2524_, 0, v___x_2492_);
lean_ctor_set_uint8(v___x_2524_, 1, v___x_2523_);
lean_ctor_set_uint8(v___x_2524_, 2, v___x_2523_);
lean_ctor_set_uint8(v___x_2524_, 3, v___x_2523_);
v___x_2525_ = l_Lean_Fmt_fmt(v_colonEqTk_2522_, v___y_2496_, v_a_2520_);
if (lean_ptr_tag(v___x_2525_) == 0)
{
lean_object* v_a_2526_; lean_object* v_a_2527_; lean_object* v___x_2528_; 
v_a_2526_ = lean_ctor_get(v___x_2525_, 0);
lean_inc(v_a_2526_);
v_a_2527_ = lean_ctor_get(v___x_2525_, 1);
lean_inc(v_a_2527_);
lean_dec_ref_known(v___x_2525_, 2);
v___x_2528_ = l_Lean_Fmt_fmtArray___redArg(v_val_2512_, v___y_2496_, v_a_2527_);
if (lean_ptr_tag(v___x_2528_) == 0)
{
lean_object* v_a_2529_; lean_object* v_a_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; 
v_a_2529_ = lean_ctor_get(v___x_2528_, 0);
lean_inc(v_a_2529_);
v_a_2530_ = lean_ctor_get(v___x_2528_, 1);
lean_inc(v_a_2530_);
lean_dec_ref_known(v___x_2528_, 2);
v___x_2531_ = lean_mk_empty_array_with_capacity(v___x_2513_);
v___x_2532_ = lean_array_push(v___x_2531_, v_a_2516_);
v___x_2533_ = lean_array_push(v___x_2532_, v_a_2519_);
v___x_2534_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2533_, v___x_2524_);
v___x_2535_ = l_Lean_Fmt_Layouts_fill(v_a_2529_);
lean_dec(v_a_2529_);
v___x_2536_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_2535_);
v___x_2537_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_2534_, v_a_2526_, v___x_2536_, v___x_2523_);
v___x_2538_ = lean_box(0);
if (!lean_is_scalar(v_visibility_x3f_2495_))
{
lean_object* v_val_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
v_val_2539_ = lean_ctor_get(v_visibility_x3f_2495_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v_visibility_x3f_2495_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v_visibility_x3f_2495_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_val_2539_);
lean_dec(v_visibility_x3f_2495_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_val_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
v___y_2481_ = v___y_2494_;
v___y_2482_ = v_a_2530_;
v___y_2483_ = v___y_2496_;
v___y_2484_ = v___x_2538_;
v___y_2485_ = v___x_2537_;
v___y_2486_ = v___x_2544_;
goto v___jp_2480_;
}
}
}
else
{
v___y_2481_ = v___y_2494_;
v___y_2482_ = v_a_2530_;
v___y_2483_ = v___y_2496_;
v___y_2484_ = v___x_2538_;
v___y_2485_ = v___x_2537_;
v___y_2486_ = v___x_2538_;
goto v___jp_2480_;
}
}
else
{
lean_object* v_a_2547_; lean_object* v_a_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2555_; 
lean_dec(v_a_2526_);
lean_dec_ref_known(v___x_2524_, 0);
lean_dec(v_a_2519_);
lean_dec(v_a_2516_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
v_a_2547_ = lean_ctor_get(v___x_2528_, 0);
v_a_2548_ = lean_ctor_get(v___x_2528_, 1);
v_isSharedCheck_2555_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2550_ = v___x_2528_;
v_isShared_2551_ = v_isSharedCheck_2555_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_a_2548_);
lean_inc(v_a_2547_);
lean_dec(v___x_2528_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2555_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2553_; 
if (v_isShared_2551_ == 0)
{
v___x_2553_ = v___x_2550_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v_a_2547_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_a_2548_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
return v___x_2553_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_2524_, 0);
lean_dec(v_a_2519_);
lean_dec(v_a_2516_);
lean_dec(v_val_2512_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
return v___x_2525_;
}
}
else
{
lean_dec(v_a_2516_);
lean_dec(v_val_2512_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
lean_dec(v_x_2477_);
return v___x_2518_;
}
}
else
{
lean_dec(v_val_2512_);
lean_dec(v___x_2499_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
lean_dec(v_x_2477_);
return v___x_2515_;
}
}
else
{
lean_object* v___x_2510_; lean_object* v___x_2511_; 
lean_dec(v___x_2499_);
lean_dec(v_visibility_x3f_2495_);
lean_dec(v___y_2494_);
lean_dec(v_x_2477_);
v___x_2510_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2510_);
lean_ctor_set(v___x_2511_, 1, v___y_2497_);
return v___x_2511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev___boxed(lean_object* v_x_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Lean_Fmt_fmtSyntaxAbbrev(v_x_2585_, v_a_2586_, v_a_2587_);
lean_dec_ref(v_a_2586_);
return v_res_2588_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1(){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; 
v___x_2595_ = l_Lean_Fmt_fmtAttribute;
v___x_2596_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAbbrev___closed__1));
v___x_2597_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1));
v___x_2598_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2595_, v___x_2596_, v___x_2597_, v___x_2598_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___boxed(lean_object* v_a_2601_){
_start:
{
lean_object* v_res_2602_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1();
v_res_2602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2602_, 0, _res.v0);
}
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth(lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v___x_2606_; 
v___x_2606_ = l_Lean_Fmt_fmtAtomic(v_a_2603_, v_a_2604_, v_a_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth___boxed(lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Lean_Fmt_fmtCatBehaviorBoth(v_a_2607_, v_a_2608_, v_a_2609_);
lean_dec_ref(v_a_2608_);
return v_res_2610_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1(){
_start:
{
lean_object* v___f_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___f_2623_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_2624_ = l_Lean_Fmt_fmtAttribute;
v___x_2625_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1));
v___x_2626_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2624_, v___x_2625_, v___x_2626_, v___f_2623_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___boxed(lean_object* v_a_2629_){
_start:
{
lean_object* v_res_2630_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1();
v_res_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2630_, 0, _res.v0);
}
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol(lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_){
_start:
{
lean_object* v___x_2634_; 
v___x_2634_ = l_Lean_Fmt_fmtAtomic(v_a_2631_, v_a_2632_, v_a_2633_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol___boxed(lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l_Lean_Fmt_fmtCatBehaviorSymbol(v_a_2635_, v_a_2636_, v_a_2637_);
lean_dec_ref(v_a_2636_);
return v_res_2638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1(){
_start:
{
lean_object* v___f_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v___f_2651_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_2652_ = l_Lean_Fmt_fmtAttribute;
v___x_2653_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1));
v___x_2654_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2652_, v___x_2653_, v___x_2654_, v___f_2651_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___boxed(lean_object* v_a_2657_){
_start:
{
lean_object* v_res_2658_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1();
v_res_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2658_, 0, _res.v0);
}
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat(lean_object* v_x_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_){
_start:
{
lean_object* v___x_2668_; uint8_t v___x_2669_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2737_; lean_object* v___y_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v_lbTk_x3f_2741_; lean_object* v_behaviorTk_x3f_2742_; lean_object* v_colonEqTk_x3f_2743_; lean_object* v_behavior_x3f_2744_; lean_object* v_rbTk_x3f_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; 
v___x_2668_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1));
lean_inc(v_x_2665_);
v___x_2669_ = l_Lean_Syntax_isOfKind(v_x_2665_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
lean_dec(v_x_2665_);
v___x_2757_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2757_);
lean_ctor_set(v___x_2758_, 1, v_a_2667_);
return v___x_2758_;
}
else
{
lean_object* v___x_2759_; lean_object* v_docComment_x3f_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2759_ = lean_unsigned_to_nat(0u);
v___x_2791_ = l_Lean_Syntax_getArg(v_x_2665_, v___x_2759_);
v___x_2792_ = l_Lean_Syntax_isNone(v___x_2791_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2791_);
v___x_2794_ = l_Lean_Syntax_matchesNull(v___x_2791_, v___x_2793_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; lean_object* v___x_2796_; 
lean_dec(v___x_2791_);
lean_dec(v_x_2665_);
v___x_2795_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
lean_ctor_set(v___x_2796_, 1, v_a_2667_);
return v___x_2796_;
}
else
{
lean_object* v_docComment_x3f_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; 
v_docComment_x3f_2797_ = l_Lean_Syntax_getArg(v___x_2791_, v___x_2759_);
lean_dec(v___x_2791_);
v___x_2798_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2797_);
v___x_2799_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2797_, v___x_2798_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
lean_dec(v_docComment_x3f_2797_);
lean_dec(v_x_2665_);
v___x_2800_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2801_, 0, v___x_2800_);
lean_ctor_set(v___x_2801_, 1, v_a_2667_);
return v___x_2801_;
}
else
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2802_, 0, v_docComment_x3f_2797_);
v_docComment_x3f_2761_ = v___x_2802_;
v___y_2762_ = v_a_2666_;
v___y_2763_ = v_a_2667_;
goto v___jp_2760_;
}
}
}
else
{
lean_object* v___x_2803_; 
lean_dec(v___x_2791_);
v___x_2803_ = lean_box(0);
v_docComment_x3f_2761_ = v___x_2803_;
v___y_2762_ = v_a_2666_;
v___y_2763_ = v_a_2667_;
goto v___jp_2760_;
}
v___jp_2760_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; uint8_t v___x_2767_; 
v___x_2764_ = lean_unsigned_to_nat(2u);
v___x_2765_ = l_Lean_Syntax_getArg(v_x_2665_, v___x_2764_);
v___x_2766_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2765_);
v___x_2767_ = l_Lean_Syntax_isOfKind(v___x_2765_, v___x_2766_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
lean_dec(v___x_2765_);
lean_dec(v_docComment_x3f_2761_);
lean_dec(v_x_2665_);
v___x_2768_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2769_, 0, v___x_2768_);
lean_ctor_set(v___x_2769_, 1, v___y_2763_);
return v___x_2769_;
}
else
{
lean_object* v___x_2770_; lean_object* v_declareSyntaxCatTk_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; uint8_t v___x_2774_; 
v___x_2770_ = lean_unsigned_to_nat(1u);
v_declareSyntaxCatTk_2771_ = l_Lean_Syntax_getArg(v_x_2665_, v___x_2770_);
v___x_2772_ = lean_unsigned_to_nat(3u);
v___x_2773_ = l_Lean_Syntax_getArg(v_x_2665_, v___x_2772_);
lean_dec(v_x_2665_);
v___x_2774_ = l_Lean_Syntax_isNone(v___x_2773_);
if (v___x_2774_ == 0)
{
lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2773_);
v___x_2776_ = l_Lean_Syntax_matchesNull(v___x_2773_, v___x_2775_);
if (v___x_2776_ == 0)
{
lean_object* v___x_2777_; lean_object* v___x_2778_; 
lean_dec(v___x_2773_);
lean_dec(v_declareSyntaxCatTk_2771_);
lean_dec(v___x_2765_);
lean_dec(v_docComment_x3f_2761_);
v___x_2777_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2777_);
lean_ctor_set(v___x_2778_, 1, v___y_2763_);
return v___x_2778_;
}
else
{
lean_object* v_lbTk_x3f_2779_; lean_object* v_behaviorTk_x3f_2780_; lean_object* v_colonEqTk_x3f_2781_; lean_object* v_behavior_x3f_2782_; lean_object* v___x_2783_; lean_object* v_rbTk_x3f_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; 
v_lbTk_x3f_2779_ = l_Lean_Syntax_getArg(v___x_2773_, v___x_2759_);
v_behaviorTk_x3f_2780_ = l_Lean_Syntax_getArg(v___x_2773_, v___x_2770_);
v_colonEqTk_x3f_2781_ = l_Lean_Syntax_getArg(v___x_2773_, v___x_2764_);
v_behavior_x3f_2782_ = l_Lean_Syntax_getArg(v___x_2773_, v___x_2772_);
v___x_2783_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_2784_ = l_Lean_Syntax_getArg(v___x_2773_, v___x_2783_);
lean_dec(v___x_2773_);
v___x_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2785_, 0, v_lbTk_x3f_2779_);
v___x_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2786_, 0, v_behaviorTk_x3f_2780_);
v___x_2787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2787_, 0, v_colonEqTk_x3f_2781_);
v___x_2788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2788_, 0, v_behavior_x3f_2782_);
v___x_2789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2789_, 0, v_rbTk_x3f_2784_);
v___y_2737_ = v___x_2765_;
v___y_2738_ = v_docComment_x3f_2761_;
v___y_2739_ = v_declareSyntaxCatTk_2771_;
v___y_2740_ = v___x_2764_;
v_lbTk_x3f_2741_ = v___x_2785_;
v_behaviorTk_x3f_2742_ = v___x_2786_;
v_colonEqTk_x3f_2743_ = v___x_2787_;
v_behavior_x3f_2744_ = v___x_2788_;
v_rbTk_x3f_2745_ = v___x_2789_;
v___y_2746_ = v___y_2762_;
v___y_2747_ = v___y_2763_;
goto v___jp_2736_;
}
}
else
{
lean_object* v___x_2790_; 
lean_dec(v___x_2773_);
v___x_2790_ = lean_box(0);
v___y_2737_ = v___x_2765_;
v___y_2738_ = v_docComment_x3f_2761_;
v___y_2739_ = v_declareSyntaxCatTk_2771_;
v___y_2740_ = v___x_2764_;
v_lbTk_x3f_2741_ = v___x_2790_;
v_behaviorTk_x3f_2742_ = v___x_2790_;
v_colonEqTk_x3f_2743_ = v___x_2790_;
v_behavior_x3f_2744_ = v___x_2790_;
v_rbTk_x3f_2745_ = v___x_2790_;
v___y_2746_ = v___y_2762_;
v___y_2747_ = v___y_2763_;
goto v___jp_2736_;
}
}
}
}
v___jp_2670_:
{
lean_object* v___x_2682_; 
v___x_2682_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2671_, v___y_2675_, v___y_2680_, v___y_2681_, v___y_2672_, v___y_2674_, v___y_2673_);
if (lean_ptr_tag(v___x_2682_) == 0)
{
lean_object* v_a_2683_; lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2703_; 
v_a_2683_ = lean_ctor_get(v___x_2682_, 0);
v_a_2684_ = lean_ctor_get(v___x_2682_, 1);
v_isSharedCheck_2703_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2686_ = v___x_2682_;
v_isShared_2687_ = v_isSharedCheck_2703_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_inc(v_a_2683_);
lean_dec(v___x_2682_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2703_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; uint8_t v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2701_; 
v___x_2688_ = lean_unsigned_to_nat(3u);
v___x_2689_ = lean_mk_empty_array_with_capacity(v___x_2688_);
v___x_2690_ = lean_array_push(v___x_2689_, v___y_2677_);
v___x_2691_ = lean_array_push(v___x_2690_, v___y_2676_);
v___x_2692_ = lean_array_push(v___x_2691_, v_a_2683_);
v___x_2693_ = 0;
v___x_2694_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2694_, 0, v___x_2669_);
lean_ctor_set_uint8(v___x_2694_, 1, v___x_2693_);
lean_ctor_set_uint8(v___x_2694_, 2, v___x_2693_);
lean_ctor_set_uint8(v___x_2694_, 3, v___x_2693_);
v___x_2695_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2692_, v___x_2694_);
v___x_2696_ = lean_mk_empty_array_with_capacity(v___y_2679_);
v___x_2697_ = lean_array_push(v___x_2696_, v___y_2678_);
v___x_2698_ = lean_array_push(v___x_2697_, v___x_2695_);
v___x_2699_ = l_Lean_Fmt_Layouts_lines(v___x_2698_);
lean_dec_ref(v___x_2698_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 0, v___x_2699_);
v___x_2701_ = v___x_2686_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2699_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v_a_2684_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
}
}
}
else
{
lean_dec_ref(v___y_2678_);
lean_dec_ref(v___y_2677_);
lean_dec_ref(v___y_2676_);
return v___x_2682_;
}
}
v___jp_2704_:
{
lean_object* v___x_2716_; 
v___x_2716_ = l_Lean_Fmt_fmt_x3f(v___y_2715_, v___y_2709_, v___y_2708_);
if (lean_ptr_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; lean_object* v_a_2718_; lean_object* v___x_2719_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2717_);
v_a_2718_ = lean_ctor_get(v___x_2716_, 1);
lean_inc(v_a_2718_);
lean_dec_ref_known(v___x_2716_, 2);
v___x_2719_ = l_Lean_Fmt_fmt(v___y_2711_, v___y_2709_, v_a_2718_);
if (lean_ptr_tag(v___x_2719_) == 0)
{
lean_object* v_a_2720_; lean_object* v_a_2721_; lean_object* v___x_2722_; 
v_a_2720_ = lean_ctor_get(v___x_2719_, 0);
lean_inc(v_a_2720_);
v_a_2721_ = lean_ctor_get(v___x_2719_, 1);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2719_, 2);
v___x_2722_ = l_Lean_Fmt_fmt(v___y_2707_, v___y_2709_, v_a_2721_);
if (lean_ptr_tag(v___x_2722_) == 0)
{
if (!lean_is_scalar(v___y_2712_))
{
lean_object* v_a_2726_; lean_object* v_a_2727_; lean_object* v_val_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
v_a_2726_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2726_);
v_a_2727_ = lean_ctor_get(v___x_2722_, 1);
lean_inc(v_a_2727_);
lean_dec_ref_known(v___x_2722_, 2);
v_val_2728_ = lean_ctor_get(v___y_2712_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___y_2712_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v___y_2712_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_val_2728_);
lean_dec(v___y_2712_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
v___x_2733_ = v___x_2730_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_val_2728_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v_a_2727_;
v___y_2674_ = v___y_2709_;
v___y_2675_ = v___y_2710_;
v___y_2676_ = v_a_2726_;
v___y_2677_ = v_a_2720_;
v___y_2678_ = v_a_2717_;
v___y_2679_ = v___y_2714_;
v___y_2680_ = v___y_2713_;
v___y_2681_ = v___x_2733_;
goto v___jp_2670_;
}
}
}
else
{
lean_object* v_a_2723_; lean_object* v_a_2724_; lean_object* v___x_2725_; 
v_a_2723_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2723_);
v_a_2724_ = lean_ctor_get(v___x_2722_, 1);
lean_inc(v_a_2724_);
lean_dec_ref_known(v___x_2722_, 2);
v___x_2725_ = lean_box(0);
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v_a_2724_;
v___y_2674_ = v___y_2709_;
v___y_2675_ = v___y_2710_;
v___y_2676_ = v_a_2723_;
v___y_2677_ = v_a_2720_;
v___y_2678_ = v_a_2717_;
v___y_2679_ = v___y_2714_;
v___y_2680_ = v___y_2713_;
v___y_2681_ = v___x_2725_;
goto v___jp_2670_;
}
}
else
{
lean_dec(v_a_2720_);
lean_dec(v_a_2717_);
lean_dec(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec(v___y_2710_);
lean_dec(v___y_2706_);
lean_dec(v___y_2705_);
return v___x_2722_;
}
}
else
{
lean_dec(v_a_2717_);
lean_dec(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec(v___y_2710_);
lean_dec(v___y_2707_);
lean_dec(v___y_2706_);
lean_dec(v___y_2705_);
return v___x_2719_;
}
}
else
{
lean_dec(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec(v___y_2707_);
lean_dec(v___y_2706_);
lean_dec(v___y_2705_);
return v___x_2716_;
}
}
v___jp_2736_:
{
if (!lean_is_scalar(v___y_2738_))
{
lean_object* v_val_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2756_; 
v_val_2749_ = lean_ctor_get(v___y_2738_, 0);
v_isSharedCheck_2756_ = !lean_is_exclusive(v___y_2738_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2751_ = v___y_2738_;
v_isShared_2752_ = v_isSharedCheck_2756_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_val_2749_);
lean_dec(v___y_2738_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2756_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2754_; 
if (v_isShared_2752_ == 0)
{
v___x_2754_ = v___x_2751_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v_val_2749_);
v___x_2754_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
v___y_2705_ = v_lbTk_x3f_2741_;
v___y_2706_ = v_rbTk_x3f_2745_;
v___y_2707_ = v___y_2737_;
v___y_2708_ = v___y_2747_;
v___y_2709_ = v___y_2746_;
v___y_2710_ = v_behaviorTk_x3f_2742_;
v___y_2711_ = v___y_2739_;
v___y_2712_ = v_behavior_x3f_2744_;
v___y_2713_ = v_colonEqTk_x3f_2743_;
v___y_2714_ = v___y_2740_;
v___y_2715_ = v___x_2754_;
goto v___jp_2704_;
}
}
}
else
{
lean_object* v___x_2748_; 
v___x_2748_ = lean_box(0);
v___y_2705_ = v_lbTk_x3f_2741_;
v___y_2706_ = v_rbTk_x3f_2745_;
v___y_2707_ = v___y_2737_;
v___y_2708_ = v___y_2747_;
v___y_2709_ = v___y_2746_;
v___y_2710_ = v_behaviorTk_x3f_2742_;
v___y_2711_ = v___y_2739_;
v___y_2712_ = v_behavior_x3f_2744_;
v___y_2713_ = v_colonEqTk_x3f_2743_;
v___y_2714_ = v___y_2740_;
v___y_2715_ = v___x_2748_;
goto v___jp_2704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat___boxed(lean_object* v_x_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v_res_2807_; 
v_res_2807_ = l_Lean_Fmt_fmtDeclareSyntaxCat(v_x_2804_, v_a_2805_, v_a_2806_);
lean_dec_ref(v_a_2805_);
return v_res_2807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1(){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2814_ = l_Lean_Fmt_fmtAttribute;
v___x_2815_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1));
v___x_2816_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1));
v___x_2817_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareSyntaxCat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2814_, v___x_2815_, v___x_2816_, v___x_2817_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___boxed(lean_object* v_a_2820_){
_start:
{
lean_object* v_res_2821_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1();
v_res_2821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2821_, 0, _res.v0);
}
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg(lean_object* v_x_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_){
_start:
{
lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v_id_x3f_2860_; lean_object* v_colonTk_x3f_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___x_2875_; uint8_t v___x_2876_; 
v___x_2875_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
lean_inc(v_x_2828_);
v___x_2876_ = l_Lean_Syntax_isOfKind(v_x_2828_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; lean_object* v___x_2878_; 
lean_dec(v_x_2828_);
v___x_2877_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
lean_ctor_set(v___x_2878_, 1, v_a_2830_);
return v___x_2878_;
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2880_; uint8_t v___x_2881_; 
v___x_2879_ = lean_unsigned_to_nat(0u);
v___x_2880_ = l_Lean_Syntax_getArg(v_x_2828_, v___x_2879_);
v___x_2881_ = l_Lean_Syntax_isNone(v___x_2880_);
if (v___x_2881_ == 0)
{
lean_object* v___x_2882_; uint8_t v___x_2883_; 
v___x_2882_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_2880_);
v___x_2883_ = l_Lean_Syntax_matchesNull(v___x_2880_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_object* v___x_2884_; lean_object* v___x_2885_; 
lean_dec(v___x_2880_);
lean_dec(v_x_2828_);
v___x_2884_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2884_);
lean_ctor_set(v___x_2885_, 1, v_a_2830_);
return v___x_2885_;
}
else
{
lean_object* v_id_x3f_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v_id_x3f_2886_ = l_Lean_Syntax_getArg(v___x_2880_, v___x_2879_);
v___x_2887_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_id_x3f_2886_);
v___x_2888_ = l_Lean_Syntax_isOfKind(v_id_x3f_2886_, v___x_2887_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; 
lean_dec(v_id_x3f_2886_);
lean_dec(v___x_2880_);
lean_dec(v_x_2828_);
v___x_2889_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2889_);
lean_ctor_set(v___x_2890_, 1, v_a_2830_);
return v___x_2890_;
}
else
{
lean_object* v___x_2891_; lean_object* v_colonTk_x3f_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2891_ = lean_unsigned_to_nat(1u);
v_colonTk_x3f_2892_ = l_Lean_Syntax_getArg(v___x_2880_, v___x_2891_);
lean_dec(v___x_2880_);
v___x_2893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2893_, 0, v_id_x3f_2886_);
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_colonTk_x3f_2892_);
v_id_x3f_2860_ = v___x_2893_;
v_colonTk_x3f_2861_ = v___x_2894_;
v___y_2862_ = v_a_2829_;
v___y_2863_ = v_a_2830_;
goto v___jp_2859_;
}
}
}
else
{
lean_object* v___x_2895_; 
lean_dec(v___x_2880_);
v___x_2895_ = lean_box(0);
v_id_x3f_2860_ = v___x_2895_;
v_colonTk_x3f_2861_ = v___x_2895_;
v___y_2862_ = v_a_2829_;
v___y_2863_ = v_a_2830_;
goto v___jp_2859_;
}
}
v___jp_2831_:
{
lean_object* v___x_2837_; 
v___x_2837_ = l_Lean_Fmt_fmt_x3f(v___y_2836_, v___y_2834_, v___y_2833_);
if (lean_ptr_tag(v___x_2837_) == 0)
{
lean_object* v_a_2838_; lean_object* v_a_2839_; lean_object* v___x_2840_; 
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_a_2838_);
v_a_2839_ = lean_ctor_get(v___x_2837_, 1);
lean_inc(v_a_2839_);
lean_dec_ref_known(v___x_2837_, 2);
v___x_2840_ = l_Lean_Fmt_fmt_x3f(v___y_2835_, v___y_2834_, v_a_2839_);
if (lean_ptr_tag(v___x_2840_) == 0)
{
lean_object* v_a_2841_; lean_object* v_a_2842_; lean_object* v___x_2843_; 
v_a_2841_ = lean_ctor_get(v___x_2840_, 0);
lean_inc(v_a_2841_);
v_a_2842_ = lean_ctor_get(v___x_2840_, 1);
lean_inc(v_a_2842_);
lean_dec_ref_known(v___x_2840_, 2);
v___x_2843_ = l_Lean_Fmt_fmt(v___y_2832_, v___y_2834_, v_a_2842_);
if (lean_ptr_tag(v___x_2843_) == 0)
{
lean_object* v_a_2844_; lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2858_; 
v_a_2844_ = lean_ctor_get(v___x_2843_, 0);
v_a_2845_ = lean_ctor_get(v___x_2843_, 1);
v_isSharedCheck_2858_ = !lean_is_exclusive(v___x_2843_);
if (v_isSharedCheck_2858_ == 0)
{
v___x_2847_ = v___x_2843_;
v_isShared_2848_ = v_isSharedCheck_2858_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_inc(v_a_2844_);
lean_dec(v___x_2843_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2858_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
v___x_2849_ = lean_unsigned_to_nat(3u);
v___x_2850_ = lean_mk_empty_array_with_capacity(v___x_2849_);
v___x_2851_ = lean_array_push(v___x_2850_, v_a_2838_);
v___x_2852_ = lean_array_push(v___x_2851_, v_a_2841_);
v___x_2853_ = lean_array_push(v___x_2852_, v_a_2844_);
v___x_2854_ = l_Lean_Fmt_Layouts_atomicInfixOperator(v___x_2853_);
lean_dec_ref(v___x_2853_);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v___x_2854_);
v___x_2856_ = v___x_2847_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v___x_2854_);
lean_ctor_set(v_reuseFailAlloc_2857_, 1, v_a_2845_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
return v___x_2856_;
}
}
}
else
{
lean_dec(v_a_2841_);
lean_dec(v_a_2838_);
return v___x_2843_;
}
}
else
{
lean_dec(v_a_2838_);
lean_dec(v___y_2832_);
return v___x_2840_;
}
}
else
{
lean_dec(v___y_2835_);
lean_dec(v___y_2832_);
return v___x_2837_;
}
}
v___jp_2859_:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; 
v___x_2864_ = lean_unsigned_to_nat(1u);
v___x_2865_ = l_Lean_Syntax_getArg(v_x_2828_, v___x_2864_);
lean_dec(v_x_2828_);
if (!lean_is_scalar(v_id_x3f_2860_))
{
lean_object* v_val_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2874_; 
v_val_2867_ = lean_ctor_get(v_id_x3f_2860_, 0);
v_isSharedCheck_2874_ = !lean_is_exclusive(v_id_x3f_2860_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2869_ = v_id_x3f_2860_;
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_val_2867_);
lean_dec(v_id_x3f_2860_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___x_2872_; 
if (v_isShared_2870_ == 0)
{
v___x_2872_ = v___x_2869_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_val_2867_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
v___y_2832_ = v___x_2865_;
v___y_2833_ = v___y_2863_;
v___y_2834_ = v___y_2862_;
v___y_2835_ = v_colonTk_x3f_2861_;
v___y_2836_ = v___x_2872_;
goto v___jp_2831_;
}
}
}
else
{
lean_object* v___x_2866_; 
v___x_2866_ = lean_box(0);
v___y_2832_ = v___x_2865_;
v___y_2833_ = v___y_2863_;
v___y_2834_ = v___y_2862_;
v___y_2835_ = v_colonTk_x3f_2861_;
v___y_2836_ = v___x_2866_;
goto v___jp_2831_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg___boxed(lean_object* v_x_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l_Lean_Fmt_fmtMacroArg(v_x_2896_, v_a_2897_, v_a_2898_);
lean_dec_ref(v_a_2897_);
return v_res_2899_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1(){
_start:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2906_ = l_Lean_Fmt_fmtAttribute;
v___x_2907_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
v___x_2908_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1));
v___x_2909_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroArg___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2906_, v___x_2907_, v___x_2908_, v___x_2909_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___boxed(lean_object* v_a_2912_){
_start:
{
lean_object* v_res_2913_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1();
v_res_2913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2913_, 0, _res.v0);
}
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs(lean_object* v_x_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_){
_start:
{
lean_object* v___x_2923_; uint8_t v___x_2924_; 
v___x_2923_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
lean_inc(v_x_2920_);
v___x_2924_ = l_Lean_Syntax_isOfKind(v_x_2920_, v___x_2923_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; lean_object* v___x_2926_; 
lean_dec(v_x_2920_);
v___x_2925_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2925_);
lean_ctor_set(v___x_2926_, 1, v_a_2922_);
return v___x_2926_;
}
else
{
lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; 
v___x_2927_ = lean_unsigned_to_nat(0u);
v___x_2928_ = l_Lean_Syntax_getArg(v_x_2920_, v___x_2927_);
lean_dec(v_x_2920_);
v___x_2929_ = l_Lean_Fmt_fmt(v___x_2928_, v_a_2921_, v_a_2922_);
if (lean_ptr_tag(v___x_2929_) == 0)
{
lean_object* v_a_2930_; lean_object* v_a_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2939_; 
v_a_2930_ = lean_ctor_get(v___x_2929_, 0);
v_a_2931_ = lean_ctor_get(v___x_2929_, 1);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2929_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2933_ = v___x_2929_;
v_isShared_2934_ = v_isSharedCheck_2939_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_a_2931_);
lean_inc(v_a_2930_);
lean_dec(v___x_2929_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2939_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v___x_2935_; lean_object* v___x_2937_; 
v___x_2935_ = l_Lean_Fmt_TaggedDoc_withPosition(v_a_2930_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 0, v___x_2935_);
v___x_2937_ = v___x_2933_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v___x_2935_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_a_2931_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
else
{
return v___x_2929_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs___boxed(lean_object* v_x_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_){
_start:
{
lean_object* v_res_2943_; 
v_res_2943_ = l_Lean_Fmt_fmtMacroRhs(v_x_2940_, v_a_2941_, v_a_2942_);
lean_dec_ref(v_a_2941_);
return v_res_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1(){
_start:
{
lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2950_ = l_Lean_Fmt_fmtAttribute;
v___x_2951_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
v___x_2952_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1));
v___x_2953_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroRhs___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2950_, v___x_2951_, v___x_2952_, v___x_2953_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___boxed(lean_object* v_a_2956_){
_start:
{
lean_object* v_res_2957_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1();
v_res_2957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2957_, 0, _res.v0);
}
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(size_t v_sz_2958_, size_t v_i_2959_, lean_object* v_bs_2960_){
_start:
{
uint8_t v___x_2961_; 
v___x_2961_ = lean_usize_dec_lt(v_i_2959_, v_sz_2958_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; 
v___x_2962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2962_, 0, v_bs_2960_);
return v___x_2962_;
}
else
{
lean_object* v_v_2963_; lean_object* v___x_2964_; uint8_t v___x_2965_; 
v_v_2963_ = lean_array_uget(v_bs_2960_, v_i_2959_);
v___x_2964_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
lean_inc(v_v_2963_);
v___x_2965_ = l_Lean_Syntax_isOfKind(v_v_2963_, v___x_2964_);
if (v___x_2965_ == 0)
{
lean_object* v___x_2966_; 
lean_dec(v_v_2963_);
lean_dec_ref(v_bs_2960_);
v___x_2966_ = lean_box(0);
return v___x_2966_;
}
else
{
lean_object* v___x_2967_; lean_object* v_bs_x27_2968_; size_t v___x_2969_; size_t v___x_2970_; lean_object* v___x_2971_; 
v___x_2967_ = lean_unsigned_to_nat(0u);
v_bs_x27_2968_ = lean_array_uset(v_bs_2960_, v_i_2959_, v___x_2967_);
v___x_2969_ = ((size_t)1ULL);
v___x_2970_ = lean_usize_add(v_i_2959_, v___x_2969_);
v___x_2971_ = lean_array_uset(v_bs_x27_2968_, v_i_2959_, v_v_2963_);
v_i_2959_ = v___x_2970_;
v_bs_2960_ = v___x_2971_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0___boxed(lean_object* v_sz_2973_, lean_object* v_i_2974_, lean_object* v_bs_2975_){
_start:
{
size_t v_sz_boxed_2976_; size_t v_i_boxed_2977_; lean_object* v_res_2978_; 
v_sz_boxed_2976_ = lean_unbox_usize(v_sz_2973_);
lean_dec(v_sz_2973_);
v_i_boxed_2977_ = lean_unbox_usize(v_i_2974_);
lean_dec(v_i_2974_);
v_res_2978_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_boxed_2976_, v_i_boxed_2977_, v_bs_2975_);
return v_res_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro(lean_object* v_x_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_){
_start:
{
lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___x_3093_; uint8_t v___x_3094_; 
v___x_3093_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__1));
lean_inc(v_x_2991_);
v___x_3094_ = l_Lean_Syntax_isOfKind(v_x_2991_, v___x_3093_);
if (v___x_3094_ == 0)
{
lean_object* v___x_3095_; lean_object* v___x_3096_; 
lean_dec(v_x_2991_);
v___x_3095_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3096_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3095_);
lean_ctor_set(v___x_3096_, 1, v_a_2993_);
return v___x_3096_;
}
else
{
lean_object* v___x_3097_; lean_object* v___y_3099_; lean_object* v___y_3100_; lean_object* v___y_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v___y_3106_; lean_object* v___y_3107_; lean_object* v_namedPrio_x3f_3108_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v_namedName_x3f_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v_prec_x3f_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v_attributes_x3f_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v_docComment_x3f_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___x_3240_; uint8_t v___x_3241_; 
v___x_3097_ = lean_unsigned_to_nat(0u);
v___x_3240_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3097_);
v___x_3241_ = l_Lean_Syntax_isNone(v___x_3240_);
if (v___x_3241_ == 0)
{
lean_object* v___x_3242_; uint8_t v___x_3243_; 
v___x_3242_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3240_);
v___x_3243_ = l_Lean_Syntax_matchesNull(v___x_3240_, v___x_3242_);
if (v___x_3243_ == 0)
{
lean_object* v___x_3244_; lean_object* v___x_3245_; 
lean_dec(v___x_3240_);
lean_dec(v_x_2991_);
v___x_3244_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3245_, 0, v___x_3244_);
lean_ctor_set(v___x_3245_, 1, v_a_2993_);
return v___x_3245_;
}
else
{
lean_object* v_docComment_x3f_3246_; lean_object* v___x_3247_; uint8_t v___x_3248_; 
v_docComment_x3f_3246_ = l_Lean_Syntax_getArg(v___x_3240_, v___x_3097_);
lean_dec(v___x_3240_);
v___x_3247_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3246_);
v___x_3248_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3246_, v___x_3247_);
if (v___x_3248_ == 0)
{
lean_object* v___x_3249_; lean_object* v___x_3250_; 
lean_dec(v_docComment_x3f_3246_);
lean_dec(v_x_2991_);
v___x_3249_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3250_, 0, v___x_3249_);
lean_ctor_set(v___x_3250_, 1, v_a_2993_);
return v___x_3250_;
}
else
{
lean_object* v___x_3251_; 
v___x_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3251_, 0, v_docComment_x3f_3246_);
v_docComment_x3f_3224_ = v___x_3251_;
v___y_3225_ = v_a_2992_;
v___y_3226_ = v_a_2993_;
goto v___jp_3223_;
}
}
}
else
{
lean_object* v___x_3252_; 
lean_dec(v___x_3240_);
v___x_3252_ = lean_box(0);
v_docComment_x3f_3224_ = v___x_3252_;
v___y_3225_ = v_a_2992_;
v___y_3226_ = v_a_2993_;
goto v___jp_3223_;
}
v___jp_3098_:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; size_t v_sz_3114_; size_t v___x_3115_; lean_object* v___x_3116_; 
v___x_3111_ = lean_unsigned_to_nat(7u);
v___x_3112_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3111_);
v___x_3113_ = l_Lean_Syntax_getArgs(v___x_3112_);
lean_dec(v___x_3112_);
v_sz_3114_ = lean_array_size(v___x_3113_);
v___x_3115_ = ((size_t)0ULL);
v___x_3116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_3114_, v___x_3115_, v___x_3113_);
if (!lean_is_scalar(v___x_3116_))
{
lean_object* v_val_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; uint8_t v___x_3123_; 
v_val_3119_ = lean_ctor_get(v___x_3116_, 0);
lean_inc(v_val_3119_);
lean_dec_ref_known(v___x_3116_, 1);
v___x_3120_ = lean_unsigned_to_nat(8u);
v___x_3121_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3120_);
lean_dec(v_x_2991_);
v___x_3122_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__3));
lean_inc(v___x_3121_);
v___x_3123_ = l_Lean_Syntax_isOfKind(v___x_3121_, v___x_3122_);
if (v___x_3123_ == 0)
{
lean_object* v___x_3124_; lean_object* v___x_3125_; 
lean_dec(v___x_3121_);
lean_dec(v_val_3119_);
lean_dec(v_namedPrio_x3f_3108_);
lean_dec(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec(v___y_3102_);
lean_dec(v___y_3100_);
lean_dec(v___y_3099_);
v___x_3124_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3124_);
lean_ctor_set(v___x_3125_, 1, v___y_3110_);
return v___x_3125_;
}
else
{
lean_object* v___x_3126_; lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3126_ = l_Lean_Syntax_getArg(v___x_3121_, v___y_3104_);
v___x_3127_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_3126_);
v___x_3128_ = l_Lean_Syntax_isOfKind(v___x_3126_, v___x_3127_);
if (v___x_3128_ == 0)
{
lean_object* v___x_3129_; lean_object* v___x_3130_; 
lean_dec(v___x_3126_);
lean_dec(v___x_3121_);
lean_dec(v_val_3119_);
lean_dec(v_namedPrio_x3f_3108_);
lean_dec(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec(v___y_3102_);
lean_dec(v___y_3100_);
lean_dec(v___y_3099_);
v___x_3129_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3129_);
lean_ctor_set(v___x_3130_, 1, v___y_3110_);
return v___x_3130_;
}
else
{
lean_object* v___x_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; 
v___x_3131_ = l_Lean_Syntax_getArg(v___x_3121_, v___y_3103_);
v___x_3132_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
lean_inc(v___x_3131_);
v___x_3133_ = l_Lean_Syntax_isOfKind(v___x_3131_, v___x_3132_);
if (v___x_3133_ == 0)
{
lean_object* v___x_3134_; lean_object* v___x_3135_; 
lean_dec(v___x_3131_);
lean_dec(v___x_3126_);
lean_dec(v___x_3121_);
lean_dec(v_val_3119_);
lean_dec(v_namedPrio_x3f_3108_);
lean_dec(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec(v___y_3102_);
lean_dec(v___y_3100_);
lean_dec(v___y_3099_);
v___x_3134_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___x_3134_);
lean_ctor_set(v___x_3135_, 1, v___y_3110_);
return v___x_3135_;
}
else
{
lean_object* v_colonTk_3136_; lean_object* v_darrowTk_3137_; 
v_colonTk_3136_ = l_Lean_Syntax_getArg(v___x_3121_, v___x_3097_);
v_darrowTk_3137_ = l_Lean_Syntax_getArg(v___x_3121_, v___y_3101_);
lean_dec(v___x_3121_);
if (!lean_is_scalar(v___y_3106_))
{
lean_object* v_val_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3146_; 
v_val_3139_ = lean_ctor_get(v___y_3106_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___y_3106_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_3141_ = v___y_3106_;
v_isShared_3142_ = v_isSharedCheck_3146_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_val_3139_);
lean_dec(v___y_3106_);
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
v___y_3063_ = v___y_3100_;
v___y_3064_ = v___y_3101_;
v___y_3065_ = v___x_3131_;
v___y_3066_ = v___y_3102_;
v___y_3067_ = v___y_3104_;
v___y_3068_ = v_val_3119_;
v___y_3069_ = v___y_3109_;
v___y_3070_ = v_namedPrio_x3f_3108_;
v___y_3071_ = v___y_3099_;
v___y_3072_ = v___y_3110_;
v___y_3073_ = v___x_3126_;
v___y_3074_ = v___y_3105_;
v___y_3075_ = v_colonTk_3136_;
v___y_3076_ = v_darrowTk_3137_;
v___y_3077_ = v___y_3107_;
v___y_3078_ = v___x_3144_;
goto v___jp_3062_;
}
}
}
else
{
lean_object* v___x_3138_; 
v___x_3138_ = lean_box(0);
v___y_3063_ = v___y_3100_;
v___y_3064_ = v___y_3101_;
v___y_3065_ = v___x_3131_;
v___y_3066_ = v___y_3102_;
v___y_3067_ = v___y_3104_;
v___y_3068_ = v_val_3119_;
v___y_3069_ = v___y_3109_;
v___y_3070_ = v_namedPrio_x3f_3108_;
v___y_3071_ = v___y_3099_;
v___y_3072_ = v___y_3110_;
v___y_3073_ = v___x_3126_;
v___y_3074_ = v___y_3105_;
v___y_3075_ = v_colonTk_3136_;
v___y_3076_ = v_darrowTk_3137_;
v___y_3077_ = v___y_3107_;
v___y_3078_ = v___x_3138_;
goto v___jp_3062_;
}
}
}
}
}
else
{
lean_object* v___x_3117_; lean_object* v___x_3118_; 
lean_dec(v_namedPrio_x3f_3108_);
lean_dec(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec(v___y_3102_);
lean_dec(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec(v_x_2991_);
v___x_3117_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3118_, 0, v___x_3117_);
lean_ctor_set(v___x_3118_, 1, v___y_3110_);
return v___x_3118_;
}
}
v___jp_3147_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; uint8_t v___x_3161_; 
v___x_3159_ = lean_unsigned_to_nat(6u);
v___x_3160_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3159_);
v___x_3161_ = l_Lean_Syntax_isNone(v___x_3160_);
if (v___x_3161_ == 0)
{
uint8_t v___x_3162_; 
lean_inc(v___x_3160_);
v___x_3162_ = l_Lean_Syntax_matchesNull(v___x_3160_, v___y_3153_);
if (v___x_3162_ == 0)
{
lean_object* v___x_3163_; lean_object* v___x_3164_; 
lean_dec(v___x_3160_);
lean_dec(v_namedName_x3f_3156_);
lean_dec(v___y_3155_);
lean_dec(v___y_3154_);
lean_dec(v___y_3152_);
lean_dec(v___y_3150_);
lean_dec(v___y_3148_);
lean_dec(v_x_2991_);
v___x_3163_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3164_, 0, v___x_3163_);
lean_ctor_set(v___x_3164_, 1, v___y_3158_);
return v___x_3164_;
}
else
{
lean_object* v_namedPrio_x3f_3165_; lean_object* v___x_3166_; uint8_t v___x_3167_; 
v_namedPrio_x3f_3165_ = l_Lean_Syntax_getArg(v___x_3160_, v___x_3097_);
lean_dec(v___x_3160_);
v___x_3166_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_3165_);
v___x_3167_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_3165_, v___x_3166_);
if (v___x_3167_ == 0)
{
lean_object* v___x_3168_; lean_object* v___x_3169_; 
lean_dec(v_namedPrio_x3f_3165_);
lean_dec(v_namedName_x3f_3156_);
lean_dec(v___y_3155_);
lean_dec(v___y_3154_);
lean_dec(v___y_3152_);
lean_dec(v___y_3150_);
lean_dec(v___y_3148_);
lean_dec(v_x_2991_);
v___x_3168_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3168_);
lean_ctor_set(v___x_3169_, 1, v___y_3158_);
return v___x_3169_;
}
else
{
lean_object* v___x_3170_; 
v___x_3170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3170_, 0, v_namedPrio_x3f_3165_);
v___y_3099_ = v___y_3148_;
v___y_3100_ = v___y_3150_;
v___y_3101_ = v___y_3149_;
v___y_3102_ = v___y_3152_;
v___y_3103_ = v___y_3151_;
v___y_3104_ = v___y_3153_;
v___y_3105_ = v___y_3154_;
v___y_3106_ = v_namedName_x3f_3156_;
v___y_3107_ = v___y_3155_;
v_namedPrio_x3f_3108_ = v___x_3170_;
v___y_3109_ = v___y_3157_;
v___y_3110_ = v___y_3158_;
goto v___jp_3098_;
}
}
}
else
{
lean_object* v___x_3171_; 
lean_dec(v___x_3160_);
v___x_3171_ = lean_box(0);
v___y_3099_ = v___y_3148_;
v___y_3100_ = v___y_3150_;
v___y_3101_ = v___y_3149_;
v___y_3102_ = v___y_3152_;
v___y_3103_ = v___y_3151_;
v___y_3104_ = v___y_3153_;
v___y_3105_ = v___y_3154_;
v___y_3106_ = v_namedName_x3f_3156_;
v___y_3107_ = v___y_3155_;
v_namedPrio_x3f_3108_ = v___x_3171_;
v___y_3109_ = v___y_3157_;
v___y_3110_ = v___y_3158_;
goto v___jp_3098_;
}
}
v___jp_3172_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3183_ = lean_unsigned_to_nat(5u);
v___x_3184_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3183_);
v___x_3185_ = l_Lean_Syntax_isNone(v___x_3184_);
if (v___x_3185_ == 0)
{
uint8_t v___x_3186_; 
lean_inc(v___x_3184_);
v___x_3186_ = l_Lean_Syntax_matchesNull(v___x_3184_, v___y_3177_);
if (v___x_3186_ == 0)
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
lean_dec(v___x_3184_);
lean_dec(v_prec_x3f_3180_);
lean_dec(v___y_3179_);
lean_dec(v___y_3178_);
lean_dec(v___y_3175_);
lean_dec(v___y_3173_);
lean_dec(v_x_2991_);
v___x_3187_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v___y_3182_);
return v___x_3188_;
}
else
{
lean_object* v_namedName_x3f_3189_; lean_object* v___x_3190_; uint8_t v___x_3191_; 
v_namedName_x3f_3189_ = l_Lean_Syntax_getArg(v___x_3184_, v___x_3097_);
lean_dec(v___x_3184_);
v___x_3190_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_3189_);
v___x_3191_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_3189_, v___x_3190_);
if (v___x_3191_ == 0)
{
lean_object* v___x_3192_; lean_object* v___x_3193_; 
lean_dec(v_namedName_x3f_3189_);
lean_dec(v_prec_x3f_3180_);
lean_dec(v___y_3179_);
lean_dec(v___y_3178_);
lean_dec(v___y_3175_);
lean_dec(v___y_3173_);
lean_dec(v_x_2991_);
v___x_3192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
lean_ctor_set(v___x_3193_, 1, v___y_3182_);
return v___x_3193_;
}
else
{
lean_object* v___x_3194_; 
v___x_3194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3194_, 0, v_namedName_x3f_3189_);
v___y_3148_ = v___y_3173_;
v___y_3149_ = v___y_3174_;
v___y_3150_ = v_prec_x3f_3180_;
v___y_3151_ = v___y_3176_;
v___y_3152_ = v___y_3175_;
v___y_3153_ = v___y_3177_;
v___y_3154_ = v___y_3178_;
v___y_3155_ = v___y_3179_;
v_namedName_x3f_3156_ = v___x_3194_;
v___y_3157_ = v___y_3181_;
v___y_3158_ = v___y_3182_;
goto v___jp_3147_;
}
}
}
else
{
lean_object* v___x_3195_; 
lean_dec(v___x_3184_);
v___x_3195_ = lean_box(0);
v___y_3148_ = v___y_3173_;
v___y_3149_ = v___y_3174_;
v___y_3150_ = v_prec_x3f_3180_;
v___y_3151_ = v___y_3176_;
v___y_3152_ = v___y_3175_;
v___y_3153_ = v___y_3177_;
v___y_3154_ = v___y_3178_;
v___y_3155_ = v___y_3179_;
v_namedName_x3f_3156_ = v___x_3195_;
v___y_3157_ = v___y_3181_;
v___y_3158_ = v___y_3182_;
goto v___jp_3147_;
}
}
v___jp_3196_:
{
lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; uint8_t v___x_3205_; 
v___x_3202_ = lean_unsigned_to_nat(2u);
v___x_3203_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3202_);
v___x_3204_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3203_);
v___x_3205_ = l_Lean_Syntax_isOfKind(v___x_3203_, v___x_3204_);
if (v___x_3205_ == 0)
{
lean_object* v___x_3206_; lean_object* v___x_3207_; 
lean_dec(v___x_3203_);
lean_dec(v_attributes_x3f_3199_);
lean_dec(v___y_3198_);
lean_dec(v_x_2991_);
v___x_3206_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3207_, 0, v___x_3206_);
lean_ctor_set(v___x_3207_, 1, v___y_3201_);
return v___x_3207_;
}
else
{
lean_object* v___x_3208_; lean_object* v_macroTk_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; uint8_t v___x_3212_; 
v___x_3208_ = lean_unsigned_to_nat(3u);
v_macroTk_3209_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3208_);
v___x_3210_ = lean_unsigned_to_nat(4u);
v___x_3211_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3210_);
v___x_3212_ = l_Lean_Syntax_isNone(v___x_3211_);
if (v___x_3212_ == 0)
{
uint8_t v___x_3213_; 
lean_inc(v___x_3211_);
v___x_3213_ = l_Lean_Syntax_matchesNull(v___x_3211_, v___y_3197_);
if (v___x_3213_ == 0)
{
lean_object* v___x_3214_; lean_object* v___x_3215_; 
lean_dec(v___x_3211_);
lean_dec(v_macroTk_3209_);
lean_dec(v___x_3203_);
lean_dec(v_attributes_x3f_3199_);
lean_dec(v___y_3198_);
lean_dec(v_x_2991_);
v___x_3214_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3215_, 0, v___x_3214_);
lean_ctor_set(v___x_3215_, 1, v___y_3201_);
return v___x_3215_;
}
else
{
lean_object* v_prec_x3f_3216_; lean_object* v___x_3217_; uint8_t v___x_3218_; 
v_prec_x3f_3216_ = l_Lean_Syntax_getArg(v___x_3211_, v___x_3097_);
lean_dec(v___x_3211_);
v___x_3217_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_3216_);
v___x_3218_ = l_Lean_Syntax_isOfKind(v_prec_x3f_3216_, v___x_3217_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
lean_dec(v_prec_x3f_3216_);
lean_dec(v_macroTk_3209_);
lean_dec(v___x_3203_);
lean_dec(v_attributes_x3f_3199_);
lean_dec(v___y_3198_);
lean_dec(v_x_2991_);
v___x_3219_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
lean_ctor_set(v___x_3220_, 1, v___y_3201_);
return v___x_3220_;
}
else
{
lean_object* v___x_3221_; 
v___x_3221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3221_, 0, v_prec_x3f_3216_);
v___y_3173_ = v___x_3203_;
v___y_3174_ = v___x_3202_;
v___y_3175_ = v_attributes_x3f_3199_;
v___y_3176_ = v___x_3208_;
v___y_3177_ = v___y_3197_;
v___y_3178_ = v___y_3198_;
v___y_3179_ = v_macroTk_3209_;
v_prec_x3f_3180_ = v___x_3221_;
v___y_3181_ = v___y_3200_;
v___y_3182_ = v___y_3201_;
goto v___jp_3172_;
}
}
}
else
{
lean_object* v___x_3222_; 
lean_dec(v___x_3211_);
v___x_3222_ = lean_box(0);
v___y_3173_ = v___x_3203_;
v___y_3174_ = v___x_3202_;
v___y_3175_ = v_attributes_x3f_3199_;
v___y_3176_ = v___x_3208_;
v___y_3177_ = v___y_3197_;
v___y_3178_ = v___y_3198_;
v___y_3179_ = v_macroTk_3209_;
v_prec_x3f_3180_ = v___x_3222_;
v___y_3181_ = v___y_3200_;
v___y_3182_ = v___y_3201_;
goto v___jp_3172_;
}
}
}
v___jp_3223_:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; uint8_t v___x_3229_; 
v___x_3227_ = lean_unsigned_to_nat(1u);
v___x_3228_ = l_Lean_Syntax_getArg(v_x_2991_, v___x_3227_);
v___x_3229_ = l_Lean_Syntax_isNone(v___x_3228_);
if (v___x_3229_ == 0)
{
uint8_t v___x_3230_; 
lean_inc(v___x_3228_);
v___x_3230_ = l_Lean_Syntax_matchesNull(v___x_3228_, v___x_3227_);
if (v___x_3230_ == 0)
{
lean_object* v___x_3231_; lean_object* v___x_3232_; 
lean_dec(v___x_3228_);
lean_dec(v_docComment_x3f_3224_);
lean_dec(v_x_2991_);
v___x_3231_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3232_, 0, v___x_3231_);
lean_ctor_set(v___x_3232_, 1, v___y_3226_);
return v___x_3232_;
}
else
{
lean_object* v_attributes_x3f_3233_; lean_object* v___x_3234_; uint8_t v___x_3235_; 
v_attributes_x3f_3233_ = l_Lean_Syntax_getArg(v___x_3228_, v___x_3097_);
lean_dec(v___x_3228_);
v___x_3234_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3233_);
v___x_3235_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3233_, v___x_3234_);
if (v___x_3235_ == 0)
{
lean_object* v___x_3236_; lean_object* v___x_3237_; 
lean_dec(v_attributes_x3f_3233_);
lean_dec(v_docComment_x3f_3224_);
lean_dec(v_x_2991_);
v___x_3236_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
lean_ctor_set(v___x_3237_, 1, v___y_3226_);
return v___x_3237_;
}
else
{
lean_object* v___x_3238_; 
v___x_3238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3238_, 0, v_attributes_x3f_3233_);
v___y_3197_ = v___x_3227_;
v___y_3198_ = v_docComment_x3f_3224_;
v_attributes_x3f_3199_ = v___x_3238_;
v___y_3200_ = v___y_3225_;
v___y_3201_ = v___y_3226_;
goto v___jp_3196_;
}
}
}
else
{
lean_object* v___x_3239_; 
lean_dec(v___x_3228_);
v___x_3239_ = lean_box(0);
v___y_3197_ = v___x_3227_;
v___y_3198_ = v_docComment_x3f_3224_;
v_attributes_x3f_3199_ = v___x_3239_;
v___y_3200_ = v___y_3225_;
v___y_3201_ = v___y_3226_;
goto v___jp_3196_;
}
}
}
v___jp_2994_:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; uint8_t v___x_3015_; lean_object* v___x_3016_; 
v___x_3010_ = lean_mk_empty_array_with_capacity(v___y_2995_);
v___x_3011_ = lean_array_push(v___x_3010_, v___y_3002_);
v___x_3012_ = lean_array_push(v___x_3011_, v___y_2997_);
v___x_3013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3013_, 0, v___y_3006_);
v___x_3014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3014_, 0, v___y_3004_);
v___x_3015_ = 0;
v___x_3016_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_3005_, v___y_2998_, v___y_3000_, v___y_3008_, v___y_3009_, v___x_3012_, v___y_3003_, v___x_3013_, v___x_3014_, v___y_3007_, v___y_2996_, v___x_3015_, v___y_2999_, v___y_3001_);
lean_dec_ref(v___x_3012_);
lean_dec_ref(v___y_3000_);
return v___x_3016_;
}
v___jp_3017_:
{
lean_object* v___x_3034_; 
v___x_3034_ = l_Lean_Fmt_fmt_x3f(v___y_3033_, v___y_3024_, v___y_3025_);
if (lean_ptr_tag(v___x_3034_) == 0)
{
lean_object* v_a_3035_; lean_object* v_a_3036_; lean_object* v___x_3037_; 
v_a_3035_ = lean_ctor_get(v___x_3034_, 0);
lean_inc(v_a_3035_);
v_a_3036_ = lean_ctor_get(v___x_3034_, 1);
lean_inc(v_a_3036_);
lean_dec_ref_known(v___x_3034_, 2);
v___x_3037_ = l_Lean_Fmt_fmtArray___redArg(v___y_3023_, v___y_3024_, v_a_3036_);
if (lean_ptr_tag(v___x_3037_) == 0)
{
lean_object* v_a_3038_; lean_object* v_a_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v_a_3038_ = lean_ctor_get(v___x_3037_, 0);
lean_inc(v_a_3038_);
v_a_3039_ = lean_ctor_get(v___x_3037_, 1);
lean_inc(v_a_3039_);
lean_dec_ref_known(v___x_3037_, 2);
v___x_3040_ = l_Lean_Fmt_Layouts_fill(v_a_3038_);
lean_dec(v_a_3038_);
v___x_3041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3041_, 0, v___y_3026_);
v___x_3042_ = lean_mk_empty_array_with_capacity(v___y_3022_);
v___x_3043_ = lean_array_push(v___x_3042_, v___x_3041_);
if (!lean_is_scalar(v___y_3018_))
{
lean_object* v_val_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3052_; 
v_val_3045_ = lean_ctor_get(v___y_3018_, 0);
v_isSharedCheck_3052_ = !lean_is_exclusive(v___y_3018_);
if (v_isSharedCheck_3052_ == 0)
{
v___x_3047_ = v___y_3018_;
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_val_3045_);
lean_dec(v___y_3018_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v___x_3050_; 
if (v_isShared_3048_ == 0)
{
v___x_3050_ = v___x_3047_;
goto v_reusejp_3049_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v_val_3045_);
v___x_3050_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3049_;
}
v_reusejp_3049_:
{
v___y_2995_ = v___y_3019_;
v___y_2996_ = v___y_3020_;
v___y_2997_ = v_a_3035_;
v___y_2998_ = v___y_3021_;
v___y_2999_ = v___y_3024_;
v___y_3000_ = v___x_3043_;
v___y_3001_ = v_a_3039_;
v___y_3002_ = v___y_3027_;
v___y_3003_ = v___x_3040_;
v___y_3004_ = v___y_3028_;
v___y_3005_ = v___y_3029_;
v___y_3006_ = v___y_3030_;
v___y_3007_ = v___y_3031_;
v___y_3008_ = v___y_3032_;
v___y_3009_ = v___x_3050_;
goto v___jp_2994_;
}
}
}
else
{
lean_object* v___x_3044_; 
v___x_3044_ = lean_box(0);
v___y_2995_ = v___y_3019_;
v___y_2996_ = v___y_3020_;
v___y_2997_ = v_a_3035_;
v___y_2998_ = v___y_3021_;
v___y_2999_ = v___y_3024_;
v___y_3000_ = v___x_3043_;
v___y_3001_ = v_a_3039_;
v___y_3002_ = v___y_3027_;
v___y_3003_ = v___x_3040_;
v___y_3004_ = v___y_3028_;
v___y_3005_ = v___y_3029_;
v___y_3006_ = v___y_3030_;
v___y_3007_ = v___y_3031_;
v___y_3008_ = v___y_3032_;
v___y_3009_ = v___x_3044_;
goto v___jp_2994_;
}
}
else
{
lean_object* v_a_3053_; lean_object* v_a_3054_; lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3061_; 
lean_dec(v_a_3035_);
lean_dec(v___y_3032_);
lean_dec(v___y_3031_);
lean_dec(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec(v___y_3028_);
lean_dec_ref(v___y_3027_);
lean_dec(v___y_3026_);
lean_dec(v___y_3021_);
lean_dec(v___y_3020_);
lean_dec(v___y_3018_);
v_a_3053_ = lean_ctor_get(v___x_3037_, 0);
v_a_3054_ = lean_ctor_get(v___x_3037_, 1);
v_isSharedCheck_3061_ = !lean_is_exclusive(v___x_3037_);
if (v_isSharedCheck_3061_ == 0)
{
v___x_3056_ = v___x_3037_;
v_isShared_3057_ = v_isSharedCheck_3061_;
goto v_resetjp_3055_;
}
else
{
lean_inc(v_a_3054_);
lean_inc(v_a_3053_);
lean_dec(v___x_3037_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3061_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3059_; 
if (v_isShared_3057_ == 0)
{
v___x_3059_ = v___x_3056_;
goto v_reusejp_3058_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v_a_3053_);
lean_ctor_set(v_reuseFailAlloc_3060_, 1, v_a_3054_);
v___x_3059_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3058_;
}
v_reusejp_3058_:
{
return v___x_3059_;
}
}
}
}
else
{
lean_dec(v___y_3032_);
lean_dec(v___y_3031_);
lean_dec(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec(v___y_3028_);
lean_dec_ref(v___y_3027_);
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3023_);
lean_dec(v___y_3021_);
lean_dec(v___y_3020_);
lean_dec(v___y_3018_);
return v___x_3034_;
}
}
v___jp_3062_:
{
lean_object* v___x_3079_; 
v___x_3079_ = l_Lean_Fmt_fmt_x3f(v___y_3078_, v___y_3069_, v___y_3072_);
if (lean_ptr_tag(v___x_3079_) == 0)
{
if (!lean_is_scalar(v___y_3070_))
{
lean_object* v_a_3083_; lean_object* v_a_3084_; lean_object* v_val_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3092_; 
v_a_3083_ = lean_ctor_get(v___x_3079_, 0);
lean_inc(v_a_3083_);
v_a_3084_ = lean_ctor_get(v___x_3079_, 1);
lean_inc(v_a_3084_);
lean_dec_ref_known(v___x_3079_, 2);
v_val_3085_ = lean_ctor_get(v___y_3070_, 0);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___y_3070_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3087_ = v___y_3070_;
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_val_3085_);
lean_dec(v___y_3070_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v___x_3090_; 
if (v_isShared_3088_ == 0)
{
v___x_3090_ = v___x_3087_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_val_3085_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
v___y_3018_ = v___y_3063_;
v___y_3019_ = v___y_3064_;
v___y_3020_ = v___y_3065_;
v___y_3021_ = v___y_3066_;
v___y_3022_ = v___y_3067_;
v___y_3023_ = v___y_3068_;
v___y_3024_ = v___y_3069_;
v___y_3025_ = v_a_3084_;
v___y_3026_ = v___y_3071_;
v___y_3027_ = v_a_3083_;
v___y_3028_ = v___y_3073_;
v___y_3029_ = v___y_3074_;
v___y_3030_ = v___y_3075_;
v___y_3031_ = v___y_3076_;
v___y_3032_ = v___y_3077_;
v___y_3033_ = v___x_3090_;
goto v___jp_3017_;
}
}
}
else
{
lean_object* v_a_3080_; lean_object* v_a_3081_; lean_object* v___x_3082_; 
v_a_3080_ = lean_ctor_get(v___x_3079_, 0);
lean_inc(v_a_3080_);
v_a_3081_ = lean_ctor_get(v___x_3079_, 1);
lean_inc(v_a_3081_);
lean_dec_ref_known(v___x_3079_, 2);
v___x_3082_ = lean_box(0);
v___y_3018_ = v___y_3063_;
v___y_3019_ = v___y_3064_;
v___y_3020_ = v___y_3065_;
v___y_3021_ = v___y_3066_;
v___y_3022_ = v___y_3067_;
v___y_3023_ = v___y_3068_;
v___y_3024_ = v___y_3069_;
v___y_3025_ = v_a_3081_;
v___y_3026_ = v___y_3071_;
v___y_3027_ = v_a_3080_;
v___y_3028_ = v___y_3073_;
v___y_3029_ = v___y_3074_;
v___y_3030_ = v___y_3075_;
v___y_3031_ = v___y_3076_;
v___y_3032_ = v___y_3077_;
v___y_3033_ = v___x_3082_;
goto v___jp_3017_;
}
}
else
{
lean_dec(v___y_3077_);
lean_dec(v___y_3076_);
lean_dec(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec(v___y_3073_);
lean_dec(v___y_3071_);
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3068_);
lean_dec(v___y_3066_);
lean_dec(v___y_3065_);
lean_dec(v___y_3063_);
return v___x_3079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro___boxed(lean_object* v_x_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_){
_start:
{
lean_object* v_res_3256_; 
v_res_3256_ = l_Lean_Fmt_fmtMacro(v_x_3253_, v_a_3254_, v_a_3255_);
lean_dec_ref(v_a_3254_);
return v_res_3256_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1(){
_start:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v___x_3263_ = l_Lean_Fmt_fmtAttribute;
v___x_3264_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__1));
v___x_3265_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1));
v___x_3266_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacro___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3263_, v___x_3264_, v___x_3265_, v___x_3266_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___boxed(lean_object* v_a_3269_){
_start:
{
lean_object* v_res_3270_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1();
v_res_3270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3270_, 0, _res.v0);
}
return v_res_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules(lean_object* v_x_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_){
_start:
{
lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v___y_3348_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v___y_3370_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v_leTk_x3f_3380_; lean_object* v_expectedType_x3f_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v___x_3364_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__0));
v___x_3365_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__1));
v___x_3400_ = ((lean_object*)(l_Lean_Fmt_fmtElabRules___closed__1));
lean_inc(v_x_3277_);
v___x_3401_ = l_Lean_Syntax_isOfKind(v_x_3277_, v___x_3400_);
if (v___x_3401_ == 0)
{
lean_object* v___x_3402_; lean_object* v___x_3403_; 
lean_dec(v_x_3277_);
v___x_3402_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3403_, 0, v___x_3402_);
lean_ctor_set(v___x_3403_, 1, v_a_3279_);
return v___x_3403_;
}
else
{
lean_object* v___x_3404_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3408_; lean_object* v___y_3409_; lean_object* v___y_3410_; lean_object* v___y_3411_; lean_object* v___y_3412_; lean_object* v___y_3413_; lean_object* v___y_3414_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v___y_3417_; lean_object* v_catColonTk_x3f_3418_; lean_object* v_cat_x3f_3419_; lean_object* v___y_3420_; lean_object* v___y_3421_; lean_object* v___y_3438_; lean_object* v___y_3439_; lean_object* v___y_3440_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___y_3443_; lean_object* v___y_3444_; lean_object* v_lbTk_x3f_3445_; lean_object* v_kindTk_x3f_3446_; lean_object* v_colonEqTk_x3f_3447_; lean_object* v_kindId_x3f_3448_; lean_object* v_rbTk_x3f_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v_attributes_x3f_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v_docComment_x3f_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___x_3521_; uint8_t v___x_3522_; 
v___x_3404_ = lean_unsigned_to_nat(0u);
v___x_3521_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3404_);
v___x_3522_ = l_Lean_Syntax_isNone(v___x_3521_);
if (v___x_3522_ == 0)
{
lean_object* v___x_3523_; uint8_t v___x_3524_; 
v___x_3523_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3521_);
v___x_3524_ = l_Lean_Syntax_matchesNull(v___x_3521_, v___x_3523_);
if (v___x_3524_ == 0)
{
lean_object* v___x_3525_; lean_object* v___x_3526_; 
lean_dec(v___x_3521_);
lean_dec(v_x_3277_);
v___x_3525_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3526_, 0, v___x_3525_);
lean_ctor_set(v___x_3526_, 1, v_a_3279_);
return v___x_3526_;
}
else
{
lean_object* v_docComment_x3f_3527_; lean_object* v___x_3528_; uint8_t v___x_3529_; 
v_docComment_x3f_3527_ = l_Lean_Syntax_getArg(v___x_3521_, v___x_3404_);
lean_dec(v___x_3521_);
v___x_3528_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3527_);
v___x_3529_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3527_, v___x_3528_);
if (v___x_3529_ == 0)
{
lean_object* v___x_3530_; lean_object* v___x_3531_; 
lean_dec(v_docComment_x3f_3527_);
lean_dec(v_x_3277_);
v___x_3530_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3531_, 0, v___x_3530_);
lean_ctor_set(v___x_3531_, 1, v_a_3279_);
return v___x_3531_;
}
else
{
lean_object* v___x_3532_; 
v___x_3532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3532_, 0, v_docComment_x3f_3527_);
v_docComment_x3f_3505_ = v___x_3532_;
v___y_3506_ = v_a_3278_;
v___y_3507_ = v_a_3279_;
goto v___jp_3504_;
}
}
}
else
{
lean_object* v___x_3533_; 
lean_dec(v___x_3521_);
v___x_3533_ = lean_box(0);
v_docComment_x3f_3505_ = v___x_3533_;
v___y_3506_ = v_a_3278_;
v___y_3507_ = v_a_3279_;
goto v___jp_3504_;
}
v___jp_3405_:
{
lean_object* v___x_3422_; lean_object* v___x_3423_; uint8_t v___x_3424_; 
v___x_3422_ = lean_unsigned_to_nat(6u);
v___x_3423_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3422_);
v___x_3424_ = l_Lean_Syntax_isNone(v___x_3423_);
if (v___x_3424_ == 0)
{
uint8_t v___x_3425_; 
lean_inc(v___x_3423_);
v___x_3425_ = l_Lean_Syntax_matchesNull(v___x_3423_, v___y_3413_);
if (v___x_3425_ == 0)
{
lean_object* v___x_3426_; lean_object* v___x_3427_; 
lean_dec(v___x_3423_);
lean_dec(v_cat_x3f_3419_);
lean_dec(v_catColonTk_x3f_3418_);
lean_dec(v___y_3417_);
lean_dec(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec(v___y_3414_);
lean_dec(v___y_3411_);
lean_dec(v___y_3409_);
lean_dec(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec(v_x_3277_);
v___x_3426_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
lean_ctor_set(v___x_3427_, 1, v___y_3421_);
return v___x_3427_;
}
else
{
lean_object* v_expectedType_x3f_3428_; lean_object* v___x_3429_; uint8_t v___x_3430_; 
v_expectedType_x3f_3428_ = l_Lean_Syntax_getArg(v___x_3423_, v___y_3412_);
v___x_3429_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_expectedType_x3f_3428_);
v___x_3430_ = l_Lean_Syntax_isOfKind(v_expectedType_x3f_3428_, v___x_3429_);
if (v___x_3430_ == 0)
{
lean_object* v___x_3431_; lean_object* v___x_3432_; 
lean_dec(v_expectedType_x3f_3428_);
lean_dec(v___x_3423_);
lean_dec(v_cat_x3f_3419_);
lean_dec(v_catColonTk_x3f_3418_);
lean_dec(v___y_3417_);
lean_dec(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec(v___y_3414_);
lean_dec(v___y_3411_);
lean_dec(v___y_3409_);
lean_dec(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec(v_x_3277_);
v___x_3431_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3431_);
lean_ctor_set(v___x_3432_, 1, v___y_3421_);
return v___x_3432_;
}
else
{
lean_object* v_leTk_x3f_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; 
v_leTk_x3f_3433_ = l_Lean_Syntax_getArg(v___x_3423_, v___x_3404_);
lean_dec(v___x_3423_);
v___x_3434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3434_, 0, v_leTk_x3f_3433_);
v___x_3435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3435_, 0, v_expectedType_x3f_3428_);
v___y_3367_ = v___y_3407_;
v___y_3368_ = v___y_3410_;
v___y_3369_ = v_cat_x3f_3419_;
v___y_3370_ = v___y_3415_;
v___y_3371_ = v___y_3417_;
v___y_3372_ = v___y_3406_;
v___y_3373_ = v___y_3408_;
v___y_3374_ = v_catColonTk_x3f_3418_;
v___y_3375_ = v___y_3409_;
v___y_3376_ = v___y_3412_;
v___y_3377_ = v___y_3411_;
v___y_3378_ = v___y_3414_;
v___y_3379_ = v___y_3416_;
v_leTk_x3f_3380_ = v___x_3434_;
v_expectedType_x3f_3381_ = v___x_3435_;
v___y_3382_ = v___y_3420_;
v___y_3383_ = v___y_3421_;
goto v___jp_3366_;
}
}
}
else
{
lean_object* v___x_3436_; 
lean_dec(v___x_3423_);
v___x_3436_ = lean_box(0);
v___y_3367_ = v___y_3407_;
v___y_3368_ = v___y_3410_;
v___y_3369_ = v_cat_x3f_3419_;
v___y_3370_ = v___y_3415_;
v___y_3371_ = v___y_3417_;
v___y_3372_ = v___y_3406_;
v___y_3373_ = v___y_3408_;
v___y_3374_ = v_catColonTk_x3f_3418_;
v___y_3375_ = v___y_3409_;
v___y_3376_ = v___y_3412_;
v___y_3377_ = v___y_3411_;
v___y_3378_ = v___y_3414_;
v___y_3379_ = v___y_3416_;
v_leTk_x3f_3380_ = v___x_3436_;
v_expectedType_x3f_3381_ = v___x_3436_;
v___y_3382_ = v___y_3420_;
v___y_3383_ = v___y_3421_;
goto v___jp_3366_;
}
}
v___jp_3437_:
{
lean_object* v___x_3452_; lean_object* v___x_3453_; uint8_t v___x_3454_; 
v___x_3452_ = lean_unsigned_to_nat(5u);
v___x_3453_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3452_);
v___x_3454_ = l_Lean_Syntax_isNone(v___x_3453_);
if (v___x_3454_ == 0)
{
uint8_t v___x_3455_; 
lean_inc(v___x_3453_);
v___x_3455_ = l_Lean_Syntax_matchesNull(v___x_3453_, v___y_3443_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; lean_object* v___x_3457_; 
lean_dec(v___x_3453_);
lean_dec(v_rbTk_x3f_3449_);
lean_dec(v_kindId_x3f_3448_);
lean_dec(v_colonEqTk_x3f_3447_);
lean_dec(v_kindTk_x3f_3446_);
lean_dec(v_lbTk_x3f_3445_);
lean_dec(v___y_3444_);
lean_dec(v___y_3442_);
lean_dec(v___y_3440_);
lean_dec(v___y_3438_);
lean_dec(v_x_3277_);
v___x_3456_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3456_);
lean_ctor_set(v___x_3457_, 1, v___y_3451_);
return v___x_3457_;
}
else
{
lean_object* v_cat_x3f_3458_; lean_object* v___x_3459_; uint8_t v___x_3460_; 
v_cat_x3f_3458_ = l_Lean_Syntax_getArg(v___x_3453_, v___y_3441_);
v___x_3459_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_cat_x3f_3458_);
v___x_3460_ = l_Lean_Syntax_isOfKind(v_cat_x3f_3458_, v___x_3459_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
lean_dec(v_cat_x3f_3458_);
lean_dec(v___x_3453_);
lean_dec(v_rbTk_x3f_3449_);
lean_dec(v_kindId_x3f_3448_);
lean_dec(v_colonEqTk_x3f_3447_);
lean_dec(v_kindTk_x3f_3446_);
lean_dec(v_lbTk_x3f_3445_);
lean_dec(v___y_3444_);
lean_dec(v___y_3442_);
lean_dec(v___y_3440_);
lean_dec(v___y_3438_);
lean_dec(v_x_3277_);
v___x_3461_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3461_);
lean_ctor_set(v___x_3462_, 1, v___y_3451_);
return v___x_3462_;
}
else
{
lean_object* v_catColonTk_x3f_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; 
v_catColonTk_x3f_3463_ = l_Lean_Syntax_getArg(v___x_3453_, v___x_3404_);
lean_dec(v___x_3453_);
v___x_3464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3464_, 0, v_catColonTk_x3f_3463_);
v___x_3465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3465_, 0, v_cat_x3f_3458_);
v___y_3406_ = v___y_3438_;
v___y_3407_ = v_lbTk_x3f_3445_;
v___y_3408_ = v_rbTk_x3f_3449_;
v___y_3409_ = v___y_3440_;
v___y_3410_ = v___y_3439_;
v___y_3411_ = v___y_3442_;
v___y_3412_ = v___y_3441_;
v___y_3413_ = v___y_3443_;
v___y_3414_ = v___y_3444_;
v___y_3415_ = v_kindId_x3f_3448_;
v___y_3416_ = v_kindTk_x3f_3446_;
v___y_3417_ = v_colonEqTk_x3f_3447_;
v_catColonTk_x3f_3418_ = v___x_3464_;
v_cat_x3f_3419_ = v___x_3465_;
v___y_3420_ = v___y_3450_;
v___y_3421_ = v___y_3451_;
goto v___jp_3405_;
}
}
}
else
{
lean_object* v___x_3466_; 
lean_dec(v___x_3453_);
v___x_3466_ = lean_box(0);
v___y_3406_ = v___y_3438_;
v___y_3407_ = v_lbTk_x3f_3445_;
v___y_3408_ = v_rbTk_x3f_3449_;
v___y_3409_ = v___y_3440_;
v___y_3410_ = v___y_3439_;
v___y_3411_ = v___y_3442_;
v___y_3412_ = v___y_3441_;
v___y_3413_ = v___y_3443_;
v___y_3414_ = v___y_3444_;
v___y_3415_ = v_kindId_x3f_3448_;
v___y_3416_ = v_kindTk_x3f_3446_;
v___y_3417_ = v_colonEqTk_x3f_3447_;
v_catColonTk_x3f_3418_ = v___x_3466_;
v_cat_x3f_3419_ = v___x_3466_;
v___y_3420_ = v___y_3450_;
v___y_3421_ = v___y_3451_;
goto v___jp_3405_;
}
}
v___jp_3467_:
{
lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; uint8_t v___x_3477_; 
v___x_3473_ = lean_unsigned_to_nat(2u);
v___x_3474_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3473_);
v___x_3475_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__4));
v___x_3476_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3474_);
v___x_3477_ = l_Lean_Syntax_isOfKind(v___x_3474_, v___x_3476_);
if (v___x_3477_ == 0)
{
lean_object* v___x_3478_; lean_object* v___x_3479_; 
lean_dec(v___x_3474_);
lean_dec(v_attributes_x3f_3470_);
lean_dec(v___y_3468_);
lean_dec(v_x_3277_);
v___x_3478_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3479_, 0, v___x_3478_);
lean_ctor_set(v___x_3479_, 1, v___y_3472_);
return v___x_3479_;
}
else
{
lean_object* v___x_3480_; lean_object* v_elabRulesTk_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; uint8_t v___x_3484_; 
v___x_3480_ = lean_unsigned_to_nat(3u);
v_elabRulesTk_3481_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3480_);
v___x_3482_ = lean_unsigned_to_nat(4u);
v___x_3483_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3482_);
v___x_3484_ = l_Lean_Syntax_isNone(v___x_3483_);
if (v___x_3484_ == 0)
{
lean_object* v___x_3485_; uint8_t v___x_3486_; 
v___x_3485_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3483_);
v___x_3486_ = l_Lean_Syntax_matchesNull(v___x_3483_, v___x_3485_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; lean_object* v___x_3488_; 
lean_dec(v___x_3483_);
lean_dec(v_elabRulesTk_3481_);
lean_dec(v___x_3474_);
lean_dec(v_attributes_x3f_3470_);
lean_dec(v___y_3468_);
lean_dec(v_x_3277_);
v___x_3487_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3488_, 0, v___x_3487_);
lean_ctor_set(v___x_3488_, 1, v___y_3472_);
return v___x_3488_;
}
else
{
lean_object* v_kindId_x3f_3489_; lean_object* v___x_3490_; uint8_t v___x_3491_; 
v_kindId_x3f_3489_ = l_Lean_Syntax_getArg(v___x_3483_, v___x_3480_);
v___x_3490_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_kindId_x3f_3489_);
v___x_3491_ = l_Lean_Syntax_isOfKind(v_kindId_x3f_3489_, v___x_3490_);
if (v___x_3491_ == 0)
{
lean_object* v___x_3492_; lean_object* v___x_3493_; 
lean_dec(v_kindId_x3f_3489_);
lean_dec(v___x_3483_);
lean_dec(v_elabRulesTk_3481_);
lean_dec(v___x_3474_);
lean_dec(v_attributes_x3f_3470_);
lean_dec(v___y_3468_);
lean_dec(v_x_3277_);
v___x_3492_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3493_, 0, v___x_3492_);
lean_ctor_set(v___x_3493_, 1, v___y_3472_);
return v___x_3493_;
}
else
{
lean_object* v_lbTk_x3f_3494_; lean_object* v_kindTk_x3f_3495_; lean_object* v_colonEqTk_x3f_3496_; lean_object* v_rbTk_x3f_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; 
v_lbTk_x3f_3494_ = l_Lean_Syntax_getArg(v___x_3483_, v___x_3404_);
v_kindTk_x3f_3495_ = l_Lean_Syntax_getArg(v___x_3483_, v___y_3469_);
v_colonEqTk_x3f_3496_ = l_Lean_Syntax_getArg(v___x_3483_, v___x_3473_);
v_rbTk_x3f_3497_ = l_Lean_Syntax_getArg(v___x_3483_, v___x_3482_);
lean_dec(v___x_3483_);
v___x_3498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3498_, 0, v_lbTk_x3f_3494_);
v___x_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3499_, 0, v_kindTk_x3f_3495_);
v___x_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3500_, 0, v_colonEqTk_x3f_3496_);
v___x_3501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3501_, 0, v_kindId_x3f_3489_);
v___x_3502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3502_, 0, v_rbTk_x3f_3497_);
v___y_3438_ = v___x_3474_;
v___y_3439_ = v___x_3475_;
v___y_3440_ = v_elabRulesTk_3481_;
v___y_3441_ = v___y_3469_;
v___y_3442_ = v___y_3468_;
v___y_3443_ = v___x_3473_;
v___y_3444_ = v_attributes_x3f_3470_;
v_lbTk_x3f_3445_ = v___x_3498_;
v_kindTk_x3f_3446_ = v___x_3499_;
v_colonEqTk_x3f_3447_ = v___x_3500_;
v_kindId_x3f_3448_ = v___x_3501_;
v_rbTk_x3f_3449_ = v___x_3502_;
v___y_3450_ = v___y_3471_;
v___y_3451_ = v___y_3472_;
goto v___jp_3437_;
}
}
}
else
{
lean_object* v___x_3503_; 
lean_dec(v___x_3483_);
v___x_3503_ = lean_box(0);
v___y_3438_ = v___x_3474_;
v___y_3439_ = v___x_3475_;
v___y_3440_ = v_elabRulesTk_3481_;
v___y_3441_ = v___y_3469_;
v___y_3442_ = v___y_3468_;
v___y_3443_ = v___x_3473_;
v___y_3444_ = v_attributes_x3f_3470_;
v_lbTk_x3f_3445_ = v___x_3503_;
v_kindTk_x3f_3446_ = v___x_3503_;
v_colonEqTk_x3f_3447_ = v___x_3503_;
v_kindId_x3f_3448_ = v___x_3503_;
v_rbTk_x3f_3449_ = v___x_3503_;
v___y_3450_ = v___y_3471_;
v___y_3451_ = v___y_3472_;
goto v___jp_3437_;
}
}
}
v___jp_3504_:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; uint8_t v___x_3510_; 
v___x_3508_ = lean_unsigned_to_nat(1u);
v___x_3509_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3508_);
v___x_3510_ = l_Lean_Syntax_isNone(v___x_3509_);
if (v___x_3510_ == 0)
{
uint8_t v___x_3511_; 
lean_inc(v___x_3509_);
v___x_3511_ = l_Lean_Syntax_matchesNull(v___x_3509_, v___x_3508_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
lean_dec(v___x_3509_);
lean_dec(v_docComment_x3f_3505_);
lean_dec(v_x_3277_);
v___x_3512_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3513_, 0, v___x_3512_);
lean_ctor_set(v___x_3513_, 1, v___y_3507_);
return v___x_3513_;
}
else
{
lean_object* v_attributes_x3f_3514_; lean_object* v___x_3515_; uint8_t v___x_3516_; 
v_attributes_x3f_3514_ = l_Lean_Syntax_getArg(v___x_3509_, v___x_3404_);
lean_dec(v___x_3509_);
v___x_3515_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3514_);
v___x_3516_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3514_, v___x_3515_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
lean_dec(v_attributes_x3f_3514_);
lean_dec(v_docComment_x3f_3505_);
lean_dec(v_x_3277_);
v___x_3517_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
lean_ctor_set(v___x_3518_, 1, v___y_3507_);
return v___x_3518_;
}
else
{
lean_object* v___x_3519_; 
v___x_3519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3519_, 0, v_attributes_x3f_3514_);
v___y_3468_ = v_docComment_x3f_3505_;
v___y_3469_ = v___x_3508_;
v_attributes_x3f_3470_ = v___x_3519_;
v___y_3471_ = v___y_3506_;
v___y_3472_ = v___y_3507_;
goto v___jp_3467_;
}
}
}
else
{
lean_object* v___x_3520_; 
lean_dec(v___x_3509_);
v___x_3520_ = lean_box(0);
v___y_3468_ = v_docComment_x3f_3505_;
v___y_3469_ = v___x_3508_;
v_attributes_x3f_3470_ = v___x_3520_;
v___y_3471_ = v___y_3506_;
v___y_3472_ = v___y_3507_;
goto v___jp_3467_;
}
}
}
v___jp_3280_:
{
lean_object* v___x_3296_; 
lean_inc_ref(v___y_3285_);
v___x_3296_ = l_Lean_Fmt_fmtElabDeclarationSignature(v___y_3288_, v___y_3284_, v___y_3281_, v___y_3285_, v___y_3287_, v___y_3283_, v___y_3292_, v___y_3295_, v___y_3291_, v___y_3294_);
lean_dec_ref(v___y_3281_);
if (lean_ptr_tag(v___x_3296_) == 0)
{
lean_object* v_a_3297_; lean_object* v_a_3298_; lean_object* v___x_3299_; 
v_a_3297_ = lean_ctor_get(v___x_3296_, 0);
lean_inc(v_a_3297_);
v_a_3298_ = lean_ctor_get(v___x_3296_, 1);
lean_inc(v_a_3298_);
lean_dec_ref_known(v___x_3296_, 2);
v___x_3299_ = l_Lean_Fmt_fmt(v___y_3282_, v___y_3291_, v_a_3298_);
if (lean_ptr_tag(v___x_3299_) == 0)
{
lean_object* v_a_3300_; lean_object* v_a_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; 
v_a_3300_ = lean_ctor_get(v___x_3299_, 0);
lean_inc(v_a_3300_);
v_a_3301_ = lean_ctor_get(v___x_3299_, 1);
lean_inc(v_a_3301_);
lean_dec_ref_known(v___x_3299_, 2);
v___x_3302_ = l_Lean_Fmt_Layouts_matchDeclaration(v_a_3297_, v_a_3300_);
v___x_3303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3303_, 0, v___y_3286_);
v___x_3304_ = lean_mk_empty_array_with_capacity(v___y_3289_);
v___x_3305_ = lean_array_push(v___x_3304_, v___x_3303_);
v___x_3306_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_3290_, v___y_3293_, v___x_3305_, v___x_3302_, v___y_3291_, v_a_3301_);
lean_dec_ref(v___x_3305_);
return v___x_3306_;
}
else
{
lean_dec(v_a_3297_);
lean_dec(v___y_3293_);
lean_dec(v___y_3290_);
lean_dec(v___y_3286_);
return v___x_3299_;
}
}
else
{
lean_dec(v___y_3293_);
lean_dec(v___y_3290_);
lean_dec(v___y_3286_);
lean_dec(v___y_3282_);
return v___x_3296_;
}
}
v___jp_3307_:
{
if (!lean_is_scalar(v___y_3310_))
{
lean_object* v_val_3323_; lean_object* v___x_3325_; uint8_t v_isShared_3326_; uint8_t v_isSharedCheck_3330_; 
v_val_3323_ = lean_ctor_get(v___y_3310_, 0);
v_isSharedCheck_3330_ = !lean_is_exclusive(v___y_3310_);
if (v_isSharedCheck_3330_ == 0)
{
v___x_3325_ = v___y_3310_;
v_isShared_3326_ = v_isSharedCheck_3330_;
goto v_resetjp_3324_;
}
else
{
lean_inc(v_val_3323_);
lean_dec(v___y_3310_);
v___x_3325_ = lean_box(0);
v_isShared_3326_ = v_isSharedCheck_3330_;
goto v_resetjp_3324_;
}
v_resetjp_3324_:
{
lean_object* v___x_3328_; 
if (v_isShared_3326_ == 0)
{
v___x_3328_ = v___x_3325_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v_val_3323_);
v___x_3328_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
v___y_3281_ = v___y_3308_;
v___y_3282_ = v___y_3309_;
v___y_3283_ = v___y_3322_;
v___y_3284_ = v___y_3311_;
v___y_3285_ = v___y_3312_;
v___y_3286_ = v___y_3313_;
v___y_3287_ = v___y_3314_;
v___y_3288_ = v___y_3315_;
v___y_3289_ = v___y_3316_;
v___y_3290_ = v___y_3317_;
v___y_3291_ = v___y_3318_;
v___y_3292_ = v___y_3319_;
v___y_3293_ = v___y_3320_;
v___y_3294_ = v___y_3321_;
v___y_3295_ = v___x_3328_;
goto v___jp_3280_;
}
}
}
else
{
lean_inc(v___y_3311_);
v___y_3281_ = v___y_3308_;
v___y_3282_ = v___y_3309_;
v___y_3283_ = v___y_3322_;
v___y_3284_ = v___y_3311_;
v___y_3285_ = v___y_3312_;
v___y_3286_ = v___y_3313_;
v___y_3287_ = v___y_3314_;
v___y_3288_ = v___y_3315_;
v___y_3289_ = v___y_3316_;
v___y_3290_ = v___y_3317_;
v___y_3291_ = v___y_3318_;
v___y_3292_ = v___y_3319_;
v___y_3293_ = v___y_3320_;
v___y_3294_ = v___y_3321_;
v___y_3295_ = v___y_3311_;
goto v___jp_3280_;
}
}
v___jp_3331_:
{
lean_object* v___x_3349_; 
v___x_3349_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_3332_, v___y_3346_, v___y_3336_, v___y_3348_, v___y_3338_, v___y_3343_, v___y_3347_);
if (lean_ptr_tag(v___x_3349_) == 0)
{
lean_object* v_a_3350_; lean_object* v_a_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
v_a_3350_ = lean_ctor_get(v___x_3349_, 0);
lean_inc(v_a_3350_);
v_a_3351_ = lean_ctor_get(v___x_3349_, 1);
lean_inc(v_a_3351_);
lean_dec_ref_known(v___x_3349_, 2);
v___x_3352_ = lean_box(0);
v___x_3353_ = lean_mk_empty_array_with_capacity(v___y_3341_);
v___x_3354_ = lean_array_push(v___x_3353_, v_a_3350_);
v___x_3355_ = l_Lean_Fmt_TaggedDoc_empty;
if (!lean_is_scalar(v___y_3334_))
{
lean_object* v_val_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3363_; 
v_val_3356_ = lean_ctor_get(v___y_3334_, 0);
v_isSharedCheck_3363_ = !lean_is_exclusive(v___y_3334_);
if (v_isSharedCheck_3363_ == 0)
{
v___x_3358_ = v___y_3334_;
v_isShared_3359_ = v_isSharedCheck_3363_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_val_3356_);
lean_dec(v___y_3334_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3363_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v___x_3361_; 
if (v_isShared_3359_ == 0)
{
v___x_3361_ = v___x_3358_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3362_; 
v_reuseFailAlloc_3362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3362_, 0, v_val_3356_);
v___x_3361_ = v_reuseFailAlloc_3362_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
v___y_3308_ = v___x_3354_;
v___y_3309_ = v___y_3333_;
v___y_3310_ = v___y_3335_;
v___y_3311_ = v___x_3352_;
v___y_3312_ = v___x_3355_;
v___y_3313_ = v___y_3337_;
v___y_3314_ = v___y_3339_;
v___y_3315_ = v___y_3340_;
v___y_3316_ = v___y_3341_;
v___y_3317_ = v___y_3342_;
v___y_3318_ = v___y_3343_;
v___y_3319_ = v___y_3344_;
v___y_3320_ = v___y_3345_;
v___y_3321_ = v_a_3351_;
v___y_3322_ = v___x_3361_;
goto v___jp_3307_;
}
}
}
else
{
v___y_3308_ = v___x_3354_;
v___y_3309_ = v___y_3333_;
v___y_3310_ = v___y_3335_;
v___y_3311_ = v___x_3352_;
v___y_3312_ = v___x_3355_;
v___y_3313_ = v___y_3337_;
v___y_3314_ = v___y_3339_;
v___y_3315_ = v___y_3340_;
v___y_3316_ = v___y_3341_;
v___y_3317_ = v___y_3342_;
v___y_3318_ = v___y_3343_;
v___y_3319_ = v___y_3344_;
v___y_3320_ = v___y_3345_;
v___y_3321_ = v_a_3351_;
v___y_3322_ = v___x_3352_;
goto v___jp_3307_;
}
}
else
{
lean_dec(v___y_3345_);
lean_dec(v___y_3344_);
lean_dec(v___y_3342_);
lean_dec(v___y_3340_);
lean_dec(v___y_3339_);
lean_dec(v___y_3337_);
lean_dec(v___y_3335_);
lean_dec(v___y_3334_);
lean_dec(v___y_3333_);
return v___x_3349_;
}
}
v___jp_3366_:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; uint8_t v___x_3388_; 
v___x_3384_ = lean_unsigned_to_nat(7u);
v___x_3385_ = l_Lean_Syntax_getArg(v_x_3277_, v___x_3384_);
lean_dec(v_x_3277_);
v___x_3386_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__0));
lean_inc_ref(v___y_3368_);
v___x_3387_ = l_Lean_Name_mkStr4(v___x_3364_, v___x_3365_, v___y_3368_, v___x_3386_);
lean_inc(v___x_3385_);
v___x_3388_ = l_Lean_Syntax_isOfKind(v___x_3385_, v___x_3387_);
lean_dec(v___x_3387_);
if (v___x_3388_ == 0)
{
lean_object* v___x_3389_; lean_object* v___x_3390_; 
lean_dec(v___x_3385_);
lean_dec(v_expectedType_x3f_3381_);
lean_dec(v_leTk_x3f_3380_);
lean_dec(v___y_3379_);
lean_dec(v___y_3378_);
lean_dec(v___y_3377_);
lean_dec(v___y_3375_);
lean_dec(v___y_3374_);
lean_dec(v___y_3373_);
lean_dec(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3367_);
v___x_3389_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3389_);
lean_ctor_set(v___x_3390_, 1, v___y_3383_);
return v___x_3390_;
}
else
{
if (!lean_is_scalar(v___y_3370_))
{
lean_object* v_val_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3399_; 
v_val_3392_ = lean_ctor_get(v___y_3370_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___y_3370_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3394_ = v___y_3370_;
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_val_3392_);
lean_dec(v___y_3370_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v___x_3397_; 
if (v_isShared_3395_ == 0)
{
v___x_3397_ = v___x_3394_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_val_3392_);
v___x_3397_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
v___y_3332_ = v___y_3367_;
v___y_3333_ = v___x_3385_;
v___y_3334_ = v___y_3369_;
v___y_3335_ = v_expectedType_x3f_3381_;
v___y_3336_ = v___y_3371_;
v___y_3337_ = v___y_3372_;
v___y_3338_ = v___y_3373_;
v___y_3339_ = v___y_3374_;
v___y_3340_ = v___y_3375_;
v___y_3341_ = v___y_3376_;
v___y_3342_ = v___y_3377_;
v___y_3343_ = v___y_3382_;
v___y_3344_ = v_leTk_x3f_3380_;
v___y_3345_ = v___y_3378_;
v___y_3346_ = v___y_3379_;
v___y_3347_ = v___y_3383_;
v___y_3348_ = v___x_3397_;
goto v___jp_3331_;
}
}
}
else
{
lean_object* v___x_3391_; 
v___x_3391_ = lean_box(0);
v___y_3332_ = v___y_3367_;
v___y_3333_ = v___x_3385_;
v___y_3334_ = v___y_3369_;
v___y_3335_ = v_expectedType_x3f_3381_;
v___y_3336_ = v___y_3371_;
v___y_3337_ = v___y_3372_;
v___y_3338_ = v___y_3373_;
v___y_3339_ = v___y_3374_;
v___y_3340_ = v___y_3375_;
v___y_3341_ = v___y_3376_;
v___y_3342_ = v___y_3377_;
v___y_3343_ = v___y_3382_;
v___y_3344_ = v_leTk_x3f_3380_;
v___y_3345_ = v___y_3378_;
v___y_3346_ = v___y_3379_;
v___y_3347_ = v___y_3383_;
v___y_3348_ = v___x_3391_;
goto v___jp_3331_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules___boxed(lean_object* v_x_3534_, lean_object* v_a_3535_, lean_object* v_a_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l_Lean_Fmt_fmtElabRules(v_x_3534_, v_a_3535_, v_a_3536_);
lean_dec_ref(v_a_3535_);
return v_res_3537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1(){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3544_ = l_Lean_Fmt_fmtAttribute;
v___x_3545_ = ((lean_object*)(l_Lean_Fmt_fmtElabRules___closed__1));
v___x_3546_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1));
v___x_3547_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtElabRules___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3544_, v___x_3545_, v___x_3546_, v___x_3547_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___boxed(lean_object* v_a_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1();
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
return v_res_3551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab(lean_object* v_x_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_){
_start:
{
lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; lean_object* v___y_3582_; lean_object* v___y_3583_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___y_3596_; lean_object* v___y_3597_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3633_; lean_object* v___y_3634_; lean_object* v___y_3635_; lean_object* v___y_3636_; lean_object* v___y_3637_; lean_object* v___y_3638_; lean_object* v___y_3639_; lean_object* v___y_3640_; lean_object* v___y_3641_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3644_; lean_object* v___y_3677_; lean_object* v___y_3678_; lean_object* v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___y_3688_; lean_object* v___y_3689_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3710_; lean_object* v___y_3711_; lean_object* v___y_3712_; lean_object* v___y_3713_; lean_object* v___y_3714_; lean_object* v___y_3715_; lean_object* v___y_3716_; lean_object* v___y_3717_; lean_object* v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v_leTk_x3f_3725_; lean_object* v_expectedType_x3f_3726_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___x_3740_; uint8_t v___x_3741_; 
v___x_3740_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__1));
lean_inc(v_x_3564_);
v___x_3741_ = l_Lean_Syntax_isOfKind(v_x_3564_, v___x_3740_);
if (v___x_3741_ == 0)
{
lean_object* v___x_3742_; lean_object* v___x_3743_; 
lean_dec(v_x_3564_);
v___x_3742_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3743_, 0, v___x_3742_);
lean_ctor_set(v___x_3743_, 1, v_a_3566_);
return v___x_3743_;
}
else
{
lean_object* v___x_3744_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3754_; lean_object* v___y_3755_; lean_object* v_namedPrio_x3f_3756_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v_namedName_x3f_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v_prec_x3f_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v_attributes_x3f_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v_docComment_x3f_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___x_3894_; uint8_t v___x_3895_; 
v___x_3744_ = lean_unsigned_to_nat(0u);
v___x_3894_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3744_);
v___x_3895_ = l_Lean_Syntax_isNone(v___x_3894_);
if (v___x_3895_ == 0)
{
lean_object* v___x_3896_; uint8_t v___x_3897_; 
v___x_3896_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3894_);
v___x_3897_ = l_Lean_Syntax_matchesNull(v___x_3894_, v___x_3896_);
if (v___x_3897_ == 0)
{
lean_object* v___x_3898_; lean_object* v___x_3899_; 
lean_dec(v___x_3894_);
lean_dec(v_x_3564_);
v___x_3898_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3899_, 0, v___x_3898_);
lean_ctor_set(v___x_3899_, 1, v_a_3566_);
return v___x_3899_;
}
else
{
lean_object* v_docComment_x3f_3900_; lean_object* v___x_3901_; uint8_t v___x_3902_; 
v_docComment_x3f_3900_ = l_Lean_Syntax_getArg(v___x_3894_, v___x_3744_);
lean_dec(v___x_3894_);
v___x_3901_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3900_);
v___x_3902_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3900_, v___x_3901_);
if (v___x_3902_ == 0)
{
lean_object* v___x_3903_; lean_object* v___x_3904_; 
lean_dec(v_docComment_x3f_3900_);
lean_dec(v_x_3564_);
v___x_3903_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3903_);
lean_ctor_set(v___x_3904_, 1, v_a_3566_);
return v___x_3904_;
}
else
{
lean_object* v___x_3905_; 
v___x_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3905_, 0, v_docComment_x3f_3900_);
v_docComment_x3f_3878_ = v___x_3905_;
v___y_3879_ = v_a_3565_;
v___y_3880_ = v_a_3566_;
goto v___jp_3877_;
}
}
}
else
{
lean_object* v___x_3906_; 
lean_dec(v___x_3894_);
v___x_3906_ = lean_box(0);
v_docComment_x3f_3878_ = v___x_3906_;
v___y_3879_ = v_a_3565_;
v___y_3880_ = v_a_3566_;
goto v___jp_3877_;
}
v___jp_3745_:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; size_t v_sz_3762_; size_t v___x_3763_; lean_object* v___x_3764_; 
v___x_3759_ = lean_unsigned_to_nat(7u);
v___x_3760_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3759_);
v___x_3761_ = l_Lean_Syntax_getArgs(v___x_3760_);
lean_dec(v___x_3760_);
v_sz_3762_ = lean_array_size(v___x_3761_);
v___x_3763_ = ((size_t)0ULL);
v___x_3764_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_3762_, v___x_3763_, v___x_3761_);
if (!lean_is_scalar(v___x_3764_))
{
lean_object* v_val_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3798_; 
v_val_3767_ = lean_ctor_get(v___x_3764_, 0);
v_isSharedCheck_3798_ = !lean_is_exclusive(v___x_3764_);
if (v_isSharedCheck_3798_ == 0)
{
v___x_3769_ = v___x_3764_;
v_isShared_3770_ = v_isSharedCheck_3798_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_val_3767_);
lean_dec(v___x_3764_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3798_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; uint8_t v___x_3774_; 
v___x_3771_ = lean_unsigned_to_nat(8u);
v___x_3772_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3771_);
lean_dec(v_x_3564_);
v___x_3773_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__3));
lean_inc(v___x_3772_);
v___x_3774_ = l_Lean_Syntax_isOfKind(v___x_3772_, v___x_3773_);
if (v___x_3774_ == 0)
{
lean_object* v___x_3775_; lean_object* v___x_3776_; 
lean_dec(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_val_3767_);
lean_dec(v_namedPrio_x3f_3756_);
lean_dec(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3751_);
lean_dec(v___y_3749_);
lean_dec(v___y_3746_);
v___x_3775_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3776_, 0, v___x_3775_);
lean_ctor_set(v___x_3776_, 1, v___y_3758_);
return v___x_3776_;
}
else
{
lean_object* v___x_3777_; lean_object* v___x_3778_; uint8_t v___x_3779_; 
v___x_3777_ = l_Lean_Syntax_getArg(v___x_3772_, v___y_3752_);
v___x_3778_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_3777_);
v___x_3779_ = l_Lean_Syntax_isOfKind(v___x_3777_, v___x_3778_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; lean_object* v___x_3781_; 
lean_dec(v___x_3777_);
lean_dec(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_val_3767_);
lean_dec(v_namedPrio_x3f_3756_);
lean_dec(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3751_);
lean_dec(v___y_3749_);
lean_dec(v___y_3746_);
v___x_3780_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3780_);
lean_ctor_set(v___x_3781_, 1, v___y_3758_);
return v___x_3781_;
}
else
{
lean_object* v_colonTk_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; 
v_colonTk_3782_ = l_Lean_Syntax_getArg(v___x_3772_, v___x_3744_);
v___x_3783_ = l_Lean_Syntax_getArg(v___x_3772_, v___y_3748_);
v___x_3784_ = l_Lean_Syntax_isNone(v___x_3783_);
if (v___x_3784_ == 0)
{
uint8_t v___x_3785_; 
lean_inc(v___x_3783_);
v___x_3785_ = l_Lean_Syntax_matchesNull(v___x_3783_, v___y_3748_);
if (v___x_3785_ == 0)
{
lean_object* v___x_3786_; lean_object* v___x_3787_; 
lean_dec(v___x_3783_);
lean_dec(v_colonTk_3782_);
lean_dec(v___x_3777_);
lean_dec(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_val_3767_);
lean_dec(v_namedPrio_x3f_3756_);
lean_dec(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3751_);
lean_dec(v___y_3749_);
lean_dec(v___y_3746_);
v___x_3786_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3786_);
lean_ctor_set(v___x_3787_, 1, v___y_3758_);
return v___x_3787_;
}
else
{
lean_object* v_expectedType_x3f_3788_; uint8_t v___x_3789_; 
v_expectedType_x3f_3788_ = l_Lean_Syntax_getArg(v___x_3783_, v___y_3752_);
lean_inc(v_expectedType_x3f_3788_);
v___x_3789_ = l_Lean_Syntax_isOfKind(v_expectedType_x3f_3788_, v___x_3778_);
if (v___x_3789_ == 0)
{
lean_object* v___x_3790_; lean_object* v___x_3791_; 
lean_dec(v_expectedType_x3f_3788_);
lean_dec(v___x_3783_);
lean_dec(v_colonTk_3782_);
lean_dec(v___x_3777_);
lean_dec(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_val_3767_);
lean_dec(v_namedPrio_x3f_3756_);
lean_dec(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3751_);
lean_dec(v___y_3749_);
lean_dec(v___y_3746_);
v___x_3790_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3790_);
lean_ctor_set(v___x_3791_, 1, v___y_3758_);
return v___x_3791_;
}
else
{
lean_object* v_leTk_x3f_3792_; lean_object* v___x_3794_; 
v_leTk_x3f_3792_ = l_Lean_Syntax_getArg(v___x_3783_, v___x_3744_);
lean_dec(v___x_3783_);
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 0, v_leTk_x3f_3792_);
v___x_3794_ = v___x_3769_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v_leTk_x3f_3792_);
v___x_3794_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
lean_object* v___x_3795_; 
v___x_3795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3795_, 0, v_expectedType_x3f_3788_);
v___y_3710_ = v_val_3767_;
v___y_3711_ = v_namedPrio_x3f_3756_;
v___y_3712_ = v___x_3777_;
v___y_3713_ = v_colonTk_3782_;
v___y_3714_ = v___y_3749_;
v___y_3715_ = v___y_3751_;
v___y_3716_ = v___y_3750_;
v___y_3717_ = v___y_3752_;
v___y_3718_ = v___y_3755_;
v___y_3719_ = v___y_3746_;
v___y_3720_ = v___y_3747_;
v___y_3721_ = v___y_3748_;
v___y_3722_ = v___x_3772_;
v___y_3723_ = v___y_3754_;
v___y_3724_ = v___y_3753_;
v_leTk_x3f_3725_ = v___x_3794_;
v_expectedType_x3f_3726_ = v___x_3795_;
v___y_3727_ = v___y_3757_;
v___y_3728_ = v___y_3758_;
goto v___jp_3709_;
}
}
}
}
else
{
lean_object* v___x_3797_; 
lean_dec(v___x_3783_);
lean_del_object(v___x_3769_);
v___x_3797_ = lean_box(0);
v___y_3710_ = v_val_3767_;
v___y_3711_ = v_namedPrio_x3f_3756_;
v___y_3712_ = v___x_3777_;
v___y_3713_ = v_colonTk_3782_;
v___y_3714_ = v___y_3749_;
v___y_3715_ = v___y_3751_;
v___y_3716_ = v___y_3750_;
v___y_3717_ = v___y_3752_;
v___y_3718_ = v___y_3755_;
v___y_3719_ = v___y_3746_;
v___y_3720_ = v___y_3747_;
v___y_3721_ = v___y_3748_;
v___y_3722_ = v___x_3772_;
v___y_3723_ = v___y_3754_;
v___y_3724_ = v___y_3753_;
v_leTk_x3f_3725_ = v___x_3797_;
v_expectedType_x3f_3726_ = v___x_3797_;
v___y_3727_ = v___y_3757_;
v___y_3728_ = v___y_3758_;
goto v___jp_3709_;
}
}
}
}
}
else
{
lean_object* v___x_3765_; lean_object* v___x_3766_; 
lean_dec(v_namedPrio_x3f_3756_);
lean_dec(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3751_);
lean_dec(v___y_3749_);
lean_dec(v___y_3746_);
lean_dec(v_x_3564_);
v___x_3765_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
lean_ctor_set(v___x_3766_, 1, v___y_3758_);
return v___x_3766_;
}
}
v___jp_3799_:
{
lean_object* v___x_3812_; lean_object* v___x_3813_; uint8_t v___x_3814_; 
v___x_3812_ = lean_unsigned_to_nat(6u);
v___x_3813_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3812_);
v___x_3814_ = l_Lean_Syntax_isNone(v___x_3813_);
if (v___x_3814_ == 0)
{
uint8_t v___x_3815_; 
lean_inc(v___x_3813_);
v___x_3815_ = l_Lean_Syntax_matchesNull(v___x_3813_, v___y_3805_);
if (v___x_3815_ == 0)
{
lean_object* v___x_3816_; lean_object* v___x_3817_; 
lean_dec(v___x_3813_);
lean_dec(v_namedName_x3f_3809_);
lean_dec(v___y_3808_);
lean_dec(v___y_3807_);
lean_dec(v___y_3806_);
lean_dec(v___y_3802_);
lean_dec(v___y_3800_);
lean_dec(v_x_3564_);
v___x_3816_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3817_, 0, v___x_3816_);
lean_ctor_set(v___x_3817_, 1, v___y_3811_);
return v___x_3817_;
}
else
{
lean_object* v_namedPrio_x3f_3818_; lean_object* v___x_3819_; uint8_t v___x_3820_; 
v_namedPrio_x3f_3818_ = l_Lean_Syntax_getArg(v___x_3813_, v___x_3744_);
lean_dec(v___x_3813_);
v___x_3819_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_3818_);
v___x_3820_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_3818_, v___x_3819_);
if (v___x_3820_ == 0)
{
lean_object* v___x_3821_; lean_object* v___x_3822_; 
lean_dec(v_namedPrio_x3f_3818_);
lean_dec(v_namedName_x3f_3809_);
lean_dec(v___y_3808_);
lean_dec(v___y_3807_);
lean_dec(v___y_3806_);
lean_dec(v___y_3802_);
lean_dec(v___y_3800_);
lean_dec(v_x_3564_);
v___x_3821_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3821_);
lean_ctor_set(v___x_3822_, 1, v___y_3811_);
return v___x_3822_;
}
else
{
lean_object* v___x_3823_; 
v___x_3823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3823_, 0, v_namedPrio_x3f_3818_);
v___y_3746_ = v___y_3800_;
v___y_3747_ = v___y_3801_;
v___y_3748_ = v___y_3803_;
v___y_3749_ = v___y_3802_;
v___y_3750_ = v___y_3804_;
v___y_3751_ = v_namedName_x3f_3809_;
v___y_3752_ = v___y_3805_;
v___y_3753_ = v___y_3808_;
v___y_3754_ = v___y_3807_;
v___y_3755_ = v___y_3806_;
v_namedPrio_x3f_3756_ = v___x_3823_;
v___y_3757_ = v___y_3810_;
v___y_3758_ = v___y_3811_;
goto v___jp_3745_;
}
}
}
else
{
lean_object* v___x_3824_; 
lean_dec(v___x_3813_);
v___x_3824_ = lean_box(0);
v___y_3746_ = v___y_3800_;
v___y_3747_ = v___y_3801_;
v___y_3748_ = v___y_3803_;
v___y_3749_ = v___y_3802_;
v___y_3750_ = v___y_3804_;
v___y_3751_ = v_namedName_x3f_3809_;
v___y_3752_ = v___y_3805_;
v___y_3753_ = v___y_3808_;
v___y_3754_ = v___y_3807_;
v___y_3755_ = v___y_3806_;
v_namedPrio_x3f_3756_ = v___x_3824_;
v___y_3757_ = v___y_3810_;
v___y_3758_ = v___y_3811_;
goto v___jp_3745_;
}
}
v___jp_3825_:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; uint8_t v___x_3839_; 
v___x_3837_ = lean_unsigned_to_nat(5u);
v___x_3838_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3837_);
v___x_3839_ = l_Lean_Syntax_isNone(v___x_3838_);
if (v___x_3839_ == 0)
{
uint8_t v___x_3840_; 
lean_inc(v___x_3838_);
v___x_3840_ = l_Lean_Syntax_matchesNull(v___x_3838_, v___y_3831_);
if (v___x_3840_ == 0)
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
lean_dec(v___x_3838_);
lean_dec(v_prec_x3f_3834_);
lean_dec(v___y_3833_);
lean_dec(v___y_3832_);
lean_dec(v___y_3829_);
lean_dec(v___y_3826_);
lean_dec(v_x_3564_);
v___x_3841_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3841_);
lean_ctor_set(v___x_3842_, 1, v___y_3836_);
return v___x_3842_;
}
else
{
lean_object* v_namedName_x3f_3843_; lean_object* v___x_3844_; uint8_t v___x_3845_; 
v_namedName_x3f_3843_ = l_Lean_Syntax_getArg(v___x_3838_, v___x_3744_);
lean_dec(v___x_3838_);
v___x_3844_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_3843_);
v___x_3845_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_3843_, v___x_3844_);
if (v___x_3845_ == 0)
{
lean_object* v___x_3846_; lean_object* v___x_3847_; 
lean_dec(v_namedName_x3f_3843_);
lean_dec(v_prec_x3f_3834_);
lean_dec(v___y_3833_);
lean_dec(v___y_3832_);
lean_dec(v___y_3829_);
lean_dec(v___y_3826_);
lean_dec(v_x_3564_);
v___x_3846_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3846_);
lean_ctor_set(v___x_3847_, 1, v___y_3836_);
return v___x_3847_;
}
else
{
lean_object* v___x_3848_; 
v___x_3848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3848_, 0, v_namedName_x3f_3843_);
v___y_3800_ = v___y_3826_;
v___y_3801_ = v___y_3827_;
v___y_3802_ = v___y_3829_;
v___y_3803_ = v___y_3828_;
v___y_3804_ = v___y_3830_;
v___y_3805_ = v___y_3831_;
v___y_3806_ = v___y_3833_;
v___y_3807_ = v_prec_x3f_3834_;
v___y_3808_ = v___y_3832_;
v_namedName_x3f_3809_ = v___x_3848_;
v___y_3810_ = v___y_3835_;
v___y_3811_ = v___y_3836_;
goto v___jp_3799_;
}
}
}
else
{
lean_object* v___x_3849_; 
lean_dec(v___x_3838_);
v___x_3849_ = lean_box(0);
v___y_3800_ = v___y_3826_;
v___y_3801_ = v___y_3827_;
v___y_3802_ = v___y_3829_;
v___y_3803_ = v___y_3828_;
v___y_3804_ = v___y_3830_;
v___y_3805_ = v___y_3831_;
v___y_3806_ = v___y_3833_;
v___y_3807_ = v_prec_x3f_3834_;
v___y_3808_ = v___y_3832_;
v_namedName_x3f_3809_ = v___x_3849_;
v___y_3810_ = v___y_3835_;
v___y_3811_ = v___y_3836_;
goto v___jp_3799_;
}
}
v___jp_3850_:
{
lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; uint8_t v___x_3859_; 
v___x_3856_ = lean_unsigned_to_nat(2u);
v___x_3857_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3856_);
v___x_3858_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3857_);
v___x_3859_ = l_Lean_Syntax_isOfKind(v___x_3857_, v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3860_; lean_object* v___x_3861_; 
lean_dec(v___x_3857_);
lean_dec(v_attributes_x3f_3853_);
lean_dec(v___y_3851_);
lean_dec(v_x_3564_);
v___x_3860_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3861_, 0, v___x_3860_);
lean_ctor_set(v___x_3861_, 1, v___y_3855_);
return v___x_3861_;
}
else
{
lean_object* v___x_3862_; lean_object* v_elabTk_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; uint8_t v___x_3866_; 
v___x_3862_ = lean_unsigned_to_nat(3u);
v_elabTk_3863_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3862_);
v___x_3864_ = lean_unsigned_to_nat(4u);
v___x_3865_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3864_);
v___x_3866_ = l_Lean_Syntax_isNone(v___x_3865_);
if (v___x_3866_ == 0)
{
uint8_t v___x_3867_; 
lean_inc(v___x_3865_);
v___x_3867_ = l_Lean_Syntax_matchesNull(v___x_3865_, v___y_3852_);
if (v___x_3867_ == 0)
{
lean_object* v___x_3868_; lean_object* v___x_3869_; 
lean_dec(v___x_3865_);
lean_dec(v_elabTk_3863_);
lean_dec(v___x_3857_);
lean_dec(v_attributes_x3f_3853_);
lean_dec(v___y_3851_);
lean_dec(v_x_3564_);
v___x_3868_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3869_, 0, v___x_3868_);
lean_ctor_set(v___x_3869_, 1, v___y_3855_);
return v___x_3869_;
}
else
{
lean_object* v_prec_x3f_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; 
v_prec_x3f_3870_ = l_Lean_Syntax_getArg(v___x_3865_, v___x_3744_);
lean_dec(v___x_3865_);
v___x_3871_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_3870_);
v___x_3872_ = l_Lean_Syntax_isOfKind(v_prec_x3f_3870_, v___x_3871_);
if (v___x_3872_ == 0)
{
lean_object* v___x_3873_; lean_object* v___x_3874_; 
lean_dec(v_prec_x3f_3870_);
lean_dec(v_elabTk_3863_);
lean_dec(v___x_3857_);
lean_dec(v_attributes_x3f_3853_);
lean_dec(v___y_3851_);
lean_dec(v_x_3564_);
v___x_3873_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3874_, 0, v___x_3873_);
lean_ctor_set(v___x_3874_, 1, v___y_3855_);
return v___x_3874_;
}
else
{
lean_object* v___x_3875_; 
v___x_3875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3875_, 0, v_prec_x3f_3870_);
v___y_3826_ = v___x_3857_;
v___y_3827_ = v___x_3862_;
v___y_3828_ = v___x_3856_;
v___y_3829_ = v___y_3851_;
v___y_3830_ = v___x_3864_;
v___y_3831_ = v___y_3852_;
v___y_3832_ = v_elabTk_3863_;
v___y_3833_ = v_attributes_x3f_3853_;
v_prec_x3f_3834_ = v___x_3875_;
v___y_3835_ = v___y_3854_;
v___y_3836_ = v___y_3855_;
goto v___jp_3825_;
}
}
}
else
{
lean_object* v___x_3876_; 
lean_dec(v___x_3865_);
v___x_3876_ = lean_box(0);
v___y_3826_ = v___x_3857_;
v___y_3827_ = v___x_3862_;
v___y_3828_ = v___x_3856_;
v___y_3829_ = v___y_3851_;
v___y_3830_ = v___x_3864_;
v___y_3831_ = v___y_3852_;
v___y_3832_ = v_elabTk_3863_;
v___y_3833_ = v_attributes_x3f_3853_;
v_prec_x3f_3834_ = v___x_3876_;
v___y_3835_ = v___y_3854_;
v___y_3836_ = v___y_3855_;
goto v___jp_3825_;
}
}
}
v___jp_3877_:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; uint8_t v___x_3883_; 
v___x_3881_ = lean_unsigned_to_nat(1u);
v___x_3882_ = l_Lean_Syntax_getArg(v_x_3564_, v___x_3881_);
v___x_3883_ = l_Lean_Syntax_isNone(v___x_3882_);
if (v___x_3883_ == 0)
{
uint8_t v___x_3884_; 
lean_inc(v___x_3882_);
v___x_3884_ = l_Lean_Syntax_matchesNull(v___x_3882_, v___x_3881_);
if (v___x_3884_ == 0)
{
lean_object* v___x_3885_; lean_object* v___x_3886_; 
lean_dec(v___x_3882_);
lean_dec(v_docComment_x3f_3878_);
lean_dec(v_x_3564_);
v___x_3885_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3886_, 0, v___x_3885_);
lean_ctor_set(v___x_3886_, 1, v___y_3880_);
return v___x_3886_;
}
else
{
lean_object* v_attributes_x3f_3887_; lean_object* v___x_3888_; uint8_t v___x_3889_; 
v_attributes_x3f_3887_ = l_Lean_Syntax_getArg(v___x_3882_, v___x_3744_);
lean_dec(v___x_3882_);
v___x_3888_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3887_);
v___x_3889_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3887_, v___x_3888_);
if (v___x_3889_ == 0)
{
lean_object* v___x_3890_; lean_object* v___x_3891_; 
lean_dec(v_attributes_x3f_3887_);
lean_dec(v_docComment_x3f_3878_);
lean_dec(v_x_3564_);
v___x_3890_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
lean_ctor_set(v___x_3891_, 1, v___y_3880_);
return v___x_3891_;
}
else
{
lean_object* v___x_3892_; 
v___x_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3892_, 0, v_attributes_x3f_3887_);
v___y_3851_ = v_docComment_x3f_3878_;
v___y_3852_ = v___x_3881_;
v_attributes_x3f_3853_ = v___x_3892_;
v___y_3854_ = v___y_3879_;
v___y_3855_ = v___y_3880_;
goto v___jp_3850_;
}
}
}
else
{
lean_object* v___x_3893_; 
lean_dec(v___x_3882_);
v___x_3893_ = lean_box(0);
v___y_3851_ = v_docComment_x3f_3878_;
v___y_3852_ = v___x_3881_;
v_attributes_x3f_3853_ = v___x_3893_;
v___y_3854_ = v___y_3879_;
v___y_3855_ = v___y_3880_;
goto v___jp_3850_;
}
}
}
v___jp_3567_:
{
lean_object* v___x_3584_; 
v___x_3584_ = l_Lean_Fmt_fmtElabDeclarationSignature(v___y_3581_, v___y_3571_, v___y_3568_, v___y_3576_, v___y_3579_, v___y_3580_, v___y_3582_, v___y_3583_, v___y_3578_, v___y_3572_);
lean_dec_ref(v___y_3568_);
if (lean_ptr_tag(v___x_3584_) == 0)
{
lean_object* v_a_3585_; lean_object* v_a_3586_; uint8_t v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v_a_3585_ = lean_ctor_get(v___x_3584_, 0);
lean_inc(v_a_3585_);
v_a_3586_ = lean_ctor_get(v___x_3584_, 1);
lean_inc(v_a_3586_);
lean_dec_ref_known(v___x_3584_, 2);
v___x_3587_ = 0;
v___x_3588_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_3585_, v___y_3569_, v___y_3575_, v___x_3587_);
v___x_3589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3589_, 0, v___y_3577_);
v___x_3590_ = lean_mk_empty_array_with_capacity(v___y_3573_);
v___x_3591_ = lean_array_push(v___x_3590_, v___x_3589_);
v___x_3592_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_3570_, v___y_3574_, v___x_3591_, v___x_3588_, v___y_3578_, v_a_3586_);
lean_dec_ref(v___x_3591_);
return v___x_3592_;
}
else
{
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3575_);
lean_dec(v___y_3574_);
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
return v___x_3584_;
}
}
v___jp_3593_:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___x_3612_ = lean_mk_empty_array_with_capacity(v___y_3606_);
v___x_3613_ = lean_array_push(v___x_3612_, v___y_3610_);
v___x_3614_ = lean_array_push(v___x_3613_, v___y_3607_);
v___x_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3615_, 0, v___y_3596_);
v___x_3616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3616_, 0, v___y_3595_);
if (!lean_is_scalar(v___y_3605_))
{
lean_object* v_val_3618_; lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3625_; 
v_val_3618_ = lean_ctor_get(v___y_3605_, 0);
v_isSharedCheck_3625_ = !lean_is_exclusive(v___y_3605_);
if (v_isSharedCheck_3625_ == 0)
{
v___x_3620_ = v___y_3605_;
v_isShared_3621_ = v_isSharedCheck_3625_;
goto v_resetjp_3619_;
}
else
{
lean_inc(v_val_3618_);
lean_dec(v___y_3605_);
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
v_reuseFailAlloc_3624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v_val_3618_);
v___x_3623_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3622_;
}
v_reusejp_3622_:
{
v___y_3568_ = v___x_3614_;
v___y_3569_ = v___y_3594_;
v___y_3570_ = v___y_3597_;
v___y_3571_ = v___y_3611_;
v___y_3572_ = v___y_3598_;
v___y_3573_ = v___y_3599_;
v___y_3574_ = v___y_3600_;
v___y_3575_ = v___y_3601_;
v___y_3576_ = v___y_3602_;
v___y_3577_ = v___y_3603_;
v___y_3578_ = v___y_3604_;
v___y_3579_ = v___x_3615_;
v___y_3580_ = v___x_3616_;
v___y_3581_ = v___y_3608_;
v___y_3582_ = v___y_3609_;
v___y_3583_ = v___x_3623_;
goto v___jp_3567_;
}
}
}
else
{
lean_object* v___x_3617_; 
v___x_3617_ = lean_box(0);
v___y_3568_ = v___x_3614_;
v___y_3569_ = v___y_3594_;
v___y_3570_ = v___y_3597_;
v___y_3571_ = v___y_3611_;
v___y_3572_ = v___y_3598_;
v___y_3573_ = v___y_3599_;
v___y_3574_ = v___y_3600_;
v___y_3575_ = v___y_3601_;
v___y_3576_ = v___y_3602_;
v___y_3577_ = v___y_3603_;
v___y_3578_ = v___y_3604_;
v___y_3579_ = v___x_3615_;
v___y_3580_ = v___x_3616_;
v___y_3581_ = v___y_3608_;
v___y_3582_ = v___y_3609_;
v___y_3583_ = v___x_3617_;
goto v___jp_3567_;
}
}
v___jp_3626_:
{
lean_object* v___x_3645_; 
v___x_3645_ = l_Lean_Fmt_fmt_x3f(v___y_3644_, v___y_3637_, v___y_3632_);
if (lean_ptr_tag(v___x_3645_) == 0)
{
lean_object* v_a_3646_; lean_object* v_a_3647_; lean_object* v___x_3648_; 
v_a_3646_ = lean_ctor_get(v___x_3645_, 0);
lean_inc(v_a_3646_);
v_a_3647_ = lean_ctor_get(v___x_3645_, 1);
lean_inc(v_a_3647_);
lean_dec_ref_known(v___x_3645_, 2);
v___x_3648_ = l_Lean_Fmt_fmtArray___redArg(v___y_3627_, v___y_3637_, v_a_3647_);
if (lean_ptr_tag(v___x_3648_) == 0)
{
lean_object* v_a_3649_; lean_object* v_a_3650_; lean_object* v___x_3651_; 
v_a_3649_ = lean_ctor_get(v___x_3648_, 0);
lean_inc(v_a_3649_);
v_a_3650_ = lean_ctor_get(v___x_3648_, 1);
lean_inc(v_a_3650_);
lean_dec_ref_known(v___x_3648_, 2);
v___x_3651_ = l_Lean_Fmt_fmt(v___y_3630_, v___y_3637_, v_a_3650_);
if (lean_ptr_tag(v___x_3651_) == 0)
{
lean_object* v_a_3652_; lean_object* v_a_3653_; lean_object* v___x_3654_; 
v_a_3652_ = lean_ctor_get(v___x_3651_, 0);
lean_inc(v_a_3652_);
v_a_3653_ = lean_ctor_get(v___x_3651_, 1);
lean_inc(v_a_3653_);
lean_dec_ref_known(v___x_3651_, 2);
v___x_3654_ = l_Lean_Fmt_fmt(v___y_3635_, v___y_3637_, v_a_3653_);
if (lean_ptr_tag(v___x_3654_) == 0)
{
lean_object* v_a_3655_; lean_object* v_a_3656_; lean_object* v___x_3657_; 
v_a_3655_ = lean_ctor_get(v___x_3654_, 0);
lean_inc(v_a_3655_);
v_a_3656_ = lean_ctor_get(v___x_3654_, 1);
lean_inc(v_a_3656_);
lean_dec_ref_known(v___x_3654_, 2);
v___x_3657_ = l_Lean_Fmt_Layouts_fill(v_a_3649_);
lean_dec(v_a_3649_);
if (!lean_is_scalar(v___y_3640_))
{
lean_object* v_val_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3666_; 
v_val_3659_ = lean_ctor_get(v___y_3640_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v___y_3640_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3661_ = v___y_3640_;
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_val_3659_);
lean_dec(v___y_3640_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3664_; 
if (v_isShared_3662_ == 0)
{
v___x_3664_ = v___x_3661_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_val_3659_);
v___x_3664_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
v___y_3594_ = v_a_3652_;
v___y_3595_ = v___y_3628_;
v___y_3596_ = v___y_3629_;
v___y_3597_ = v___y_3631_;
v___y_3598_ = v_a_3656_;
v___y_3599_ = v___y_3633_;
v___y_3600_ = v___y_3634_;
v___y_3601_ = v_a_3655_;
v___y_3602_ = v___x_3657_;
v___y_3603_ = v___y_3636_;
v___y_3604_ = v___y_3637_;
v___y_3605_ = v___y_3638_;
v___y_3606_ = v___y_3639_;
v___y_3607_ = v_a_3646_;
v___y_3608_ = v___y_3641_;
v___y_3609_ = v___y_3642_;
v___y_3610_ = v___y_3643_;
v___y_3611_ = v___x_3664_;
goto v___jp_3593_;
}
}
}
else
{
lean_object* v___x_3658_; 
v___x_3658_ = lean_box(0);
v___y_3594_ = v_a_3652_;
v___y_3595_ = v___y_3628_;
v___y_3596_ = v___y_3629_;
v___y_3597_ = v___y_3631_;
v___y_3598_ = v_a_3656_;
v___y_3599_ = v___y_3633_;
v___y_3600_ = v___y_3634_;
v___y_3601_ = v_a_3655_;
v___y_3602_ = v___x_3657_;
v___y_3603_ = v___y_3636_;
v___y_3604_ = v___y_3637_;
v___y_3605_ = v___y_3638_;
v___y_3606_ = v___y_3639_;
v___y_3607_ = v_a_3646_;
v___y_3608_ = v___y_3641_;
v___y_3609_ = v___y_3642_;
v___y_3610_ = v___y_3643_;
v___y_3611_ = v___x_3658_;
goto v___jp_3593_;
}
}
else
{
lean_dec(v_a_3652_);
lean_dec(v_a_3649_);
lean_dec(v_a_3646_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec(v___y_3638_);
lean_dec(v___y_3636_);
lean_dec(v___y_3634_);
lean_dec(v___y_3631_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
return v___x_3654_;
}
}
else
{
lean_dec(v_a_3649_);
lean_dec(v_a_3646_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec(v___y_3638_);
lean_dec(v___y_3636_);
lean_dec(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec(v___y_3631_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
return v___x_3651_;
}
}
else
{
lean_object* v_a_3667_; lean_object* v_a_3668_; lean_object* v___x_3670_; uint8_t v_isShared_3671_; uint8_t v_isSharedCheck_3675_; 
lean_dec(v_a_3646_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec(v___y_3638_);
lean_dec(v___y_3636_);
lean_dec(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
v_a_3667_ = lean_ctor_get(v___x_3648_, 0);
v_a_3668_ = lean_ctor_get(v___x_3648_, 1);
v_isSharedCheck_3675_ = !lean_is_exclusive(v___x_3648_);
if (v_isSharedCheck_3675_ == 0)
{
v___x_3670_ = v___x_3648_;
v_isShared_3671_ = v_isSharedCheck_3675_;
goto v_resetjp_3669_;
}
else
{
lean_inc(v_a_3668_);
lean_inc(v_a_3667_);
lean_dec(v___x_3648_);
v___x_3670_ = lean_box(0);
v_isShared_3671_ = v_isSharedCheck_3675_;
goto v_resetjp_3669_;
}
v_resetjp_3669_:
{
lean_object* v___x_3673_; 
if (v_isShared_3671_ == 0)
{
v___x_3673_ = v___x_3670_;
goto v_reusejp_3672_;
}
else
{
lean_object* v_reuseFailAlloc_3674_; 
v_reuseFailAlloc_3674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3674_, 0, v_a_3667_);
lean_ctor_set(v_reuseFailAlloc_3674_, 1, v_a_3668_);
v___x_3673_ = v_reuseFailAlloc_3674_;
goto v_reusejp_3672_;
}
v_reusejp_3672_:
{
return v___x_3673_;
}
}
}
}
else
{
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec(v___y_3638_);
lean_dec(v___y_3636_);
lean_dec(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
lean_dec_ref(v___y_3627_);
return v___x_3645_;
}
}
v___jp_3676_:
{
lean_object* v___x_3695_; 
v___x_3695_ = l_Lean_Fmt_fmt_x3f(v___y_3694_, v___y_3687_, v___y_3692_);
if (lean_ptr_tag(v___x_3695_) == 0)
{
if (!lean_is_scalar(v___y_3678_))
{
lean_object* v_a_3699_; lean_object* v_a_3700_; lean_object* v_val_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3708_; 
v_a_3699_ = lean_ctor_get(v___x_3695_, 0);
lean_inc(v_a_3699_);
v_a_3700_ = lean_ctor_get(v___x_3695_, 1);
lean_inc(v_a_3700_);
lean_dec_ref_known(v___x_3695_, 2);
v_val_3701_ = lean_ctor_get(v___y_3678_, 0);
v_isSharedCheck_3708_ = !lean_is_exclusive(v___y_3678_);
if (v_isSharedCheck_3708_ == 0)
{
v___x_3703_ = v___y_3678_;
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_val_3701_);
lean_dec(v___y_3678_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___x_3706_; 
if (v_isShared_3704_ == 0)
{
v___x_3706_ = v___x_3703_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3707_; 
v_reuseFailAlloc_3707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3707_, 0, v_val_3701_);
v___x_3706_ = v_reuseFailAlloc_3707_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
v___y_3627_ = v___y_3677_;
v___y_3628_ = v___y_3679_;
v___y_3629_ = v___y_3680_;
v___y_3630_ = v___y_3681_;
v___y_3631_ = v___y_3682_;
v___y_3632_ = v_a_3700_;
v___y_3633_ = v___y_3683_;
v___y_3634_ = v___y_3684_;
v___y_3635_ = v___y_3685_;
v___y_3636_ = v___y_3686_;
v___y_3637_ = v___y_3687_;
v___y_3638_ = v___y_3688_;
v___y_3639_ = v___y_3689_;
v___y_3640_ = v___y_3691_;
v___y_3641_ = v___y_3690_;
v___y_3642_ = v___y_3693_;
v___y_3643_ = v_a_3699_;
v___y_3644_ = v___x_3706_;
goto v___jp_3626_;
}
}
}
else
{
lean_object* v_a_3696_; lean_object* v_a_3697_; lean_object* v___x_3698_; 
v_a_3696_ = lean_ctor_get(v___x_3695_, 0);
lean_inc(v_a_3696_);
v_a_3697_ = lean_ctor_get(v___x_3695_, 1);
lean_inc(v_a_3697_);
lean_dec_ref_known(v___x_3695_, 2);
v___x_3698_ = lean_box(0);
v___y_3627_ = v___y_3677_;
v___y_3628_ = v___y_3679_;
v___y_3629_ = v___y_3680_;
v___y_3630_ = v___y_3681_;
v___y_3631_ = v___y_3682_;
v___y_3632_ = v_a_3697_;
v___y_3633_ = v___y_3683_;
v___y_3634_ = v___y_3684_;
v___y_3635_ = v___y_3685_;
v___y_3636_ = v___y_3686_;
v___y_3637_ = v___y_3687_;
v___y_3638_ = v___y_3688_;
v___y_3639_ = v___y_3689_;
v___y_3640_ = v___y_3691_;
v___y_3641_ = v___y_3690_;
v___y_3642_ = v___y_3693_;
v___y_3643_ = v_a_3696_;
v___y_3644_ = v___x_3698_;
goto v___jp_3626_;
}
}
else
{
lean_dec(v___y_3693_);
lean_dec(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec(v___y_3688_);
lean_dec(v___y_3686_);
lean_dec(v___y_3685_);
lean_dec(v___y_3684_);
lean_dec(v___y_3682_);
lean_dec(v___y_3681_);
lean_dec(v___y_3680_);
lean_dec(v___y_3679_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
return v___x_3695_;
}
}
v___jp_3709_:
{
lean_object* v_darrowTk_3729_; lean_object* v___x_3730_; 
v_darrowTk_3729_ = l_Lean_Syntax_getArg(v___y_3722_, v___y_3720_);
v___x_3730_ = l_Lean_Syntax_getArg(v___y_3722_, v___y_3716_);
lean_dec(v___y_3722_);
if (!lean_is_scalar(v___y_3715_))
{
lean_object* v_val_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3739_; 
v_val_3732_ = lean_ctor_get(v___y_3715_, 0);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___y_3715_);
if (v_isSharedCheck_3739_ == 0)
{
v___x_3734_ = v___y_3715_;
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_val_3732_);
lean_dec(v___y_3715_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3737_; 
if (v_isShared_3735_ == 0)
{
v___x_3737_ = v___x_3734_;
goto v_reusejp_3736_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v_val_3732_);
v___x_3737_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3736_;
}
v_reusejp_3736_:
{
v___y_3677_ = v___y_3710_;
v___y_3678_ = v___y_3711_;
v___y_3679_ = v___y_3712_;
v___y_3680_ = v___y_3713_;
v___y_3681_ = v_darrowTk_3729_;
v___y_3682_ = v___y_3714_;
v___y_3683_ = v___y_3717_;
v___y_3684_ = v___y_3718_;
v___y_3685_ = v___x_3730_;
v___y_3686_ = v___y_3719_;
v___y_3687_ = v___y_3727_;
v___y_3688_ = v_expectedType_x3f_3726_;
v___y_3689_ = v___y_3721_;
v___y_3690_ = v___y_3724_;
v___y_3691_ = v___y_3723_;
v___y_3692_ = v___y_3728_;
v___y_3693_ = v_leTk_x3f_3725_;
v___y_3694_ = v___x_3737_;
goto v___jp_3676_;
}
}
}
else
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_box(0);
v___y_3677_ = v___y_3710_;
v___y_3678_ = v___y_3711_;
v___y_3679_ = v___y_3712_;
v___y_3680_ = v___y_3713_;
v___y_3681_ = v_darrowTk_3729_;
v___y_3682_ = v___y_3714_;
v___y_3683_ = v___y_3717_;
v___y_3684_ = v___y_3718_;
v___y_3685_ = v___x_3730_;
v___y_3686_ = v___y_3719_;
v___y_3687_ = v___y_3727_;
v___y_3688_ = v_expectedType_x3f_3726_;
v___y_3689_ = v___y_3721_;
v___y_3690_ = v___y_3724_;
v___y_3691_ = v___y_3723_;
v___y_3692_ = v___y_3728_;
v___y_3693_ = v_leTk_x3f_3725_;
v___y_3694_ = v___x_3731_;
goto v___jp_3676_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab___boxed(lean_object* v_x_3907_, lean_object* v_a_3908_, lean_object* v_a_3909_){
_start:
{
lean_object* v_res_3910_; 
v_res_3910_ = l_Lean_Fmt_fmtElab(v_x_3907_, v_a_3908_, v_a_3909_);
lean_dec_ref(v_a_3908_);
return v_res_3910_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1(){
_start:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; 
v___x_3917_ = l_Lean_Fmt_fmtAttribute;
v___x_3918_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__1));
v___x_3919_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1));
v___x_3920_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtElab___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3917_, v___x_3918_, v___x_3919_, v___x_3920_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___boxed(lean_object* v_a_3923_){
_start:
{
lean_object* v_res_3924_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1();
v_res_3924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3924_, 0, _res.v0);
}
return v_res_3924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate(lean_object* v_x_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3940_; lean_object* v___y_3941_; lean_object* v___y_3942_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v___y_3945_; lean_object* v___y_3946_; lean_object* v___y_3957_; lean_object* v___y_3958_; lean_object* v___y_3959_; lean_object* v___y_3960_; lean_object* v___y_3961_; lean_object* v___y_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_4002_; lean_object* v___y_4003_; lean_object* v___y_4004_; lean_object* v___y_4005_; lean_object* v___y_4006_; lean_object* v___y_4007_; lean_object* v___y_4008_; lean_object* v___y_4009_; lean_object* v___y_4010_; lean_object* v___y_4011_; lean_object* v___y_4012_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v___y_4030_; lean_object* v___y_4031_; lean_object* v___y_4032_; lean_object* v___y_4033_; lean_object* v___y_4034_; lean_object* v___y_4035_; lean_object* v_namedPrio_x3f_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v___x_4067_; uint8_t v___x_4068_; 
v___x_4067_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredicate___closed__1));
lean_inc(v_x_3931_);
v___x_4068_ = l_Lean_Syntax_isOfKind(v_x_3931_, v___x_4067_);
if (v___x_4068_ == 0)
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
lean_dec(v_x_3931_);
v___x_4069_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4070_, 0, v___x_4069_);
lean_ctor_set(v___x_4070_, 1, v_a_3933_);
return v___x_4070_;
}
else
{
lean_object* v___x_4071_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___y_4077_; lean_object* v_namedName_x3f_4078_; lean_object* v___y_4079_; lean_object* v___y_4080_; lean_object* v___y_4095_; lean_object* v___y_4096_; lean_object* v___y_4097_; lean_object* v_attrKind_x3f_4098_; lean_object* v___y_4099_; lean_object* v___y_4100_; lean_object* v___y_4117_; lean_object* v___y_4118_; lean_object* v_attributes_x3f_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v_docComment_x3f_4136_; lean_object* v___y_4137_; lean_object* v___y_4138_; lean_object* v___x_4152_; uint8_t v___x_4153_; 
v___x_4071_ = lean_unsigned_to_nat(0u);
v___x_4152_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4071_);
v___x_4153_ = l_Lean_Syntax_isNone(v___x_4152_);
if (v___x_4153_ == 0)
{
lean_object* v___x_4154_; uint8_t v___x_4155_; 
v___x_4154_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4152_);
v___x_4155_ = l_Lean_Syntax_matchesNull(v___x_4152_, v___x_4154_);
if (v___x_4155_ == 0)
{
lean_object* v___x_4156_; lean_object* v___x_4157_; 
lean_dec(v___x_4152_);
lean_dec(v_x_3931_);
v___x_4156_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
lean_ctor_set(v___x_4157_, 1, v_a_3933_);
return v___x_4157_;
}
else
{
lean_object* v_docComment_x3f_4158_; lean_object* v___x_4159_; uint8_t v___x_4160_; 
v_docComment_x3f_4158_ = l_Lean_Syntax_getArg(v___x_4152_, v___x_4071_);
lean_dec(v___x_4152_);
v___x_4159_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_4158_);
v___x_4160_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_4158_, v___x_4159_);
if (v___x_4160_ == 0)
{
lean_object* v___x_4161_; lean_object* v___x_4162_; 
lean_dec(v_docComment_x3f_4158_);
lean_dec(v_x_3931_);
v___x_4161_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4161_);
lean_ctor_set(v___x_4162_, 1, v_a_3933_);
return v___x_4162_;
}
else
{
lean_object* v___x_4163_; 
v___x_4163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4163_, 0, v_docComment_x3f_4158_);
v_docComment_x3f_4136_ = v___x_4163_;
v___y_4137_ = v_a_3932_;
v___y_4138_ = v_a_3933_;
goto v___jp_4135_;
}
}
}
else
{
lean_object* v___x_4164_; 
lean_dec(v___x_4152_);
v___x_4164_ = lean_box(0);
v_docComment_x3f_4136_ = v___x_4164_;
v___y_4137_ = v_a_3932_;
v___y_4138_ = v_a_3933_;
goto v___jp_4135_;
}
v___jp_4072_:
{
lean_object* v___x_4081_; lean_object* v___x_4082_; uint8_t v___x_4083_; 
v___x_4081_ = lean_unsigned_to_nat(5u);
v___x_4082_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4081_);
v___x_4083_ = l_Lean_Syntax_isNone(v___x_4082_);
if (v___x_4083_ == 0)
{
uint8_t v___x_4084_; 
lean_inc(v___x_4082_);
v___x_4084_ = l_Lean_Syntax_matchesNull(v___x_4082_, v___y_4073_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; lean_object* v___x_4086_; 
lean_dec(v___x_4082_);
lean_dec(v_namedName_x3f_4078_);
lean_dec(v___y_4077_);
lean_dec(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec(v_x_3931_);
v___x_4085_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4086_, 0, v___x_4085_);
lean_ctor_set(v___x_4086_, 1, v___y_4080_);
return v___x_4086_;
}
else
{
lean_object* v_namedPrio_x3f_4087_; lean_object* v___x_4088_; uint8_t v___x_4089_; 
v_namedPrio_x3f_4087_ = l_Lean_Syntax_getArg(v___x_4082_, v___x_4071_);
lean_dec(v___x_4082_);
v___x_4088_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_4087_);
v___x_4089_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_4087_, v___x_4088_);
if (v___x_4089_ == 0)
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
lean_dec(v_namedPrio_x3f_4087_);
lean_dec(v_namedName_x3f_4078_);
lean_dec(v___y_4077_);
lean_dec(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec(v_x_3931_);
v___x_4090_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4091_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4090_);
lean_ctor_set(v___x_4091_, 1, v___y_4080_);
return v___x_4091_;
}
else
{
lean_object* v___x_4092_; 
v___x_4092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_namedPrio_x3f_4087_);
v___y_4030_ = v___y_4073_;
v___y_4031_ = v_namedName_x3f_4078_;
v___y_4032_ = v___y_4074_;
v___y_4033_ = v___y_4075_;
v___y_4034_ = v___y_4076_;
v___y_4035_ = v___y_4077_;
v_namedPrio_x3f_4036_ = v___x_4092_;
v___y_4037_ = v___y_4079_;
v___y_4038_ = v___y_4080_;
goto v___jp_4029_;
}
}
}
else
{
lean_object* v___x_4093_; 
lean_dec(v___x_4082_);
v___x_4093_ = lean_box(0);
v___y_4030_ = v___y_4073_;
v___y_4031_ = v_namedName_x3f_4078_;
v___y_4032_ = v___y_4074_;
v___y_4033_ = v___y_4075_;
v___y_4034_ = v___y_4076_;
v___y_4035_ = v___y_4077_;
v_namedPrio_x3f_4036_ = v___x_4093_;
v___y_4037_ = v___y_4079_;
v___y_4038_ = v___y_4080_;
goto v___jp_4029_;
}
}
v___jp_4094_:
{
lean_object* v___x_4101_; lean_object* v_binderPredicateTk_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; uint8_t v___x_4105_; 
v___x_4101_ = lean_unsigned_to_nat(3u);
v_binderPredicateTk_4102_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4101_);
v___x_4103_ = lean_unsigned_to_nat(4u);
v___x_4104_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4103_);
v___x_4105_ = l_Lean_Syntax_isNone(v___x_4104_);
if (v___x_4105_ == 0)
{
uint8_t v___x_4106_; 
lean_inc(v___x_4104_);
v___x_4106_ = l_Lean_Syntax_matchesNull(v___x_4104_, v___y_4095_);
if (v___x_4106_ == 0)
{
lean_object* v___x_4107_; lean_object* v___x_4108_; 
lean_dec(v___x_4104_);
lean_dec(v_binderPredicateTk_4102_);
lean_dec(v_attrKind_x3f_4098_);
lean_dec(v___y_4097_);
lean_dec(v___y_4096_);
lean_dec(v_x_3931_);
v___x_4107_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4108_, 0, v___x_4107_);
lean_ctor_set(v___x_4108_, 1, v___y_4100_);
return v___x_4108_;
}
else
{
lean_object* v_namedName_x3f_4109_; lean_object* v___x_4110_; uint8_t v___x_4111_; 
v_namedName_x3f_4109_ = l_Lean_Syntax_getArg(v___x_4104_, v___x_4071_);
lean_dec(v___x_4104_);
v___x_4110_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_4109_);
v___x_4111_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_4109_, v___x_4110_);
if (v___x_4111_ == 0)
{
lean_object* v___x_4112_; lean_object* v___x_4113_; 
lean_dec(v_namedName_x3f_4109_);
lean_dec(v_binderPredicateTk_4102_);
lean_dec(v_attrKind_x3f_4098_);
lean_dec(v___y_4097_);
lean_dec(v___y_4096_);
lean_dec(v_x_3931_);
v___x_4112_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4113_, 0, v___x_4112_);
lean_ctor_set(v___x_4113_, 1, v___y_4100_);
return v___x_4113_;
}
else
{
lean_object* v___x_4114_; 
v___x_4114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4114_, 0, v_namedName_x3f_4109_);
v___y_4073_ = v___y_4095_;
v___y_4074_ = v_binderPredicateTk_4102_;
v___y_4075_ = v___y_4096_;
v___y_4076_ = v_attrKind_x3f_4098_;
v___y_4077_ = v___y_4097_;
v_namedName_x3f_4078_ = v___x_4114_;
v___y_4079_ = v___y_4099_;
v___y_4080_ = v___y_4100_;
goto v___jp_4072_;
}
}
}
else
{
lean_object* v___x_4115_; 
lean_dec(v___x_4104_);
v___x_4115_ = lean_box(0);
v___y_4073_ = v___y_4095_;
v___y_4074_ = v_binderPredicateTk_4102_;
v___y_4075_ = v___y_4096_;
v___y_4076_ = v_attrKind_x3f_4098_;
v___y_4077_ = v___y_4097_;
v_namedName_x3f_4078_ = v___x_4115_;
v___y_4079_ = v___y_4099_;
v___y_4080_ = v___y_4100_;
goto v___jp_4072_;
}
}
v___jp_4116_:
{
lean_object* v___x_4122_; lean_object* v___x_4123_; uint8_t v___x_4124_; 
v___x_4122_ = lean_unsigned_to_nat(2u);
v___x_4123_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4122_);
v___x_4124_ = l_Lean_Syntax_isNone(v___x_4123_);
if (v___x_4124_ == 0)
{
uint8_t v___x_4125_; 
lean_inc(v___x_4123_);
v___x_4125_ = l_Lean_Syntax_matchesNull(v___x_4123_, v___y_4117_);
if (v___x_4125_ == 0)
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_dec(v___x_4123_);
lean_dec(v_attributes_x3f_4119_);
lean_dec(v___y_4118_);
lean_dec(v_x_3931_);
v___x_4126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4126_);
lean_ctor_set(v___x_4127_, 1, v___y_4121_);
return v___x_4127_;
}
else
{
lean_object* v_attrKind_x3f_4128_; lean_object* v___x_4129_; uint8_t v___x_4130_; 
v_attrKind_x3f_4128_ = l_Lean_Syntax_getArg(v___x_4123_, v___x_4071_);
lean_dec(v___x_4123_);
v___x_4129_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v_attrKind_x3f_4128_);
v___x_4130_ = l_Lean_Syntax_isOfKind(v_attrKind_x3f_4128_, v___x_4129_);
if (v___x_4130_ == 0)
{
lean_object* v___x_4131_; lean_object* v___x_4132_; 
lean_dec(v_attrKind_x3f_4128_);
lean_dec(v_attributes_x3f_4119_);
lean_dec(v___y_4118_);
lean_dec(v_x_3931_);
v___x_4131_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4132_, 0, v___x_4131_);
lean_ctor_set(v___x_4132_, 1, v___y_4121_);
return v___x_4132_;
}
else
{
lean_object* v___x_4133_; 
v___x_4133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4133_, 0, v_attrKind_x3f_4128_);
v___y_4095_ = v___y_4117_;
v___y_4096_ = v_attributes_x3f_4119_;
v___y_4097_ = v___y_4118_;
v_attrKind_x3f_4098_ = v___x_4133_;
v___y_4099_ = v___y_4120_;
v___y_4100_ = v___y_4121_;
goto v___jp_4094_;
}
}
}
else
{
lean_object* v___x_4134_; 
lean_dec(v___x_4123_);
v___x_4134_ = lean_box(0);
v___y_4095_ = v___y_4117_;
v___y_4096_ = v_attributes_x3f_4119_;
v___y_4097_ = v___y_4118_;
v_attrKind_x3f_4098_ = v___x_4134_;
v___y_4099_ = v___y_4120_;
v___y_4100_ = v___y_4121_;
goto v___jp_4094_;
}
}
v___jp_4135_:
{
lean_object* v___x_4139_; lean_object* v___x_4140_; uint8_t v___x_4141_; 
v___x_4139_ = lean_unsigned_to_nat(1u);
v___x_4140_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4139_);
v___x_4141_ = l_Lean_Syntax_isNone(v___x_4140_);
if (v___x_4141_ == 0)
{
uint8_t v___x_4142_; 
lean_inc(v___x_4140_);
v___x_4142_ = l_Lean_Syntax_matchesNull(v___x_4140_, v___x_4139_);
if (v___x_4142_ == 0)
{
lean_object* v___x_4143_; lean_object* v___x_4144_; 
lean_dec(v___x_4140_);
lean_dec(v_docComment_x3f_4136_);
lean_dec(v_x_3931_);
v___x_4143_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4143_);
lean_ctor_set(v___x_4144_, 1, v___y_4138_);
return v___x_4144_;
}
else
{
lean_object* v_attributes_x3f_4145_; lean_object* v___x_4146_; uint8_t v___x_4147_; 
v_attributes_x3f_4145_ = l_Lean_Syntax_getArg(v___x_4140_, v___x_4071_);
lean_dec(v___x_4140_);
v___x_4146_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_4145_);
v___x_4147_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_4145_, v___x_4146_);
if (v___x_4147_ == 0)
{
lean_object* v___x_4148_; lean_object* v___x_4149_; 
lean_dec(v_attributes_x3f_4145_);
lean_dec(v_docComment_x3f_4136_);
lean_dec(v_x_3931_);
v___x_4148_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4149_, 0, v___x_4148_);
lean_ctor_set(v___x_4149_, 1, v___y_4138_);
return v___x_4149_;
}
else
{
lean_object* v___x_4150_; 
v___x_4150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4150_, 0, v_attributes_x3f_4145_);
v___y_4117_ = v___x_4139_;
v___y_4118_ = v_docComment_x3f_4136_;
v_attributes_x3f_4119_ = v___x_4150_;
v___y_4120_ = v___y_4137_;
v___y_4121_ = v___y_4138_;
goto v___jp_4116_;
}
}
}
else
{
lean_object* v___x_4151_; 
lean_dec(v___x_4140_);
v___x_4151_ = lean_box(0);
v___y_4117_ = v___x_4139_;
v___y_4118_ = v_docComment_x3f_4136_;
v_attributes_x3f_4119_ = v___x_4151_;
v___y_4120_ = v___y_4137_;
v___y_4121_ = v___y_4138_;
goto v___jp_4116_;
}
}
}
v___jp_3934_:
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; uint8_t v___x_3954_; lean_object* v___x_3955_; 
v___x_3947_ = lean_mk_empty_array_with_capacity(v___y_3936_);
v___x_3948_ = lean_array_push(v___x_3947_, v___y_3946_);
v___x_3949_ = lean_box(0);
v___x_3950_ = lean_unsigned_to_nat(2u);
v___x_3951_ = lean_mk_empty_array_with_capacity(v___x_3950_);
v___x_3952_ = lean_array_push(v___x_3951_, v___y_3941_);
v___x_3953_ = lean_array_push(v___x_3952_, v___y_3935_);
v___x_3954_ = 0;
v___x_3955_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_3943_, v___y_3940_, v___x_3948_, v___y_3939_, v___x_3949_, v___x_3953_, v___y_3938_, v___x_3949_, v___x_3949_, v___y_3942_, v___y_3945_, v___x_3954_, v___y_3944_, v___y_3937_);
lean_dec_ref(v___x_3953_);
lean_dec_ref(v___x_3948_);
return v___x_3955_;
}
v___jp_3956_:
{
lean_object* v___x_3970_; 
v___x_3970_ = l_Lean_Fmt_fmt_x3f(v___y_3969_, v___y_3968_, v___y_3967_);
if (lean_ptr_tag(v___x_3970_) == 0)
{
lean_object* v_a_3971_; lean_object* v_a_3972_; lean_object* v___x_3973_; 
v_a_3971_ = lean_ctor_get(v___x_3970_, 0);
lean_inc(v_a_3971_);
v_a_3972_ = lean_ctor_get(v___x_3970_, 1);
lean_inc(v_a_3972_);
lean_dec_ref_known(v___x_3970_, 2);
v___x_3973_ = l_Lean_Fmt_fmt(v___y_3965_, v___y_3968_, v_a_3972_);
if (lean_ptr_tag(v___x_3973_) == 0)
{
lean_object* v_a_3974_; lean_object* v_a_3975_; lean_object* v___x_3976_; 
v_a_3974_ = lean_ctor_get(v___x_3973_, 0);
lean_inc(v_a_3974_);
v_a_3975_ = lean_ctor_get(v___x_3973_, 1);
lean_inc(v_a_3975_);
lean_dec_ref_known(v___x_3973_, 2);
v___x_3976_ = l_Lean_Fmt_fmtArray___redArg(v___y_3960_, v___y_3968_, v_a_3975_);
if (lean_ptr_tag(v___x_3976_) == 0)
{
lean_object* v_a_3977_; lean_object* v_a_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; 
v_a_3977_ = lean_ctor_get(v___x_3976_, 0);
lean_inc(v_a_3977_);
v_a_3978_ = lean_ctor_get(v___x_3976_, 1);
lean_inc(v_a_3978_);
lean_dec_ref_known(v___x_3976_, 2);
v___x_3979_ = lean_mk_empty_array_with_capacity(v___y_3957_);
v___x_3980_ = lean_array_push(v___x_3979_, v_a_3974_);
v___x_3981_ = l_Array_append___redArg(v___x_3980_, v_a_3977_);
lean_dec(v_a_3977_);
v___x_3982_ = l_Lean_Fmt_Layouts_fill(v___x_3981_);
lean_dec_ref(v___x_3981_);
if (!lean_is_scalar(v___y_3963_))
{
lean_object* v_val_3984_; lean_object* v___x_3986_; uint8_t v_isShared_3987_; uint8_t v_isSharedCheck_3991_; 
v_val_3984_ = lean_ctor_get(v___y_3963_, 0);
v_isSharedCheck_3991_ = !lean_is_exclusive(v___y_3963_);
if (v_isSharedCheck_3991_ == 0)
{
v___x_3986_ = v___y_3963_;
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
else
{
lean_inc(v_val_3984_);
lean_dec(v___y_3963_);
v___x_3986_ = lean_box(0);
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
v_resetjp_3985_:
{
lean_object* v___x_3989_; 
if (v_isShared_3987_ == 0)
{
v___x_3989_ = v___x_3986_;
goto v_reusejp_3988_;
}
else
{
lean_object* v_reuseFailAlloc_3990_; 
v_reuseFailAlloc_3990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3990_, 0, v_val_3984_);
v___x_3989_ = v_reuseFailAlloc_3990_;
goto v_reusejp_3988_;
}
v_reusejp_3988_:
{
v___y_3935_ = v_a_3971_;
v___y_3936_ = v___y_3957_;
v___y_3937_ = v_a_3978_;
v___y_3938_ = v___x_3982_;
v___y_3939_ = v___y_3958_;
v___y_3940_ = v___y_3959_;
v___y_3941_ = v___y_3961_;
v___y_3942_ = v___y_3962_;
v___y_3943_ = v___y_3964_;
v___y_3944_ = v___y_3968_;
v___y_3945_ = v___y_3966_;
v___y_3946_ = v___x_3989_;
goto v___jp_3934_;
}
}
}
else
{
lean_object* v___x_3983_; 
v___x_3983_ = lean_box(0);
v___y_3935_ = v_a_3971_;
v___y_3936_ = v___y_3957_;
v___y_3937_ = v_a_3978_;
v___y_3938_ = v___x_3982_;
v___y_3939_ = v___y_3958_;
v___y_3940_ = v___y_3959_;
v___y_3941_ = v___y_3961_;
v___y_3942_ = v___y_3962_;
v___y_3943_ = v___y_3964_;
v___y_3944_ = v___y_3968_;
v___y_3945_ = v___y_3966_;
v___y_3946_ = v___x_3983_;
goto v___jp_3934_;
}
}
else
{
lean_object* v_a_3992_; lean_object* v_a_3993_; lean_object* v___x_3995_; uint8_t v_isShared_3996_; uint8_t v_isSharedCheck_4000_; 
lean_dec(v_a_3974_);
lean_dec(v_a_3971_);
lean_dec(v___y_3966_);
lean_dec(v___y_3964_);
lean_dec(v___y_3963_);
lean_dec(v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec(v___y_3959_);
lean_dec(v___y_3958_);
v_a_3992_ = lean_ctor_get(v___x_3976_, 0);
v_a_3993_ = lean_ctor_get(v___x_3976_, 1);
v_isSharedCheck_4000_ = !lean_is_exclusive(v___x_3976_);
if (v_isSharedCheck_4000_ == 0)
{
v___x_3995_ = v___x_3976_;
v_isShared_3996_ = v_isSharedCheck_4000_;
goto v_resetjp_3994_;
}
else
{
lean_inc(v_a_3993_);
lean_inc(v_a_3992_);
lean_dec(v___x_3976_);
v___x_3995_ = lean_box(0);
v_isShared_3996_ = v_isSharedCheck_4000_;
goto v_resetjp_3994_;
}
v_resetjp_3994_:
{
lean_object* v___x_3998_; 
if (v_isShared_3996_ == 0)
{
v___x_3998_ = v___x_3995_;
goto v_reusejp_3997_;
}
else
{
lean_object* v_reuseFailAlloc_3999_; 
v_reuseFailAlloc_3999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3999_, 0, v_a_3992_);
lean_ctor_set(v_reuseFailAlloc_3999_, 1, v_a_3993_);
v___x_3998_ = v_reuseFailAlloc_3999_;
goto v_reusejp_3997_;
}
v_reusejp_3997_:
{
return v___x_3998_;
}
}
}
}
else
{
lean_dec(v_a_3971_);
lean_dec(v___y_3966_);
lean_dec(v___y_3964_);
lean_dec(v___y_3963_);
lean_dec(v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec_ref(v___y_3960_);
lean_dec(v___y_3959_);
lean_dec(v___y_3958_);
return v___x_3973_;
}
}
else
{
lean_dec(v___y_3966_);
lean_dec(v___y_3965_);
lean_dec(v___y_3964_);
lean_dec(v___y_3963_);
lean_dec(v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec_ref(v___y_3960_);
lean_dec(v___y_3959_);
lean_dec(v___y_3958_);
return v___x_3970_;
}
}
v___jp_4001_:
{
lean_object* v___x_4015_; 
v___x_4015_ = l_Lean_Fmt_fmt_x3f(v___y_4014_, v___y_4013_, v___y_4003_);
if (lean_ptr_tag(v___x_4015_) == 0)
{
if (!lean_is_scalar(v___y_4008_))
{
lean_object* v_a_4019_; lean_object* v_a_4020_; lean_object* v_val_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4028_; 
v_a_4019_ = lean_ctor_get(v___x_4015_, 0);
lean_inc(v_a_4019_);
v_a_4020_ = lean_ctor_get(v___x_4015_, 1);
lean_inc(v_a_4020_);
lean_dec_ref_known(v___x_4015_, 2);
v_val_4021_ = lean_ctor_get(v___y_4008_, 0);
v_isSharedCheck_4028_ = !lean_is_exclusive(v___y_4008_);
if (v_isSharedCheck_4028_ == 0)
{
v___x_4023_ = v___y_4008_;
v_isShared_4024_ = v_isSharedCheck_4028_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_val_4021_);
lean_dec(v___y_4008_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4028_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v___x_4026_; 
if (v_isShared_4024_ == 0)
{
v___x_4026_ = v___x_4023_;
goto v_reusejp_4025_;
}
else
{
lean_object* v_reuseFailAlloc_4027_; 
v_reuseFailAlloc_4027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4027_, 0, v_val_4021_);
v___x_4026_ = v_reuseFailAlloc_4027_;
goto v_reusejp_4025_;
}
v_reusejp_4025_:
{
v___y_3957_ = v___y_4002_;
v___y_3958_ = v___y_4004_;
v___y_3959_ = v___y_4006_;
v___y_3960_ = v___y_4005_;
v___y_3961_ = v_a_4019_;
v___y_3962_ = v___y_4007_;
v___y_3963_ = v___y_4009_;
v___y_3964_ = v___y_4010_;
v___y_3965_ = v___y_4011_;
v___y_3966_ = v___y_4012_;
v___y_3967_ = v_a_4020_;
v___y_3968_ = v___y_4013_;
v___y_3969_ = v___x_4026_;
goto v___jp_3956_;
}
}
}
else
{
lean_object* v_a_4016_; lean_object* v_a_4017_; lean_object* v___x_4018_; 
v_a_4016_ = lean_ctor_get(v___x_4015_, 0);
lean_inc(v_a_4016_);
v_a_4017_ = lean_ctor_get(v___x_4015_, 1);
lean_inc(v_a_4017_);
lean_dec_ref_known(v___x_4015_, 2);
v___x_4018_ = lean_box(0);
v___y_3957_ = v___y_4002_;
v___y_3958_ = v___y_4004_;
v___y_3959_ = v___y_4006_;
v___y_3960_ = v___y_4005_;
v___y_3961_ = v_a_4016_;
v___y_3962_ = v___y_4007_;
v___y_3963_ = v___y_4009_;
v___y_3964_ = v___y_4010_;
v___y_3965_ = v___y_4011_;
v___y_3966_ = v___y_4012_;
v___y_3967_ = v_a_4017_;
v___y_3968_ = v___y_4013_;
v___y_3969_ = v___x_4018_;
goto v___jp_3956_;
}
}
else
{
lean_dec(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec(v___y_4010_);
lean_dec(v___y_4009_);
lean_dec(v___y_4008_);
lean_dec(v___y_4007_);
lean_dec(v___y_4006_);
lean_dec_ref(v___y_4005_);
lean_dec(v___y_4004_);
return v___x_4015_;
}
}
v___jp_4029_:
{
lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; uint8_t v___x_4042_; 
v___x_4039_ = lean_unsigned_to_nat(6u);
v___x_4040_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4039_);
v___x_4041_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_4040_);
v___x_4042_ = l_Lean_Syntax_isOfKind(v___x_4040_, v___x_4041_);
if (v___x_4042_ == 0)
{
lean_object* v___x_4043_; lean_object* v___x_4044_; 
lean_dec(v___x_4040_);
lean_dec(v_namedPrio_x3f_4036_);
lean_dec(v___y_4035_);
lean_dec(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec(v_x_3931_);
v___x_4043_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4044_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4043_);
lean_ctor_set(v___x_4044_, 1, v___y_4038_);
return v___x_4044_;
}
else
{
lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; size_t v_sz_4048_; size_t v___x_4049_; lean_object* v___x_4050_; 
v___x_4045_ = lean_unsigned_to_nat(7u);
v___x_4046_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4045_);
v___x_4047_ = l_Lean_Syntax_getArgs(v___x_4046_);
lean_dec(v___x_4046_);
v_sz_4048_ = lean_array_size(v___x_4047_);
v___x_4049_ = ((size_t)0ULL);
v___x_4050_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_4048_, v___x_4049_, v___x_4047_);
if (!lean_is_scalar(v___x_4050_))
{
lean_object* v_val_4053_; lean_object* v___x_4054_; lean_object* v_darrowTk_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v_val_4053_ = lean_ctor_get(v___x_4050_, 0);
lean_inc(v_val_4053_);
lean_dec_ref_known(v___x_4050_, 1);
v___x_4054_ = lean_unsigned_to_nat(8u);
v_darrowTk_4055_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4054_);
v___x_4056_ = lean_unsigned_to_nat(9u);
v___x_4057_ = l_Lean_Syntax_getArg(v_x_3931_, v___x_4056_);
lean_dec(v_x_3931_);
if (!lean_is_scalar(v___y_4031_))
{
lean_object* v_val_4059_; lean_object* v___x_4061_; uint8_t v_isShared_4062_; uint8_t v_isSharedCheck_4066_; 
v_val_4059_ = lean_ctor_get(v___y_4031_, 0);
v_isSharedCheck_4066_ = !lean_is_exclusive(v___y_4031_);
if (v_isSharedCheck_4066_ == 0)
{
v___x_4061_ = v___y_4031_;
v_isShared_4062_ = v_isSharedCheck_4066_;
goto v_resetjp_4060_;
}
else
{
lean_inc(v_val_4059_);
lean_dec(v___y_4031_);
v___x_4061_ = lean_box(0);
v_isShared_4062_ = v_isSharedCheck_4066_;
goto v_resetjp_4060_;
}
v_resetjp_4060_:
{
lean_object* v___x_4064_; 
if (v_isShared_4062_ == 0)
{
v___x_4064_ = v___x_4061_;
goto v_reusejp_4063_;
}
else
{
lean_object* v_reuseFailAlloc_4065_; 
v_reuseFailAlloc_4065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4065_, 0, v_val_4059_);
v___x_4064_ = v_reuseFailAlloc_4065_;
goto v_reusejp_4063_;
}
v_reusejp_4063_:
{
v___y_4002_ = v___y_4030_;
v___y_4003_ = v___y_4038_;
v___y_4004_ = v___y_4032_;
v___y_4005_ = v_val_4053_;
v___y_4006_ = v___y_4033_;
v___y_4007_ = v_darrowTk_4055_;
v___y_4008_ = v_namedPrio_x3f_4036_;
v___y_4009_ = v___y_4034_;
v___y_4010_ = v___y_4035_;
v___y_4011_ = v___x_4040_;
v___y_4012_ = v___x_4057_;
v___y_4013_ = v___y_4037_;
v___y_4014_ = v___x_4064_;
goto v___jp_4001_;
}
}
}
else
{
lean_object* v___x_4058_; 
v___x_4058_ = lean_box(0);
v___y_4002_ = v___y_4030_;
v___y_4003_ = v___y_4038_;
v___y_4004_ = v___y_4032_;
v___y_4005_ = v_val_4053_;
v___y_4006_ = v___y_4033_;
v___y_4007_ = v_darrowTk_4055_;
v___y_4008_ = v_namedPrio_x3f_4036_;
v___y_4009_ = v___y_4034_;
v___y_4010_ = v___y_4035_;
v___y_4011_ = v___x_4040_;
v___y_4012_ = v___x_4057_;
v___y_4013_ = v___y_4037_;
v___y_4014_ = v___x_4058_;
goto v___jp_4001_;
}
}
else
{
lean_object* v___x_4051_; lean_object* v___x_4052_; 
lean_dec(v___x_4040_);
lean_dec(v_namedPrio_x3f_4036_);
lean_dec(v___y_4035_);
lean_dec(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec(v_x_3931_);
v___x_4051_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4052_, 0, v___x_4051_);
lean_ctor_set(v___x_4052_, 1, v___y_4038_);
return v___x_4052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate___boxed(lean_object* v_x_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l_Lean_Fmt_fmtBinderPredicate(v_x_4165_, v_a_4166_, v_a_4167_);
lean_dec_ref(v_a_4166_);
return v_res_4168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1(){
_start:
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4175_ = l_Lean_Fmt_fmtAttribute;
v___x_4176_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredicate___closed__1));
v___x_4177_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1));
v___x_4178_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredicate___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4175_, v___x_4176_, v___x_4177_, v___x_4178_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___boxed(lean_object* v_a_4181_){
_start:
{
lean_object* v_res_4182_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1();
v_res_4182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4182_, 0, _res.v0);
}
return v_res_4182_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Syntax(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Syntax(builtin);
}
#ifdef __cplusplus
}
#endif
