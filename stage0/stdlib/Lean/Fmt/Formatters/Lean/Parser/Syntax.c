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
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1(){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_273_ = l_Lean_Fmt_fmtAttribute;
v___x_274_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
v___x_275_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___closed__2));
v___x_276_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrecedence___boxed), 3, 0);
v___x_277_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_273_, v___x_274_, v___x_275_, v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1___boxed(lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1();
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(size_t v_sz_280_, size_t v_i_281_, lean_object* v_bs_282_){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = lean_usize_dec_lt(v_i_281_, v_sz_280_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_284_, 0, v_bs_282_);
return v___x_284_;
}
else
{
lean_object* v_v_285_; lean_object* v___x_286_; lean_object* v_bs_x27_287_; size_t v___x_288_; size_t v___x_289_; lean_object* v___x_290_; 
v_v_285_ = lean_array_uget(v_bs_282_, v_i_281_);
v___x_286_ = lean_unsigned_to_nat(0u);
v_bs_x27_287_ = lean_array_uset(v_bs_282_, v_i_281_, v___x_286_);
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_281_, v___x_288_);
v___x_290_ = lean_array_uset(v_bs_x27_287_, v_i_281_, v_v_285_);
v_i_281_ = v___x_289_;
v_bs_282_ = v___x_290_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0___boxed(lean_object* v_sz_292_, lean_object* v_i_293_, lean_object* v_bs_294_){
_start:
{
size_t v_sz_boxed_295_; size_t v_i_boxed_296_; lean_object* v_res_297_; 
v_sz_boxed_295_ = lean_unbox_usize(v_sz_292_);
lean_dec(v_sz_292_);
v_i_boxed_296_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
v_res_297_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_boxed_295_, v_i_boxed_296_, v_bs_294_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen(lean_object* v_x_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxParen___closed__2));
lean_inc(v_x_305_);
v___x_309_ = l_Lean_Syntax_isOfKind(v_x_305_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; 
lean_dec(v_x_305_);
v___x_310_ = l_Lean_Fmt_Error_partialFormatter;
v___x_311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
lean_ctor_set(v___x_311_, 1, v_a_307_);
return v___x_311_;
}
else
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; size_t v_sz_315_; size_t v___x_316_; lean_object* v___x_317_; 
v___x_312_ = lean_unsigned_to_nat(1u);
v___x_313_ = l_Lean_Syntax_getArg(v_x_305_, v___x_312_);
v___x_314_ = l_Lean_Syntax_getArgs(v___x_313_);
lean_dec(v___x_313_);
v_sz_315_ = lean_array_size(v___x_314_);
v___x_316_ = ((size_t)0ULL);
v___x_317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_315_, v___x_316_, v___x_314_);
if (!lean_is_scalar(v___x_317_))
{
lean_object* v_val_320_; lean_object* v___x_321_; lean_object* v_lbTk_322_; lean_object* v___x_323_; 
v_val_320_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_val_320_);
lean_dec_ref_known(v___x_317_, 1);
v___x_321_ = lean_unsigned_to_nat(0u);
v_lbTk_322_ = l_Lean_Syntax_getArg(v_x_305_, v___x_321_);
v___x_323_ = l_Lean_Fmt_fmt(v_lbTk_322_, v_a_306_, v_a_307_);
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; lean_object* v_a_325_; lean_object* v___x_326_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
v_a_325_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_a_325_);
lean_dec_ref_known(v___x_323_, 2);
v___x_326_ = l_Lean_Fmt_fmtArray___redArg(v_val_320_, v_a_306_, v_a_325_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v___x_329_; lean_object* v_rbTk_330_; lean_object* v___x_331_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc(v_a_327_);
v_a_328_ = lean_ctor_get(v___x_326_, 1);
lean_inc(v_a_328_);
lean_dec_ref_known(v___x_326_, 2);
v___x_329_ = lean_unsigned_to_nat(2u);
v_rbTk_330_ = l_Lean_Syntax_getArg(v_x_305_, v___x_329_);
lean_dec(v_x_305_);
v___x_331_ = l_Lean_Fmt_fmt(v_rbTk_330_, v_a_306_, v_a_328_);
if (lean_ptr_tag(v___x_331_) == 0)
{
lean_object* v_a_332_; lean_object* v_a_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_353_; 
v_a_332_ = lean_ctor_get(v___x_331_, 0);
v_a_333_ = lean_ctor_get(v___x_331_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_331_);
if (v_isSharedCheck_353_ == 0)
{
v___x_335_ = v___x_331_;
v_isShared_336_ = v_isSharedCheck_353_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_a_333_);
lean_inc(v_a_332_);
lean_dec(v___x_331_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_353_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v_args_338_; lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_array_get_size(v_a_327_);
v___x_345_ = lean_nat_dec_lt(v___x_312_, v___x_344_);
if (v___x_345_ == 0)
{
v_args_338_ = v_a_327_;
goto v___jp_337_;
}
else
{
uint8_t v___x_346_; 
v___x_346_ = lean_nat_dec_lt(v___x_321_, v___x_344_);
if (v___x_346_ == 0)
{
v_args_338_ = v_a_327_;
goto v___jp_337_;
}
else
{
lean_object* v_xs_347_; lean_object* v_v_348_; lean_object* v___x_349_; lean_object* v_xs_x27_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_xs_347_ = lean_ensure_exclusive_array(v_a_327_);
v_v_348_ = lean_array_fget_borrowed(v_xs_347_, v___x_321_);
v___x_349_ = lean_box(0);
v_xs_x27_350_ = lean_array_fset_exclusive_no_dec(v_xs_347_, v___x_321_, v___x_349_);
v___x_351_ = l_Lean_Fmt_TaggedDoc_hardNested(v_v_348_);
v___x_352_ = lean_array_fset(v_xs_x27_350_, v___x_321_, v___x_351_);
v_args_338_ = v___x_352_;
goto v___jp_337_;
}
}
v___jp_337_:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_339_ = l_Lean_Fmt_Layouts_fill(v_args_338_);
lean_dec_ref(v_args_338_);
v___x_340_ = l_Lean_Fmt_Layouts_parens(v_a_324_, v___x_339_, v_a_332_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 0, v___x_340_);
v___x_342_ = v___x_335_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_a_333_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
}
else
{
lean_dec(v_a_327_);
lean_dec(v_a_324_);
return v___x_331_;
}
}
else
{
lean_object* v_a_354_; lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_362_; 
lean_dec(v_a_324_);
lean_dec(v_x_305_);
v_a_354_ = lean_ctor_get(v___x_326_, 0);
v_a_355_ = lean_ctor_get(v___x_326_, 1);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_326_);
if (v_isSharedCheck_362_ == 0)
{
v___x_357_ = v___x_326_;
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_inc(v_a_354_);
lean_dec(v___x_326_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_a_354_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_a_355_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
else
{
lean_dec(v_val_320_);
lean_dec(v_x_305_);
return v___x_323_;
}
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; 
lean_dec(v_x_305_);
v___x_318_ = l_Lean_Fmt_Error_partialFormatter;
v___x_319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
lean_ctor_set(v___x_319_, 1, v_a_307_);
return v___x_319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxParen___boxed(lean_object* v_x_363_, lean_object* v_a_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_Fmt_fmtSyntaxParen(v_x_363_, v_a_364_, v_a_365_);
lean_dec_ref(v_a_364_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1(){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_373_ = l_Lean_Fmt_fmtAttribute;
v___x_374_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxParen___closed__2));
v___x_375_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___closed__1));
v___x_376_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxParen___boxed), 3, 0);
v___x_377_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_373_, v___x_374_, v___x_375_, v___x_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1___boxed(lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1();
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat(lean_object* v_x_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__1));
lean_inc(v_x_389_);
v___x_410_ = l_Lean_Syntax_isOfKind(v_x_389_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___x_412_; 
lean_dec(v_x_389_);
v___x_411_ = l_Lean_Fmt_Error_partialFormatter;
v___x_412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v_a_391_);
return v___x_412_;
}
else
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v_prec_x3f_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = l_Lean_Syntax_getArg(v_x_389_, v___x_413_);
v___x_433_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_414_);
v___x_434_ = l_Lean_Syntax_isOfKind(v___x_414_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_436_; 
lean_dec(v___x_414_);
lean_dec(v_x_389_);
v___x_435_ = l_Lean_Fmt_Error_partialFormatter;
v___x_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v_a_391_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_437_ = lean_unsigned_to_nat(1u);
v___x_438_ = l_Lean_Syntax_getArg(v_x_389_, v___x_437_);
lean_dec(v_x_389_);
v___x_439_ = l_Lean_Syntax_isNone(v___x_438_);
if (v___x_439_ == 0)
{
uint8_t v___x_440_; 
lean_inc(v___x_438_);
v___x_440_ = l_Lean_Syntax_matchesNull(v___x_438_, v___x_437_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; lean_object* v___x_442_; 
lean_dec(v___x_438_);
lean_dec(v___x_414_);
v___x_441_ = l_Lean_Fmt_Error_partialFormatter;
v___x_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v_a_391_);
return v___x_442_;
}
else
{
lean_object* v_prec_x3f_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v_prec_x3f_443_ = l_Lean_Syntax_getArg(v___x_438_, v___x_413_);
lean_dec(v___x_438_);
v___x_444_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_443_);
v___x_445_ = l_Lean_Syntax_isOfKind(v_prec_x3f_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
lean_dec(v_prec_x3f_443_);
lean_dec(v___x_414_);
v___x_446_ = l_Lean_Fmt_Error_partialFormatter;
v___x_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v_a_391_);
return v___x_447_;
}
else
{
lean_object* v___x_448_; 
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v_prec_x3f_443_);
v_prec_x3f_416_ = v___x_448_;
v___y_417_ = v_a_390_;
v___y_418_ = v_a_391_;
goto v___jp_415_;
}
}
}
else
{
lean_object* v___x_449_; 
lean_dec(v___x_438_);
v___x_449_ = lean_box(0);
v_prec_x3f_416_ = v___x_449_;
v___y_417_ = v_a_390_;
v___y_418_ = v_a_391_;
goto v___jp_415_;
}
}
v___jp_415_:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_Fmt_fmt(v___x_414_, v___y_417_, v___y_418_);
if (lean_ptr_tag(v___x_419_) == 0)
{
if (!lean_is_scalar(v_prec_x3f_416_))
{
lean_object* v_a_423_; lean_object* v_a_424_; lean_object* v_val_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_432_; 
v_a_423_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_a_423_);
v_a_424_ = lean_ctor_get(v___x_419_, 1);
lean_inc(v_a_424_);
lean_dec_ref_known(v___x_419_, 2);
v_val_425_ = lean_ctor_get(v_prec_x3f_416_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v_prec_x3f_416_);
if (v_isSharedCheck_432_ == 0)
{
v___x_427_ = v_prec_x3f_416_;
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_val_425_);
lean_dec(v_prec_x3f_416_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_430_; 
if (v_isShared_428_ == 0)
{
v___x_430_ = v___x_427_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_val_425_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
v___y_393_ = v___y_417_;
v___y_394_ = v_a_423_;
v___y_395_ = v_a_424_;
v___y_396_ = v___x_430_;
goto v___jp_392_;
}
}
}
else
{
lean_object* v_a_420_; lean_object* v_a_421_; lean_object* v___x_422_; 
v_a_420_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_a_420_);
v_a_421_ = lean_ctor_get(v___x_419_, 1);
lean_inc(v_a_421_);
lean_dec_ref_known(v___x_419_, 2);
v___x_422_ = lean_box(0);
v___y_393_ = v___y_417_;
v___y_394_ = v_a_420_;
v___y_395_ = v_a_421_;
v___y_396_ = v___x_422_;
goto v___jp_392_;
}
}
else
{
lean_dec(v_prec_x3f_416_);
return v___x_419_;
}
}
}
v___jp_392_:
{
lean_object* v___x_397_; 
v___x_397_ = l_Lean_Fmt_fmt_x3f(v___y_396_, v___y_393_, v___y_395_);
if (lean_ptr_tag(v___x_397_) == 0)
{
lean_object* v_a_398_; lean_object* v_a_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_408_; 
v_a_398_ = lean_ctor_get(v___x_397_, 0);
v_a_399_ = lean_ctor_get(v___x_397_, 1);
v_isSharedCheck_408_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_408_ == 0)
{
v___x_401_ = v___x_397_;
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_a_399_);
lean_inc(v_a_398_);
lean_dec(v___x_397_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
uint8_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_403_ = 0;
v___x_404_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_394_, v_a_398_, v___x_403_);
if (v_isShared_402_ == 0)
{
lean_ctor_set(v___x_401_, 0, v___x_404_);
v___x_406_ = v___x_401_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_a_399_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
else
{
lean_dec_ref(v___y_394_);
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCat___boxed(lean_object* v_x_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Lean_Fmt_fmtSyntaxCat(v_x_450_, v_a_451_, v_a_452_);
lean_dec_ref(v_a_451_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1(){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_460_ = l_Lean_Fmt_fmtAttribute;
v___x_461_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__1));
v___x_462_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___closed__1));
v___x_463_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxCat___boxed), 3, 0);
v___x_464_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_460_, v___x_461_, v___x_462_, v___x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1___boxed(lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1();
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary(lean_object* v_x_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnary___closed__1));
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
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = l_Lean_Syntax_getArg(v_x_473_, v___x_480_);
v___x_482_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_481_);
v___x_483_ = l_Lean_Syntax_isOfKind(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; 
lean_dec(v___x_481_);
lean_dec(v_x_473_);
v___x_484_ = l_Lean_Fmt_Error_partialFormatter;
v___x_485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_485_, 0, v___x_484_);
lean_ctor_set(v___x_485_, 1, v_a_475_);
return v___x_485_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; size_t v_sz_489_; size_t v___x_490_; lean_object* v___x_491_; 
v___x_486_ = lean_unsigned_to_nat(2u);
v___x_487_ = l_Lean_Syntax_getArg(v_x_473_, v___x_486_);
v___x_488_ = l_Lean_Syntax_getArgs(v___x_487_);
lean_dec(v___x_487_);
v_sz_489_ = lean_array_size(v___x_488_);
v___x_490_ = ((size_t)0ULL);
v___x_491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_489_, v___x_490_, v___x_488_);
if (!lean_is_scalar(v___x_491_))
{
lean_object* v_val_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_540_; 
v_val_494_ = lean_ctor_get(v___x_491_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_540_ == 0)
{
v___x_496_ = v___x_491_;
v_isShared_497_ = v_isSharedCheck_540_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_val_494_);
lean_dec(v___x_491_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_540_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_Fmt_fmt(v___x_481_, v_a_474_, v_a_475_);
if (lean_ptr_tag(v___x_498_) == 0)
{
lean_object* v_a_499_; lean_object* v_a_500_; lean_object* v___x_501_; lean_object* v_lbTk_502_; lean_object* v___x_503_; 
v_a_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_a_499_);
v_a_500_ = lean_ctor_get(v___x_498_, 1);
lean_inc(v_a_500_);
lean_dec_ref_known(v___x_498_, 2);
v___x_501_ = lean_unsigned_to_nat(1u);
v_lbTk_502_ = l_Lean_Syntax_getArg(v_x_473_, v___x_501_);
v___x_503_ = l_Lean_Fmt_fmt(v_lbTk_502_, v_a_474_, v_a_500_);
if (lean_ptr_tag(v___x_503_) == 0)
{
lean_object* v_a_504_; lean_object* v_a_505_; lean_object* v___x_506_; 
v_a_504_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_a_504_);
v_a_505_ = lean_ctor_get(v___x_503_, 1);
lean_inc(v_a_505_);
lean_dec_ref_known(v___x_503_, 2);
v___x_506_ = l_Lean_Fmt_fmtArray___redArg(v_val_494_, v_a_474_, v_a_505_);
if (lean_ptr_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v_a_508_; lean_object* v___x_509_; lean_object* v_rbTk_510_; lean_object* v___x_511_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_a_507_);
v_a_508_ = lean_ctor_get(v___x_506_, 1);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_506_, 2);
v___x_509_ = lean_unsigned_to_nat(3u);
v_rbTk_510_ = l_Lean_Syntax_getArg(v_x_473_, v___x_509_);
lean_dec(v_x_473_);
v___x_511_ = l_Lean_Fmt_fmt(v_rbTk_510_, v_a_474_, v_a_508_);
if (lean_ptr_tag(v___x_511_) == 0)
{
lean_object* v_a_512_; lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_530_; 
v_a_512_ = lean_ctor_get(v___x_511_, 0);
v_a_513_ = lean_ctor_get(v___x_511_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_530_ == 0)
{
v___x_515_ = v___x_511_;
v_isShared_516_ = v_isSharedCheck_530_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_inc(v_a_512_);
lean_dec(v___x_511_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_530_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_517_ = lean_mk_empty_array_with_capacity(v___x_486_);
v___x_518_ = lean_array_push(v___x_517_, v_a_499_);
v___x_519_ = lean_array_push(v___x_518_, v_a_504_);
v___x_520_ = l_Lean_Fmt_Layouts_atomic(v___x_519_);
lean_dec_ref(v___x_519_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 0, v_a_507_);
v___x_522_ = v___x_496_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_a_507_);
v___x_522_ = v_reuseFailAlloc_529_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_523_ = lean_mk_empty_array_with_capacity(v___x_501_);
v___x_524_ = lean_array_push(v___x_523_, v___x_522_);
v___x_525_ = l_Lean_Fmt_Layouts_metaApplication(v___x_520_, v___x_524_, v_a_512_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_525_);
v___x_527_ = v___x_515_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_a_513_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
else
{
lean_dec(v_a_507_);
lean_dec(v_a_504_);
lean_dec(v_a_499_);
lean_del_object(v___x_496_);
return v___x_511_;
}
}
else
{
lean_object* v_a_531_; lean_object* v_a_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_539_; 
lean_dec(v_a_504_);
lean_dec(v_a_499_);
lean_del_object(v___x_496_);
lean_dec(v_x_473_);
v_a_531_ = lean_ctor_get(v___x_506_, 0);
v_a_532_ = lean_ctor_get(v___x_506_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_539_ == 0)
{
v___x_534_ = v___x_506_;
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_a_532_);
lean_inc(v_a_531_);
lean_dec(v___x_506_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_a_531_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_a_532_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
else
{
lean_dec(v_a_499_);
lean_del_object(v___x_496_);
lean_dec(v_val_494_);
lean_dec(v_x_473_);
return v___x_503_;
}
}
else
{
lean_del_object(v___x_496_);
lean_dec(v_val_494_);
lean_dec(v_x_473_);
return v___x_498_;
}
}
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; 
lean_dec(v___x_481_);
lean_dec(v_x_473_);
v___x_492_ = l_Lean_Fmt_Error_partialFormatter;
v___x_493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v_a_475_);
return v___x_493_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnary___boxed(lean_object* v_x_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_Fmt_fmtSyntaxUnary(v_x_541_, v_a_542_, v_a_543_);
lean_dec_ref(v_a_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1(){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_551_ = l_Lean_Fmt_fmtAttribute;
v___x_552_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnary___closed__1));
v___x_553_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___closed__1));
v___x_554_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxUnary___boxed), 3, 0);
v___x_555_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_551_, v___x_552_, v___x_553_, v___x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1___boxed(lean_object* v_a_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1();
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary(lean_object* v_x_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_567_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxBinary___closed__1));
lean_inc(v_x_564_);
v___x_568_ = l_Lean_Syntax_isOfKind(v_x_564_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; 
lean_dec(v_x_564_);
v___x_569_ = l_Lean_Fmt_Error_partialFormatter;
v___x_570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v_a_566_);
return v___x_570_;
}
else
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_571_ = lean_unsigned_to_nat(0u);
v___x_572_ = l_Lean_Syntax_getArg(v_x_564_, v___x_571_);
v___x_573_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_572_);
v___x_574_ = l_Lean_Syntax_isOfKind(v___x_572_, v___x_573_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; 
lean_dec(v___x_572_);
lean_dec(v_x_564_);
v___x_575_ = l_Lean_Fmt_Error_partialFormatter;
v___x_576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set(v___x_576_, 1, v_a_566_);
return v___x_576_;
}
else
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; size_t v_sz_580_; size_t v___x_581_; lean_object* v___x_582_; 
v___x_577_ = lean_unsigned_to_nat(2u);
v___x_578_ = l_Lean_Syntax_getArg(v_x_564_, v___x_577_);
v___x_579_ = l_Lean_Syntax_getArgs(v___x_578_);
lean_dec(v___x_578_);
v_sz_580_ = lean_array_size(v___x_579_);
v___x_581_ = ((size_t)0ULL);
v___x_582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_580_, v___x_581_, v___x_579_);
if (!lean_is_scalar(v___x_582_))
{
lean_object* v_val_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_666_; 
v_val_585_ = lean_ctor_get(v___x_582_, 0);
v_isSharedCheck_666_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_666_ == 0)
{
v___x_587_ = v___x_582_;
v_isShared_588_ = v_isSharedCheck_666_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_val_585_);
lean_dec(v___x_582_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_666_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; size_t v_sz_592_; lean_object* v___x_593_; 
v___x_589_ = lean_unsigned_to_nat(4u);
v___x_590_ = l_Lean_Syntax_getArg(v_x_564_, v___x_589_);
v___x_591_ = l_Lean_Syntax_getArgs(v___x_590_);
lean_dec(v___x_590_);
v_sz_592_ = lean_array_size(v___x_591_);
v___x_593_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_592_, v___x_581_, v___x_591_);
if (!lean_is_scalar(v___x_593_))
{
lean_object* v_val_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_665_; 
v_val_596_ = lean_ctor_get(v___x_593_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_665_ == 0)
{
v___x_598_ = v___x_593_;
v_isShared_599_ = v_isSharedCheck_665_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_val_596_);
lean_dec(v___x_593_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_665_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; 
v___x_600_ = l_Lean_Fmt_fmt(v___x_572_, v_a_565_, v_a_566_);
if (lean_ptr_tag(v___x_600_) == 0)
{
lean_object* v_a_601_; lean_object* v_a_602_; lean_object* v___x_603_; lean_object* v_lbTk_604_; lean_object* v___x_605_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_601_);
v_a_602_ = lean_ctor_get(v___x_600_, 1);
lean_inc(v_a_602_);
lean_dec_ref_known(v___x_600_, 2);
v___x_603_ = lean_unsigned_to_nat(1u);
v_lbTk_604_ = l_Lean_Syntax_getArg(v_x_564_, v___x_603_);
v___x_605_ = l_Lean_Fmt_fmt(v_lbTk_604_, v_a_565_, v_a_602_);
if (lean_ptr_tag(v___x_605_) == 0)
{
lean_object* v_a_606_; lean_object* v_a_607_; lean_object* v___x_608_; 
v_a_606_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_a_606_);
v_a_607_ = lean_ctor_get(v___x_605_, 1);
lean_inc(v_a_607_);
lean_dec_ref_known(v___x_605_, 2);
v___x_608_ = l_Lean_Fmt_fmtArray___redArg(v_val_585_, v_a_565_, v_a_607_);
if (lean_ptr_tag(v___x_608_) == 0)
{
lean_object* v_a_609_; lean_object* v_a_610_; lean_object* v___x_611_; lean_object* v_commaTk_612_; lean_object* v___x_613_; 
v_a_609_ = lean_ctor_get(v___x_608_, 0);
lean_inc(v_a_609_);
v_a_610_ = lean_ctor_get(v___x_608_, 1);
lean_inc(v_a_610_);
lean_dec_ref_known(v___x_608_, 2);
v___x_611_ = lean_unsigned_to_nat(3u);
v_commaTk_612_ = l_Lean_Syntax_getArg(v_x_564_, v___x_611_);
v___x_613_ = l_Lean_Fmt_fmt(v_commaTk_612_, v_a_565_, v_a_610_);
if (lean_ptr_tag(v___x_613_) == 0)
{
lean_object* v_a_614_; lean_object* v_a_615_; lean_object* v___x_616_; 
v_a_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_a_614_);
v_a_615_ = lean_ctor_get(v___x_613_, 1);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_613_, 2);
v___x_616_ = l_Lean_Fmt_fmtArray___redArg(v_val_596_, v_a_565_, v_a_615_);
if (lean_ptr_tag(v___x_616_) == 0)
{
lean_object* v_a_617_; lean_object* v_a_618_; lean_object* v___x_619_; lean_object* v_rbTk_620_; lean_object* v___x_621_; 
v_a_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_a_617_);
v_a_618_ = lean_ctor_get(v___x_616_, 1);
lean_inc(v_a_618_);
lean_dec_ref_known(v___x_616_, 2);
v___x_619_ = lean_unsigned_to_nat(5u);
v_rbTk_620_ = l_Lean_Syntax_getArg(v_x_564_, v___x_619_);
lean_dec(v_x_564_);
v___x_621_ = l_Lean_Fmt_fmt(v_rbTk_620_, v_a_565_, v_a_618_);
if (lean_ptr_tag(v___x_621_) == 0)
{
lean_object* v_a_622_; lean_object* v_a_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_646_; 
v_a_622_ = lean_ctor_get(v___x_621_, 0);
v_a_623_ = lean_ctor_get(v___x_621_, 1);
v_isSharedCheck_646_ = !lean_is_exclusive(v___x_621_);
if (v_isSharedCheck_646_ == 0)
{
v___x_625_ = v___x_621_;
v_isShared_626_ = v_isSharedCheck_646_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_a_623_);
lean_inc(v_a_622_);
lean_dec(v___x_621_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_646_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_627_ = lean_mk_empty_array_with_capacity(v___x_577_);
v___x_628_ = lean_array_push(v___x_627_, v_a_601_);
v___x_629_ = lean_array_push(v___x_628_, v_a_606_);
v___x_630_ = l_Lean_Fmt_Layouts_atomic(v___x_629_);
lean_dec_ref(v___x_629_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 0, v_a_609_);
v___x_632_ = v___x_598_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_a_609_);
v___x_632_ = v_reuseFailAlloc_645_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_634_; 
if (v_isShared_588_ == 0)
{
lean_ctor_set_tag(v___x_587_, 0);
lean_ctor_set(v___x_587_, 0, v_a_614_);
v___x_634_ = v___x_587_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_a_614_);
v___x_634_ = v_reuseFailAlloc_644_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_642_; 
v___x_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_635_, 0, v_a_617_);
v___x_636_ = lean_mk_empty_array_with_capacity(v___x_611_);
v___x_637_ = lean_array_push(v___x_636_, v___x_632_);
v___x_638_ = lean_array_push(v___x_637_, v___x_634_);
v___x_639_ = lean_array_push(v___x_638_, v___x_635_);
v___x_640_ = l_Lean_Fmt_Layouts_metaApplication(v___x_630_, v___x_639_, v_a_622_);
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 0, v___x_640_);
v___x_642_ = v___x_625_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_a_623_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
}
}
else
{
lean_dec(v_a_617_);
lean_dec(v_a_614_);
lean_dec(v_a_609_);
lean_dec(v_a_606_);
lean_dec(v_a_601_);
lean_del_object(v___x_598_);
lean_del_object(v___x_587_);
return v___x_621_;
}
}
else
{
lean_object* v_a_647_; lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_655_; 
lean_dec(v_a_614_);
lean_dec(v_a_609_);
lean_dec(v_a_606_);
lean_dec(v_a_601_);
lean_del_object(v___x_598_);
lean_del_object(v___x_587_);
lean_dec(v_x_564_);
v_a_647_ = lean_ctor_get(v___x_616_, 0);
v_a_648_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_655_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_655_ == 0)
{
v___x_650_ = v___x_616_;
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_inc(v_a_647_);
lean_dec(v___x_616_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_a_647_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_a_648_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
else
{
lean_dec(v_a_609_);
lean_dec(v_a_606_);
lean_dec(v_a_601_);
lean_del_object(v___x_598_);
lean_dec(v_val_596_);
lean_del_object(v___x_587_);
lean_dec(v_x_564_);
return v___x_613_;
}
}
else
{
lean_object* v_a_656_; lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_664_; 
lean_dec(v_a_606_);
lean_dec(v_a_601_);
lean_del_object(v___x_598_);
lean_dec(v_val_596_);
lean_del_object(v___x_587_);
lean_dec(v_x_564_);
v_a_656_ = lean_ctor_get(v___x_608_, 0);
v_a_657_ = lean_ctor_get(v___x_608_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_608_);
if (v_isSharedCheck_664_ == 0)
{
v___x_659_ = v___x_608_;
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_inc(v_a_656_);
lean_dec(v___x_608_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_662_; 
if (v_isShared_660_ == 0)
{
v___x_662_ = v___x_659_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_a_656_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_a_657_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
}
else
{
lean_dec(v_a_601_);
lean_del_object(v___x_598_);
lean_dec(v_val_596_);
lean_del_object(v___x_587_);
lean_dec(v_val_585_);
lean_dec(v_x_564_);
return v___x_605_;
}
}
else
{
lean_del_object(v___x_598_);
lean_dec(v_val_596_);
lean_del_object(v___x_587_);
lean_dec(v_val_585_);
lean_dec(v_x_564_);
return v___x_600_;
}
}
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; 
lean_del_object(v___x_587_);
lean_dec(v_val_585_);
lean_dec(v___x_572_);
lean_dec(v_x_564_);
v___x_594_ = l_Lean_Fmt_Error_partialFormatter;
v___x_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
lean_ctor_set(v___x_595_, 1, v_a_566_);
return v___x_595_;
}
}
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; 
lean_dec(v___x_572_);
lean_dec(v_x_564_);
v___x_583_ = l_Lean_Fmt_Error_partialFormatter;
v___x_584_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
lean_ctor_set(v___x_584_, 1, v_a_566_);
return v___x_584_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxBinary___boxed(lean_object* v_x_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Lean_Fmt_fmtSyntaxBinary(v_x_667_, v_a_668_, v_a_669_);
lean_dec_ref(v_a_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1(){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_677_ = l_Lean_Fmt_fmtAttribute;
v___x_678_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxBinary___closed__1));
v___x_679_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___closed__1));
v___x_680_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxBinary___boxed), 3, 0);
v___x_681_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_677_, v___x_678_, v___x_679_, v___x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1___boxed(lean_object* v_a_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1();
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy(lean_object* v_x_695_, lean_object* v_a_696_, lean_object* v_a_697_){
_start:
{
lean_object* v___x_698_; uint8_t v___x_699_; 
v___x_698_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__1));
lean_inc(v_x_695_);
v___x_699_ = l_Lean_Syntax_isOfKind(v_x_695_, v___x_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; lean_object* v___x_701_; 
lean_dec(v_x_695_);
v___x_700_ = l_Lean_Fmt_Error_partialFormatter;
v___x_701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v_a_697_);
return v___x_701_;
}
else
{
lean_object* v___x_702_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___x_763_; lean_object* v___x_764_; size_t v_sz_765_; size_t v___x_766_; lean_object* v___x_767_; 
v___x_702_ = lean_unsigned_to_nat(1u);
v___x_763_ = l_Lean_Syntax_getArg(v_x_695_, v___x_702_);
v___x_764_ = l_Lean_Syntax_getArgs(v___x_763_);
lean_dec(v___x_763_);
v_sz_765_ = lean_array_size(v___x_764_);
v___x_766_ = ((size_t)0ULL);
v___x_767_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_765_, v___x_766_, v___x_764_);
if (!lean_is_scalar(v___x_767_))
{
lean_object* v_val_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_852_; 
v_val_770_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_852_ == 0)
{
v___x_772_ = v___x_767_;
v_isShared_773_ = v_isSharedCheck_852_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_val_770_);
lean_dec(v___x_767_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_852_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_774_ = lean_unsigned_to_nat(3u);
v___x_775_ = l_Lean_Syntax_getArg(v_x_695_, v___x_774_);
v___x_776_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_775_);
v___x_777_ = l_Lean_Syntax_isOfKind(v___x_775_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec(v___x_775_);
lean_del_object(v___x_772_);
lean_dec(v_val_770_);
lean_dec(v_x_695_);
v___x_778_ = l_Lean_Fmt_Error_partialFormatter;
v___x_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v_a_697_);
return v___x_779_;
}
else
{
lean_object* v___x_780_; lean_object* v_lbTk_781_; lean_object* v___x_782_; lean_object* v_comma_u2081Tk_783_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v_comma_u2083Tk_x3f_787_; lean_object* v_allowTrailingSepTk_x3f_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v_comma_u2082Tk_x3f_820_; lean_object* v_sepParserArgs_x3f_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_780_ = lean_unsigned_to_nat(0u);
v_lbTk_781_ = l_Lean_Syntax_getArg(v_x_695_, v___x_780_);
v___x_782_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_783_ = l_Lean_Syntax_getArg(v_x_695_, v___x_782_);
v___x_837_ = lean_unsigned_to_nat(4u);
v___x_838_ = l_Lean_Syntax_getArg(v_x_695_, v___x_837_);
v___x_839_ = l_Lean_Syntax_isNone(v___x_838_);
if (v___x_839_ == 0)
{
uint8_t v___x_840_; 
lean_inc(v___x_838_);
v___x_840_ = l_Lean_Syntax_matchesNull(v___x_838_, v___x_782_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; lean_object* v___x_842_; 
lean_dec(v___x_838_);
lean_dec(v_comma_u2081Tk_783_);
lean_dec(v_lbTk_781_);
lean_dec(v___x_775_);
lean_del_object(v___x_772_);
lean_dec(v_val_770_);
lean_dec(v_x_695_);
v___x_841_ = l_Lean_Fmt_Error_partialFormatter;
v___x_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v_a_697_);
return v___x_842_;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; size_t v_sz_845_; lean_object* v___x_846_; 
v___x_843_ = l_Lean_Syntax_getArg(v___x_838_, v___x_702_);
v___x_844_ = l_Lean_Syntax_getArgs(v___x_843_);
lean_dec(v___x_843_);
v_sz_845_ = lean_array_size(v___x_844_);
v___x_846_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_845_, v___x_766_, v___x_844_);
if (!lean_is_scalar(v___x_846_))
{
lean_object* v_comma_u2082Tk_x3f_849_; lean_object* v___x_850_; 
v_comma_u2082Tk_x3f_849_ = l_Lean_Syntax_getArg(v___x_838_, v___x_780_);
lean_dec(v___x_838_);
v___x_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_850_, 0, v_comma_u2082Tk_x3f_849_);
v_comma_u2082Tk_x3f_820_ = v___x_850_;
v_sepParserArgs_x3f_821_ = v___x_846_;
v___y_822_ = v_a_696_;
v___y_823_ = v_a_697_;
goto v___jp_819_;
}
else
{
lean_object* v___x_847_; lean_object* v___x_848_; 
lean_dec(v___x_838_);
lean_dec(v_comma_u2081Tk_783_);
lean_dec(v_lbTk_781_);
lean_dec(v___x_775_);
lean_del_object(v___x_772_);
lean_dec(v_val_770_);
lean_dec(v_x_695_);
v___x_847_ = l_Lean_Fmt_Error_partialFormatter;
v___x_848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v_a_697_);
return v___x_848_;
}
}
}
else
{
lean_object* v___x_851_; 
lean_dec(v___x_838_);
v___x_851_ = lean_box(0);
v_comma_u2082Tk_x3f_820_ = v___x_851_;
v_sepParserArgs_x3f_821_ = v___x_851_;
v___y_822_ = v_a_696_;
v___y_823_ = v_a_697_;
goto v___jp_819_;
}
v___jp_784_:
{
lean_object* v___x_791_; 
v___x_791_ = l_Lean_Fmt_fmt(v_lbTk_781_, v___y_789_, v___y_790_);
if (lean_ptr_tag(v___x_791_) == 0)
{
lean_object* v_a_792_; lean_object* v_a_793_; lean_object* v___x_794_; 
v_a_792_ = lean_ctor_get(v___x_791_, 0);
lean_inc(v_a_792_);
v_a_793_ = lean_ctor_get(v___x_791_, 1);
lean_inc(v_a_793_);
lean_dec_ref_known(v___x_791_, 2);
v___x_794_ = l_Lean_Fmt_fmtArray___redArg(v_val_770_, v___y_789_, v_a_793_);
if (lean_ptr_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v_a_796_; lean_object* v___x_797_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_795_);
v_a_796_ = lean_ctor_get(v___x_794_, 1);
lean_inc(v_a_796_);
lean_dec_ref_known(v___x_794_, 2);
v___x_797_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_783_, v___y_789_, v_a_796_);
if (lean_ptr_tag(v___x_797_) == 0)
{
lean_object* v_a_798_; lean_object* v_a_799_; lean_object* v___x_800_; 
v_a_798_ = lean_ctor_get(v___x_797_, 0);
lean_inc(v_a_798_);
v_a_799_ = lean_ctor_get(v___x_797_, 1);
lean_inc(v_a_799_);
lean_dec_ref_known(v___x_797_, 2);
v___x_800_ = l_Lean_Fmt_fmt(v___x_775_, v___y_789_, v_a_799_);
if (lean_ptr_tag(v___x_800_) == 0)
{
lean_object* v_a_801_; lean_object* v_a_802_; lean_object* v___x_803_; 
v_a_801_ = lean_ctor_get(v___x_800_, 0);
lean_inc(v_a_801_);
v_a_802_ = lean_ctor_get(v___x_800_, 1);
lean_inc(v_a_802_);
lean_dec_ref_known(v___x_800_, 2);
v___x_803_ = l_Lean_Fmt_fmt_x3f(v___y_785_, v___y_789_, v_a_802_);
if (lean_ptr_tag(v___x_803_) == 0)
{
lean_object* v_a_804_; lean_object* v_a_805_; lean_object* v___x_806_; lean_object* v_rbTk_807_; 
v_a_804_ = lean_ctor_get(v___x_803_, 0);
lean_inc(v_a_804_);
v_a_805_ = lean_ctor_get(v___x_803_, 1);
lean_inc(v_a_805_);
lean_dec_ref_known(v___x_803_, 2);
v___x_806_ = lean_unsigned_to_nat(6u);
v_rbTk_807_ = l_Lean_Syntax_getArg(v_x_695_, v___x_806_);
lean_dec(v_x_695_);
if (!lean_is_scalar(v___y_786_))
{
lean_object* v_val_809_; 
v_val_809_ = lean_ctor_get(v___y_786_, 0);
lean_inc(v_val_809_);
lean_dec_ref_known(v___y_786_, 1);
v___y_704_ = v_rbTk_807_;
v___y_705_ = v_comma_u2083Tk_x3f_787_;
v___y_706_ = v_a_798_;
v___y_707_ = v___y_789_;
v___y_708_ = v_a_792_;
v___y_709_ = v_a_805_;
v___y_710_ = v_allowTrailingSepTk_x3f_788_;
v___y_711_ = v_a_804_;
v___y_712_ = v_a_795_;
v___y_713_ = v_a_801_;
v___y_714_ = v_val_809_;
goto v___jp_703_;
}
else
{
lean_object* v___x_808_; 
v___x_808_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__4));
v___y_704_ = v_rbTk_807_;
v___y_705_ = v_comma_u2083Tk_x3f_787_;
v___y_706_ = v_a_798_;
v___y_707_ = v___y_789_;
v___y_708_ = v_a_792_;
v___y_709_ = v_a_805_;
v___y_710_ = v_allowTrailingSepTk_x3f_788_;
v___y_711_ = v_a_804_;
v___y_712_ = v_a_795_;
v___y_713_ = v_a_801_;
v___y_714_ = v___x_808_;
goto v___jp_703_;
}
}
else
{
lean_dec(v_a_801_);
lean_dec(v_a_798_);
lean_dec(v_a_795_);
lean_dec(v_a_792_);
lean_dec(v_allowTrailingSepTk_x3f_788_);
lean_dec(v_comma_u2083Tk_x3f_787_);
lean_dec(v___y_786_);
lean_dec(v_x_695_);
return v___x_803_;
}
}
else
{
lean_dec(v_a_798_);
lean_dec(v_a_795_);
lean_dec(v_a_792_);
lean_dec(v_allowTrailingSepTk_x3f_788_);
lean_dec(v_comma_u2083Tk_x3f_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
lean_dec(v_x_695_);
return v___x_800_;
}
}
else
{
lean_dec(v_a_795_);
lean_dec(v_a_792_);
lean_dec(v_allowTrailingSepTk_x3f_788_);
lean_dec(v_comma_u2083Tk_x3f_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
lean_dec(v___x_775_);
lean_dec(v_x_695_);
return v___x_797_;
}
}
else
{
lean_object* v_a_810_; lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
lean_dec(v_a_792_);
lean_dec(v_allowTrailingSepTk_x3f_788_);
lean_dec(v_comma_u2083Tk_x3f_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
lean_dec(v_comma_u2081Tk_783_);
lean_dec(v___x_775_);
lean_dec(v_x_695_);
v_a_810_ = lean_ctor_get(v___x_794_, 0);
v_a_811_ = lean_ctor_get(v___x_794_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_818_ == 0)
{
v___x_813_ = v___x_794_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_inc(v_a_810_);
lean_dec(v___x_794_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_a_810_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_a_811_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
else
{
lean_dec(v_allowTrailingSepTk_x3f_788_);
lean_dec(v_comma_u2083Tk_x3f_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
lean_dec(v_comma_u2081Tk_783_);
lean_dec(v___x_775_);
lean_dec(v_val_770_);
lean_dec(v_x_695_);
return v___x_791_;
}
}
v___jp_819_:
{
lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_824_ = lean_unsigned_to_nat(5u);
v___x_825_ = l_Lean_Syntax_getArg(v_x_695_, v___x_824_);
v___x_826_ = l_Lean_Syntax_isNone(v___x_825_);
if (v___x_826_ == 0)
{
uint8_t v___x_827_; 
lean_inc(v___x_825_);
v___x_827_ = l_Lean_Syntax_matchesNull(v___x_825_, v___x_782_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_829_; 
lean_dec(v___x_825_);
lean_dec(v_sepParserArgs_x3f_821_);
lean_dec(v_comma_u2082Tk_x3f_820_);
lean_dec(v_comma_u2081Tk_783_);
lean_dec(v_lbTk_781_);
lean_dec(v___x_775_);
lean_del_object(v___x_772_);
lean_dec(v_val_770_);
lean_dec(v_x_695_);
v___x_828_ = l_Lean_Fmt_Error_partialFormatter;
v___x_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v___y_823_);
return v___x_829_;
}
else
{
lean_object* v_comma_u2083Tk_x3f_830_; lean_object* v_allowTrailingSepTk_x3f_831_; lean_object* v___x_833_; 
v_comma_u2083Tk_x3f_830_ = l_Lean_Syntax_getArg(v___x_825_, v___x_780_);
v_allowTrailingSepTk_x3f_831_ = l_Lean_Syntax_getArg(v___x_825_, v___x_702_);
lean_dec(v___x_825_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 0, v_comma_u2083Tk_x3f_830_);
v___x_833_ = v___x_772_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_comma_u2083Tk_x3f_830_);
v___x_833_ = v_reuseFailAlloc_835_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_834_; 
v___x_834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_834_, 0, v_allowTrailingSepTk_x3f_831_);
v___y_785_ = v_comma_u2082Tk_x3f_820_;
v___y_786_ = v_sepParserArgs_x3f_821_;
v_comma_u2083Tk_x3f_787_ = v___x_833_;
v_allowTrailingSepTk_x3f_788_ = v___x_834_;
v___y_789_ = v___y_822_;
v___y_790_ = v___y_823_;
goto v___jp_784_;
}
}
}
else
{
lean_object* v___x_836_; 
lean_dec(v___x_825_);
lean_del_object(v___x_772_);
v___x_836_ = lean_box(0);
v___y_785_ = v_comma_u2082Tk_x3f_820_;
v___y_786_ = v_sepParserArgs_x3f_821_;
v_comma_u2083Tk_x3f_787_ = v___x_836_;
v_allowTrailingSepTk_x3f_788_ = v___x_836_;
v___y_789_ = v___y_822_;
v___y_790_ = v___y_823_;
goto v___jp_784_;
}
}
}
}
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; 
lean_dec(v_x_695_);
v___x_768_ = l_Lean_Fmt_Error_partialFormatter;
v___x_769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
lean_ctor_set(v___x_769_, 1, v_a_697_);
return v___x_769_;
}
v___jp_703_:
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_Fmt_fmtArray___redArg(v___y_714_, v___y_707_, v___y_709_);
if (lean_ptr_tag(v___x_715_) == 0)
{
lean_object* v_a_716_; lean_object* v_a_717_; lean_object* v___x_718_; 
v_a_716_ = lean_ctor_get(v___x_715_, 0);
lean_inc(v_a_716_);
v_a_717_ = lean_ctor_get(v___x_715_, 1);
lean_inc(v_a_717_);
lean_dec_ref_known(v___x_715_, 2);
v___x_718_ = l_Lean_Fmt_fmt_x3f(v___y_705_, v___y_707_, v_a_717_);
if (lean_ptr_tag(v___x_718_) == 0)
{
lean_object* v_a_719_; lean_object* v_a_720_; lean_object* v___x_721_; 
v_a_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_719_);
v_a_720_ = lean_ctor_get(v___x_718_, 1);
lean_inc(v_a_720_);
lean_dec_ref_known(v___x_718_, 2);
v___x_721_ = l_Lean_Fmt_fmt_x3f(v___y_710_, v___y_707_, v_a_720_);
if (lean_ptr_tag(v___x_721_) == 0)
{
lean_object* v_a_722_; lean_object* v_a_723_; lean_object* v___x_724_; 
v_a_722_ = lean_ctor_get(v___x_721_, 0);
lean_inc(v_a_722_);
v_a_723_ = lean_ctor_get(v___x_721_, 1);
lean_inc(v_a_723_);
lean_dec_ref_known(v___x_721_, 2);
v___x_724_ = l_Lean_Fmt_fmt(v___y_704_, v___y_707_, v_a_723_);
if (lean_ptr_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_753_; 
v_a_725_ = lean_ctor_get(v___x_724_, 0);
v_a_726_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_753_ == 0)
{
v___x_728_ = v___x_724_;
v_isShared_729_ = v_isSharedCheck_753_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_inc(v_a_725_);
lean_dec(v___x_724_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_753_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
v___x_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_730_, 0, v___y_712_);
v___x_731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_731_, 0, v___y_706_);
v___x_732_ = lean_mk_empty_array_with_capacity(v___x_702_);
lean_inc_ref(v___x_732_);
v___x_733_ = lean_array_push(v___x_732_, v___y_713_);
v___x_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
v___x_735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_735_, 0, v___y_711_);
v___x_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_736_, 0, v_a_716_);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v_a_719_);
v___x_738_ = lean_array_push(v___x_732_, v_a_722_);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
v___x_740_ = lean_unsigned_to_nat(7u);
v___x_741_ = lean_mk_empty_array_with_capacity(v___x_740_);
v___x_742_ = lean_array_push(v___x_741_, v___x_730_);
v___x_743_ = lean_array_push(v___x_742_, v___x_731_);
v___x_744_ = lean_array_push(v___x_743_, v___x_734_);
v___x_745_ = lean_array_push(v___x_744_, v___x_735_);
v___x_746_ = lean_array_push(v___x_745_, v___x_736_);
v___x_747_ = lean_array_push(v___x_746_, v___x_737_);
v___x_748_ = lean_array_push(v___x_747_, v___x_739_);
v___x_749_ = l_Lean_Fmt_Layouts_metaApplication(v___y_708_, v___x_748_, v_a_725_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_749_);
v___x_751_ = v___x_728_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v_a_726_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
else
{
lean_dec(v_a_722_);
lean_dec(v_a_719_);
lean_dec(v_a_716_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v___y_706_);
return v___x_724_;
}
}
else
{
lean_dec(v_a_719_);
lean_dec(v_a_716_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_704_);
return v___x_721_;
}
}
else
{
lean_dec(v_a_716_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_704_);
return v___x_718_;
}
}
else
{
lean_object* v_a_754_; lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
lean_dec_ref(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
v_a_754_ = lean_ctor_get(v___x_715_, 0);
v_a_755_ = lean_ctor_get(v___x_715_, 1);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_715_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v___x_715_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_inc(v_a_754_);
lean_dec(v___x_715_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_754_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_a_755_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy___boxed(lean_object* v_x_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Lean_Fmt_fmtSyntaxSepBy(v_x_853_, v_a_854_, v_a_855_);
lean_dec_ref(v_a_854_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1(){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_863_ = l_Lean_Fmt_fmtAttribute;
v___x_864_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__1));
v___x_865_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___closed__1));
v___x_866_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxSepBy___boxed), 3, 0);
v___x_867_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_863_, v___x_864_, v___x_865_, v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1___boxed(lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1();
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1(lean_object* v_x_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_879_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy1___closed__1));
lean_inc(v_x_876_);
v___x_880_ = l_Lean_Syntax_isOfKind(v_x_876_, v___x_879_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v___x_882_; 
lean_dec(v_x_876_);
v___x_881_ = l_Lean_Fmt_Error_partialFormatter;
v___x_882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
lean_ctor_set(v___x_882_, 1, v_a_878_);
return v___x_882_;
}
else
{
lean_object* v___x_883_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___x_944_; lean_object* v___x_945_; size_t v_sz_946_; size_t v___x_947_; lean_object* v___x_948_; 
v___x_883_ = lean_unsigned_to_nat(1u);
v___x_944_ = l_Lean_Syntax_getArg(v_x_876_, v___x_883_);
v___x_945_ = l_Lean_Syntax_getArgs(v___x_944_);
lean_dec(v___x_944_);
v_sz_946_ = lean_array_size(v___x_945_);
v___x_947_ = ((size_t)0ULL);
v___x_948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_946_, v___x_947_, v___x_945_);
if (!lean_is_scalar(v___x_948_))
{
lean_object* v_val_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_1033_; 
v_val_951_ = lean_ctor_get(v___x_948_, 0);
v_isSharedCheck_1033_ = !lean_is_exclusive(v___x_948_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_953_ = v___x_948_;
v_isShared_954_ = v_isSharedCheck_1033_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_val_951_);
lean_dec(v___x_948_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_1033_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_955_ = lean_unsigned_to_nat(3u);
v___x_956_ = l_Lean_Syntax_getArg(v_x_876_, v___x_955_);
v___x_957_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_956_);
v___x_958_ = l_Lean_Syntax_isOfKind(v___x_956_, v___x_957_);
if (v___x_958_ == 0)
{
lean_object* v___x_959_; lean_object* v___x_960_; 
lean_dec(v___x_956_);
lean_del_object(v___x_953_);
lean_dec(v_val_951_);
lean_dec(v_x_876_);
v___x_959_ = l_Lean_Fmt_Error_partialFormatter;
v___x_960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
lean_ctor_set(v___x_960_, 1, v_a_878_);
return v___x_960_;
}
else
{
lean_object* v___x_961_; lean_object* v_lbTk_962_; lean_object* v___x_963_; lean_object* v_comma_u2081Tk_964_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v_comma_u2083Tk_x3f_968_; lean_object* v_allowTrailingSepTk_x3f_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v_comma_u2082Tk_x3f_1001_; lean_object* v_sepParserArgs_x3f_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_961_ = lean_unsigned_to_nat(0u);
v_lbTk_962_ = l_Lean_Syntax_getArg(v_x_876_, v___x_961_);
v___x_963_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_964_ = l_Lean_Syntax_getArg(v_x_876_, v___x_963_);
v___x_1018_ = lean_unsigned_to_nat(4u);
v___x_1019_ = l_Lean_Syntax_getArg(v_x_876_, v___x_1018_);
v___x_1020_ = l_Lean_Syntax_isNone(v___x_1019_);
if (v___x_1020_ == 0)
{
uint8_t v___x_1021_; 
lean_inc(v___x_1019_);
v___x_1021_ = l_Lean_Syntax_matchesNull(v___x_1019_, v___x_963_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
lean_dec(v___x_1019_);
lean_dec(v_comma_u2081Tk_964_);
lean_dec(v_lbTk_962_);
lean_dec(v___x_956_);
lean_del_object(v___x_953_);
lean_dec(v_val_951_);
lean_dec(v_x_876_);
v___x_1022_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v_a_878_);
return v___x_1023_;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; size_t v_sz_1026_; lean_object* v___x_1027_; 
v___x_1024_ = l_Lean_Syntax_getArg(v___x_1019_, v___x_883_);
v___x_1025_ = l_Lean_Syntax_getArgs(v___x_1024_);
lean_dec(v___x_1024_);
v_sz_1026_ = lean_array_size(v___x_1025_);
v___x_1027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_1026_, v___x_947_, v___x_1025_);
if (!lean_is_scalar(v___x_1027_))
{
lean_object* v_comma_u2082Tk_x3f_1030_; lean_object* v___x_1031_; 
v_comma_u2082Tk_x3f_1030_ = l_Lean_Syntax_getArg(v___x_1019_, v___x_961_);
lean_dec(v___x_1019_);
v___x_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1031_, 0, v_comma_u2082Tk_x3f_1030_);
v_comma_u2082Tk_x3f_1001_ = v___x_1031_;
v_sepParserArgs_x3f_1002_ = v___x_1027_;
v___y_1003_ = v_a_877_;
v___y_1004_ = v_a_878_;
goto v___jp_1000_;
}
else
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_dec(v___x_1019_);
lean_dec(v_comma_u2081Tk_964_);
lean_dec(v_lbTk_962_);
lean_dec(v___x_956_);
lean_del_object(v___x_953_);
lean_dec(v_val_951_);
lean_dec(v_x_876_);
v___x_1028_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v_a_878_);
return v___x_1029_;
}
}
}
else
{
lean_object* v___x_1032_; 
lean_dec(v___x_1019_);
v___x_1032_ = lean_box(0);
v_comma_u2082Tk_x3f_1001_ = v___x_1032_;
v_sepParserArgs_x3f_1002_ = v___x_1032_;
v___y_1003_ = v_a_877_;
v___y_1004_ = v_a_878_;
goto v___jp_1000_;
}
v___jp_965_:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_Fmt_fmt(v_lbTk_962_, v___y_970_, v___y_971_);
if (lean_ptr_tag(v___x_972_) == 0)
{
lean_object* v_a_973_; lean_object* v_a_974_; lean_object* v___x_975_; 
v_a_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_a_973_);
v_a_974_ = lean_ctor_get(v___x_972_, 1);
lean_inc(v_a_974_);
lean_dec_ref_known(v___x_972_, 2);
v___x_975_ = l_Lean_Fmt_fmtArray___redArg(v_val_951_, v___y_970_, v_a_974_);
if (lean_ptr_tag(v___x_975_) == 0)
{
lean_object* v_a_976_; lean_object* v_a_977_; lean_object* v___x_978_; 
v_a_976_ = lean_ctor_get(v___x_975_, 0);
lean_inc(v_a_976_);
v_a_977_ = lean_ctor_get(v___x_975_, 1);
lean_inc(v_a_977_);
lean_dec_ref_known(v___x_975_, 2);
v___x_978_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_964_, v___y_970_, v_a_977_);
if (lean_ptr_tag(v___x_978_) == 0)
{
lean_object* v_a_979_; lean_object* v_a_980_; lean_object* v___x_981_; 
v_a_979_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_a_979_);
v_a_980_ = lean_ctor_get(v___x_978_, 1);
lean_inc(v_a_980_);
lean_dec_ref_known(v___x_978_, 2);
v___x_981_ = l_Lean_Fmt_fmt(v___x_956_, v___y_970_, v_a_980_);
if (lean_ptr_tag(v___x_981_) == 0)
{
lean_object* v_a_982_; lean_object* v_a_983_; lean_object* v___x_984_; 
v_a_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_a_982_);
v_a_983_ = lean_ctor_get(v___x_981_, 1);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_981_, 2);
v___x_984_ = l_Lean_Fmt_fmt_x3f(v___y_966_, v___y_970_, v_a_983_);
if (lean_ptr_tag(v___x_984_) == 0)
{
lean_object* v_a_985_; lean_object* v_a_986_; lean_object* v___x_987_; lean_object* v_rbTk_988_; 
v_a_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc(v_a_985_);
v_a_986_ = lean_ctor_get(v___x_984_, 1);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_984_, 2);
v___x_987_ = lean_unsigned_to_nat(6u);
v_rbTk_988_ = l_Lean_Syntax_getArg(v_x_876_, v___x_987_);
lean_dec(v_x_876_);
if (!lean_is_scalar(v___y_967_))
{
lean_object* v_val_990_; 
v_val_990_ = lean_ctor_get(v___y_967_, 0);
lean_inc(v_val_990_);
lean_dec_ref_known(v___y_967_, 1);
v___y_885_ = v_rbTk_988_;
v___y_886_ = v_comma_u2083Tk_x3f_968_;
v___y_887_ = v_a_973_;
v___y_888_ = v_allowTrailingSepTk_x3f_969_;
v___y_889_ = v_a_976_;
v___y_890_ = v_a_986_;
v___y_891_ = v_a_979_;
v___y_892_ = v___y_970_;
v___y_893_ = v_a_985_;
v___y_894_ = v_a_982_;
v___y_895_ = v_val_990_;
goto v___jp_884_;
}
else
{
lean_object* v___x_989_; 
v___x_989_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__4));
v___y_885_ = v_rbTk_988_;
v___y_886_ = v_comma_u2083Tk_x3f_968_;
v___y_887_ = v_a_973_;
v___y_888_ = v_allowTrailingSepTk_x3f_969_;
v___y_889_ = v_a_976_;
v___y_890_ = v_a_986_;
v___y_891_ = v_a_979_;
v___y_892_ = v___y_970_;
v___y_893_ = v_a_985_;
v___y_894_ = v_a_982_;
v___y_895_ = v___x_989_;
goto v___jp_884_;
}
}
else
{
lean_dec(v_a_982_);
lean_dec(v_a_979_);
lean_dec(v_a_976_);
lean_dec(v_a_973_);
lean_dec(v_allowTrailingSepTk_x3f_969_);
lean_dec(v_comma_u2083Tk_x3f_968_);
lean_dec(v___y_967_);
lean_dec(v_x_876_);
return v___x_984_;
}
}
else
{
lean_dec(v_a_979_);
lean_dec(v_a_976_);
lean_dec(v_a_973_);
lean_dec(v_allowTrailingSepTk_x3f_969_);
lean_dec(v_comma_u2083Tk_x3f_968_);
lean_dec(v___y_967_);
lean_dec(v___y_966_);
lean_dec(v_x_876_);
return v___x_981_;
}
}
else
{
lean_dec(v_a_976_);
lean_dec(v_a_973_);
lean_dec(v_allowTrailingSepTk_x3f_969_);
lean_dec(v_comma_u2083Tk_x3f_968_);
lean_dec(v___y_967_);
lean_dec(v___y_966_);
lean_dec(v___x_956_);
lean_dec(v_x_876_);
return v___x_978_;
}
}
else
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_999_; 
lean_dec(v_a_973_);
lean_dec(v_allowTrailingSepTk_x3f_969_);
lean_dec(v_comma_u2083Tk_x3f_968_);
lean_dec(v___y_967_);
lean_dec(v___y_966_);
lean_dec(v_comma_u2081Tk_964_);
lean_dec(v___x_956_);
lean_dec(v_x_876_);
v_a_991_ = lean_ctor_get(v___x_975_, 0);
v_a_992_ = lean_ctor_get(v___x_975_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v___x_975_);
if (v_isSharedCheck_999_ == 0)
{
v___x_994_ = v___x_975_;
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_inc(v_a_991_);
lean_dec(v___x_975_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
if (v_isShared_995_ == 0)
{
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_991_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_a_992_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
else
{
lean_dec(v_allowTrailingSepTk_x3f_969_);
lean_dec(v_comma_u2083Tk_x3f_968_);
lean_dec(v___y_967_);
lean_dec(v___y_966_);
lean_dec(v_comma_u2081Tk_964_);
lean_dec(v___x_956_);
lean_dec(v_val_951_);
lean_dec(v_x_876_);
return v___x_972_;
}
}
v___jp_1000_:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1005_ = lean_unsigned_to_nat(5u);
v___x_1006_ = l_Lean_Syntax_getArg(v_x_876_, v___x_1005_);
v___x_1007_ = l_Lean_Syntax_isNone(v___x_1006_);
if (v___x_1007_ == 0)
{
uint8_t v___x_1008_; 
lean_inc(v___x_1006_);
v___x_1008_ = l_Lean_Syntax_matchesNull(v___x_1006_, v___x_963_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
lean_dec(v___x_1006_);
lean_dec(v_sepParserArgs_x3f_1002_);
lean_dec(v_comma_u2082Tk_x3f_1001_);
lean_dec(v_comma_u2081Tk_964_);
lean_dec(v_lbTk_962_);
lean_dec(v___x_956_);
lean_del_object(v___x_953_);
lean_dec(v_val_951_);
lean_dec(v_x_876_);
v___x_1009_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___y_1004_);
return v___x_1010_;
}
else
{
lean_object* v_comma_u2083Tk_x3f_1011_; lean_object* v_allowTrailingSepTk_x3f_1012_; lean_object* v___x_1014_; 
v_comma_u2083Tk_x3f_1011_ = l_Lean_Syntax_getArg(v___x_1006_, v___x_961_);
v_allowTrailingSepTk_x3f_1012_ = l_Lean_Syntax_getArg(v___x_1006_, v___x_883_);
lean_dec(v___x_1006_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v_comma_u2083Tk_x3f_1011_);
v___x_1014_ = v___x_953_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_comma_u2083Tk_x3f_1011_);
v___x_1014_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1015_, 0, v_allowTrailingSepTk_x3f_1012_);
v___y_966_ = v_comma_u2082Tk_x3f_1001_;
v___y_967_ = v_sepParserArgs_x3f_1002_;
v_comma_u2083Tk_x3f_968_ = v___x_1014_;
v_allowTrailingSepTk_x3f_969_ = v___x_1015_;
v___y_970_ = v___y_1003_;
v___y_971_ = v___y_1004_;
goto v___jp_965_;
}
}
}
else
{
lean_object* v___x_1017_; 
lean_dec(v___x_1006_);
lean_del_object(v___x_953_);
v___x_1017_ = lean_box(0);
v___y_966_ = v_comma_u2082Tk_x3f_1001_;
v___y_967_ = v_sepParserArgs_x3f_1002_;
v_comma_u2083Tk_x3f_968_ = v___x_1017_;
v_allowTrailingSepTk_x3f_969_ = v___x_1017_;
v___y_970_ = v___y_1003_;
v___y_971_ = v___y_1004_;
goto v___jp_965_;
}
}
}
}
}
else
{
lean_object* v___x_949_; lean_object* v___x_950_; 
lean_dec(v_x_876_);
v___x_949_ = l_Lean_Fmt_Error_partialFormatter;
v___x_950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
lean_ctor_set(v___x_950_, 1, v_a_878_);
return v___x_950_;
}
v___jp_884_:
{
lean_object* v___x_896_; 
v___x_896_ = l_Lean_Fmt_fmtArray___redArg(v___y_895_, v___y_892_, v___y_890_);
if (lean_ptr_tag(v___x_896_) == 0)
{
lean_object* v_a_897_; lean_object* v_a_898_; lean_object* v___x_899_; 
v_a_897_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_a_897_);
v_a_898_ = lean_ctor_get(v___x_896_, 1);
lean_inc(v_a_898_);
lean_dec_ref_known(v___x_896_, 2);
v___x_899_ = l_Lean_Fmt_fmt_x3f(v___y_886_, v___y_892_, v_a_898_);
if (lean_ptr_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v_a_901_; lean_object* v___x_902_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
v_a_901_ = lean_ctor_get(v___x_899_, 1);
lean_inc(v_a_901_);
lean_dec_ref_known(v___x_899_, 2);
v___x_902_ = l_Lean_Fmt_fmt_x3f(v___y_888_, v___y_892_, v_a_901_);
if (lean_ptr_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; lean_object* v_a_904_; lean_object* v___x_905_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_903_);
v_a_904_ = lean_ctor_get(v___x_902_, 1);
lean_inc(v_a_904_);
lean_dec_ref_known(v___x_902_, 2);
v___x_905_ = l_Lean_Fmt_fmt(v___y_885_, v___y_892_, v_a_904_);
if (lean_ptr_tag(v___x_905_) == 0)
{
lean_object* v_a_906_; lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_934_; 
v_a_906_ = lean_ctor_get(v___x_905_, 0);
v_a_907_ = lean_ctor_get(v___x_905_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v___x_905_);
if (v_isSharedCheck_934_ == 0)
{
v___x_909_ = v___x_905_;
v_isShared_910_ = v_isSharedCheck_934_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_inc(v_a_906_);
lean_dec(v___x_905_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_934_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_911_, 0, v___y_889_);
v___x_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_912_, 0, v___y_891_);
v___x_913_ = lean_mk_empty_array_with_capacity(v___x_883_);
lean_inc_ref(v___x_913_);
v___x_914_ = lean_array_push(v___x_913_, v___y_894_);
v___x_915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
v___x_916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_916_, 0, v___y_893_);
v___x_917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_917_, 0, v_a_897_);
v___x_918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_918_, 0, v_a_900_);
v___x_919_ = lean_array_push(v___x_913_, v_a_903_);
v___x_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
v___x_921_ = lean_unsigned_to_nat(7u);
v___x_922_ = lean_mk_empty_array_with_capacity(v___x_921_);
v___x_923_ = lean_array_push(v___x_922_, v___x_911_);
v___x_924_ = lean_array_push(v___x_923_, v___x_912_);
v___x_925_ = lean_array_push(v___x_924_, v___x_915_);
v___x_926_ = lean_array_push(v___x_925_, v___x_916_);
v___x_927_ = lean_array_push(v___x_926_, v___x_917_);
v___x_928_ = lean_array_push(v___x_927_, v___x_918_);
v___x_929_ = lean_array_push(v___x_928_, v___x_920_);
v___x_930_ = l_Lean_Fmt_Layouts_metaApplication(v___y_887_, v___x_929_, v_a_906_);
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 0, v___x_930_);
v___x_932_ = v___x_909_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_a_907_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
else
{
lean_dec(v_a_903_);
lean_dec(v_a_900_);
lean_dec(v_a_897_);
lean_dec_ref(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v___y_889_);
lean_dec_ref(v___y_887_);
return v___x_905_;
}
}
else
{
lean_dec(v_a_900_);
lean_dec(v_a_897_);
lean_dec_ref(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v___y_889_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_885_);
return v___x_902_;
}
}
else
{
lean_dec(v_a_897_);
lean_dec_ref(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v___y_889_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_885_);
return v___x_899_;
}
}
else
{
lean_object* v_a_935_; lean_object* v_a_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_943_; 
lean_dec_ref(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v___y_889_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec(v___y_885_);
v_a_935_ = lean_ctor_get(v___x_896_, 0);
v_a_936_ = lean_ctor_get(v___x_896_, 1);
v_isSharedCheck_943_ = !lean_is_exclusive(v___x_896_);
if (v_isSharedCheck_943_ == 0)
{
v___x_938_ = v___x_896_;
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_a_936_);
lean_inc(v_a_935_);
lean_dec(v___x_896_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_941_; 
if (v_isShared_939_ == 0)
{
v___x_941_ = v___x_938_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_a_935_);
lean_ctor_set(v_reuseFailAlloc_942_, 1, v_a_936_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxSepBy1___boxed(lean_object* v_x_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_Lean_Fmt_fmtSyntaxSepBy1(v_x_1034_, v_a_1035_, v_a_1036_);
lean_dec_ref(v_a_1035_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1(){
_start:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1044_ = l_Lean_Fmt_fmtAttribute;
v___x_1045_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy1___closed__1));
v___x_1046_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___closed__1));
v___x_1047_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxSepBy1___boxed), 3, 0);
v___x_1048_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1044_, v___x_1045_, v___x_1046_, v___x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1___boxed(lean_object* v_a_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1();
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom(lean_object* v_x_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAtom___closed__1));
lean_inc(v_x_1057_);
v___x_1061_ = l_Lean_Syntax_isOfKind(v_x_1057_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec(v_x_1057_);
v___x_1062_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v_a_1059_);
return v___x_1063_;
}
else
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; 
v___x_1064_ = lean_unsigned_to_nat(0u);
v___x_1065_ = l_Lean_Syntax_getArg(v_x_1057_, v___x_1064_);
lean_dec(v_x_1057_);
v___x_1066_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1065_);
v___x_1067_ = l_Lean_Syntax_isOfKind(v___x_1065_, v___x_1066_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
lean_dec(v___x_1065_);
v___x_1068_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1068_);
lean_ctor_set(v___x_1069_, 1, v_a_1059_);
return v___x_1069_;
}
else
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_Fmt_fmt(v___x_1065_, v_a_1058_, v_a_1059_);
return v___x_1070_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAtom___boxed(lean_object* v_x_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_Fmt_fmtSyntaxAtom(v_x_1071_, v_a_1072_, v_a_1073_);
lean_dec_ref(v_a_1072_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1(){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1081_ = l_Lean_Fmt_fmtAttribute;
v___x_1082_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAtom___closed__1));
v___x_1083_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___closed__1));
v___x_1084_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxAtom___boxed), 3, 0);
v___x_1085_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1081_, v___x_1082_, v___x_1083_, v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1___boxed(lean_object* v_a_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1();
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved(lean_object* v_x_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1097_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxNonReserved___closed__1));
lean_inc(v_x_1094_);
v___x_1098_ = l_Lean_Syntax_isOfKind(v_x_1094_, v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
lean_dec(v_x_1094_);
v___x_1099_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
lean_ctor_set(v___x_1100_, 1, v_a_1096_);
return v___x_1100_;
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1101_ = lean_unsigned_to_nat(1u);
v___x_1102_ = l_Lean_Syntax_getArg(v_x_1094_, v___x_1101_);
v___x_1103_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1102_);
v___x_1104_ = l_Lean_Syntax_isOfKind(v___x_1102_, v___x_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec(v___x_1102_);
lean_dec(v_x_1094_);
v___x_1105_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v_a_1096_);
return v___x_1106_;
}
else
{
lean_object* v___x_1107_; lean_object* v_ampTk_1108_; lean_object* v___x_1109_; 
v___x_1107_ = lean_unsigned_to_nat(0u);
v_ampTk_1108_ = l_Lean_Syntax_getArg(v_x_1094_, v___x_1107_);
lean_dec(v_x_1094_);
v___x_1109_ = l_Lean_Fmt_fmt(v_ampTk_1108_, v_a_1095_, v_a_1096_);
if (lean_ptr_tag(v___x_1109_) == 0)
{
lean_object* v_a_1110_; lean_object* v_a_1111_; lean_object* v___x_1112_; 
v_a_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc(v_a_1110_);
v_a_1111_ = lean_ctor_get(v___x_1109_, 1);
lean_inc(v_a_1111_);
lean_dec_ref_known(v___x_1109_, 2);
v___x_1112_ = l_Lean_Fmt_fmt(v___x_1102_, v_a_1095_, v_a_1111_);
if (lean_ptr_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1126_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
v_a_1114_ = lean_ctor_get(v___x_1112_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1116_ = v___x_1112_;
v_isShared_1117_ = v_isSharedCheck_1126_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_inc(v_a_1113_);
lean_dec(v___x_1112_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1126_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1124_; 
v___x_1118_ = lean_unsigned_to_nat(2u);
v___x_1119_ = lean_mk_empty_array_with_capacity(v___x_1118_);
v___x_1120_ = lean_array_push(v___x_1119_, v_a_1110_);
v___x_1121_ = lean_array_push(v___x_1120_, v_a_1113_);
v___x_1122_ = l_Lean_Fmt_Layouts_atomic(v___x_1121_);
lean_dec_ref(v___x_1121_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v___x_1122_);
v___x_1124_ = v___x_1116_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1122_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_a_1114_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
else
{
lean_dec(v_a_1110_);
return v___x_1112_;
}
}
else
{
lean_dec(v___x_1102_);
return v___x_1109_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxNonReserved___boxed(lean_object* v_x_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l_Lean_Fmt_fmtSyntaxNonReserved(v_x_1127_, v_a_1128_, v_a_1129_);
lean_dec_ref(v_a_1128_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1(){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1137_ = l_Lean_Fmt_fmtAttribute;
v___x_1138_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxNonReserved___closed__1));
v___x_1139_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___closed__1));
v___x_1140_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxNonReserved___boxed), 3, 0);
v___x_1141_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1137_, v___x_1138_, v___x_1139_, v___x_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1___boxed(lean_object* v_a_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1();
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom(lean_object* v_x_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_){
_start:
{
lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1153_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1));
lean_inc(v_x_1150_);
v___x_1154_ = l_Lean_Syntax_isOfKind(v_x_1150_, v___x_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
lean_dec(v_x_1150_);
v___x_1155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v_a_1152_);
return v___x_1156_;
}
else
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v___x_1160_; 
v___x_1157_ = lean_unsigned_to_nat(1u);
v___x_1158_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1157_);
v___x_1159_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxSepBy___closed__3));
lean_inc(v___x_1158_);
v___x_1160_ = l_Lean_Syntax_isOfKind(v___x_1158_, v___x_1159_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
lean_dec(v___x_1158_);
lean_dec(v_x_1150_);
v___x_1161_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1161_);
lean_ctor_set(v___x_1162_, 1, v_a_1152_);
return v___x_1162_;
}
else
{
lean_object* v___x_1163_; lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1163_ = lean_unsigned_to_nat(3u);
v___x_1164_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1163_);
lean_inc(v___x_1164_);
v___x_1165_ = l_Lean_Syntax_isOfKind(v___x_1164_, v___x_1159_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
lean_dec(v___x_1164_);
lean_dec(v___x_1158_);
lean_dec(v_x_1150_);
v___x_1166_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v_a_1152_);
return v___x_1167_;
}
else
{
lean_object* v___x_1168_; lean_object* v_lbTk_1169_; lean_object* v___x_1170_; lean_object* v_comma_u2081Tk_1171_; lean_object* v_comma_u2082Tk_x3f_1173_; lean_object* v_preserveForPPTk_x3f_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v___x_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1168_ = lean_unsigned_to_nat(0u);
v_lbTk_1169_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1168_);
v___x_1170_ = lean_unsigned_to_nat(2u);
v_comma_u2081Tk_1171_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1170_);
v___x_1223_ = lean_unsigned_to_nat(4u);
v___x_1224_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1223_);
v___x_1225_ = l_Lean_Syntax_isNone(v___x_1224_);
if (v___x_1225_ == 0)
{
uint8_t v___x_1226_; 
lean_inc(v___x_1224_);
v___x_1226_ = l_Lean_Syntax_matchesNull(v___x_1224_, v___x_1170_);
if (v___x_1226_ == 0)
{
lean_object* v___x_1227_; lean_object* v___x_1228_; 
lean_dec(v___x_1224_);
lean_dec(v_comma_u2081Tk_1171_);
lean_dec(v_lbTk_1169_);
lean_dec(v___x_1164_);
lean_dec(v___x_1158_);
lean_dec(v_x_1150_);
v___x_1227_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1227_);
lean_ctor_set(v___x_1228_, 1, v_a_1152_);
return v___x_1228_;
}
else
{
lean_object* v_comma_u2082Tk_x3f_1229_; lean_object* v_preserveForPPTk_x3f_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v_comma_u2082Tk_x3f_1229_ = l_Lean_Syntax_getArg(v___x_1224_, v___x_1168_);
v_preserveForPPTk_x3f_1230_ = l_Lean_Syntax_getArg(v___x_1224_, v___x_1157_);
lean_dec(v___x_1224_);
v___x_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1231_, 0, v_comma_u2082Tk_x3f_1229_);
v___x_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_preserveForPPTk_x3f_1230_);
v_comma_u2082Tk_x3f_1173_ = v___x_1231_;
v_preserveForPPTk_x3f_1174_ = v___x_1232_;
v___y_1175_ = v_a_1151_;
v___y_1176_ = v_a_1152_;
goto v___jp_1172_;
}
}
else
{
lean_object* v___x_1233_; 
lean_dec(v___x_1224_);
v___x_1233_ = lean_box(0);
v_comma_u2082Tk_x3f_1173_ = v___x_1233_;
v_preserveForPPTk_x3f_1174_ = v___x_1233_;
v___y_1175_ = v_a_1151_;
v___y_1176_ = v_a_1152_;
goto v___jp_1172_;
}
v___jp_1172_:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Lean_Fmt_fmt(v_lbTk_1169_, v___y_1175_, v___y_1176_);
if (lean_ptr_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v_a_1179_; lean_object* v___x_1180_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
lean_inc(v_a_1178_);
v_a_1179_ = lean_ctor_get(v___x_1177_, 1);
lean_inc(v_a_1179_);
lean_dec_ref_known(v___x_1177_, 2);
v___x_1180_ = l_Lean_Fmt_fmt(v___x_1158_, v___y_1175_, v_a_1179_);
if (lean_ptr_tag(v___x_1180_) == 0)
{
lean_object* v_a_1181_; lean_object* v_a_1182_; lean_object* v___x_1183_; 
v_a_1181_ = lean_ctor_get(v___x_1180_, 0);
lean_inc(v_a_1181_);
v_a_1182_ = lean_ctor_get(v___x_1180_, 1);
lean_inc(v_a_1182_);
lean_dec_ref_known(v___x_1180_, 2);
v___x_1183_ = l_Lean_Fmt_fmt(v_comma_u2081Tk_1171_, v___y_1175_, v_a_1182_);
if (lean_ptr_tag(v___x_1183_) == 0)
{
lean_object* v_a_1184_; lean_object* v_a_1185_; lean_object* v___x_1186_; 
v_a_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc(v_a_1184_);
v_a_1185_ = lean_ctor_get(v___x_1183_, 1);
lean_inc(v_a_1185_);
lean_dec_ref_known(v___x_1183_, 2);
v___x_1186_ = l_Lean_Fmt_fmt(v___x_1164_, v___y_1175_, v_a_1185_);
if (lean_ptr_tag(v___x_1186_) == 0)
{
lean_object* v_a_1187_; lean_object* v_a_1188_; lean_object* v___x_1189_; 
v_a_1187_ = lean_ctor_get(v___x_1186_, 0);
lean_inc(v_a_1187_);
v_a_1188_ = lean_ctor_get(v___x_1186_, 1);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1186_, 2);
v___x_1189_ = l_Lean_Fmt_fmt_x3f(v_comma_u2082Tk_x3f_1173_, v___y_1175_, v_a_1188_);
if (lean_ptr_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v_a_1191_; lean_object* v___x_1192_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_a_1190_);
v_a_1191_ = lean_ctor_get(v___x_1189_, 1);
lean_inc(v_a_1191_);
lean_dec_ref_known(v___x_1189_, 2);
v___x_1192_ = l_Lean_Fmt_fmt_x3f(v_preserveForPPTk_x3f_1174_, v___y_1175_, v_a_1191_);
if (lean_ptr_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v_a_1194_; lean_object* v___x_1195_; lean_object* v_rbTk_1196_; lean_object* v___x_1197_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
lean_inc(v_a_1193_);
v_a_1194_ = lean_ctor_get(v___x_1192_, 1);
lean_inc(v_a_1194_);
lean_dec_ref_known(v___x_1192_, 2);
v___x_1195_ = lean_unsigned_to_nat(5u);
v_rbTk_1196_ = l_Lean_Syntax_getArg(v_x_1150_, v___x_1195_);
lean_dec(v_x_1150_);
v___x_1197_ = l_Lean_Fmt_fmt(v_rbTk_1196_, v___y_1175_, v_a_1194_);
if (lean_ptr_tag(v___x_1197_) == 0)
{
lean_object* v_a_1198_; lean_object* v_a_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1222_; 
v_a_1198_ = lean_ctor_get(v___x_1197_, 0);
v_a_1199_ = lean_ctor_get(v___x_1197_, 1);
v_isSharedCheck_1222_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1201_ = v___x_1197_;
v_isShared_1202_ = v_isSharedCheck_1222_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_a_1199_);
lean_inc(v_a_1198_);
lean_dec(v___x_1197_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1222_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1220_; 
v___x_1203_ = lean_mk_empty_array_with_capacity(v___x_1157_);
lean_inc_ref_n(v___x_1203_, 2);
v___x_1204_ = lean_array_push(v___x_1203_, v_a_1181_);
v___x_1205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
v___x_1206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1206_, 0, v_a_1184_);
v___x_1207_ = lean_array_push(v___x_1203_, v_a_1187_);
v___x_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
v___x_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1209_, 0, v_a_1190_);
v___x_1210_ = lean_array_push(v___x_1203_, v_a_1193_);
v___x_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
v___x_1212_ = lean_mk_empty_array_with_capacity(v___x_1195_);
v___x_1213_ = lean_array_push(v___x_1212_, v___x_1205_);
v___x_1214_ = lean_array_push(v___x_1213_, v___x_1206_);
v___x_1215_ = lean_array_push(v___x_1214_, v___x_1208_);
v___x_1216_ = lean_array_push(v___x_1215_, v___x_1209_);
v___x_1217_ = lean_array_push(v___x_1216_, v___x_1211_);
v___x_1218_ = l_Lean_Fmt_Layouts_metaApplication(v_a_1178_, v___x_1217_, v_a_1198_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 0, v___x_1218_);
v___x_1220_ = v___x_1201_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_a_1199_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
else
{
lean_dec(v_a_1193_);
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_a_1184_);
lean_dec(v_a_1181_);
lean_dec(v_a_1178_);
return v___x_1197_;
}
}
else
{
lean_dec(v_a_1190_);
lean_dec(v_a_1187_);
lean_dec(v_a_1184_);
lean_dec(v_a_1181_);
lean_dec(v_a_1178_);
lean_dec(v_x_1150_);
return v___x_1192_;
}
}
else
{
lean_dec(v_a_1187_);
lean_dec(v_a_1184_);
lean_dec(v_a_1181_);
lean_dec(v_a_1178_);
lean_dec(v_preserveForPPTk_x3f_1174_);
lean_dec(v_x_1150_);
return v___x_1189_;
}
}
else
{
lean_dec(v_a_1184_);
lean_dec(v_a_1181_);
lean_dec(v_a_1178_);
lean_dec(v_preserveForPPTk_x3f_1174_);
lean_dec(v_comma_u2082Tk_x3f_1173_);
lean_dec(v_x_1150_);
return v___x_1186_;
}
}
else
{
lean_dec(v_a_1181_);
lean_dec(v_a_1178_);
lean_dec(v_preserveForPPTk_x3f_1174_);
lean_dec(v_comma_u2082Tk_x3f_1173_);
lean_dec(v___x_1164_);
lean_dec(v_x_1150_);
return v___x_1183_;
}
}
else
{
lean_dec(v_a_1178_);
lean_dec(v_preserveForPPTk_x3f_1174_);
lean_dec(v_comma_u2082Tk_x3f_1173_);
lean_dec(v_comma_u2081Tk_1171_);
lean_dec(v___x_1164_);
lean_dec(v_x_1150_);
return v___x_1180_;
}
}
else
{
lean_dec(v_preserveForPPTk_x3f_1174_);
lean_dec(v_comma_u2082Tk_x3f_1173_);
lean_dec(v_comma_u2081Tk_1171_);
lean_dec(v___x_1164_);
lean_dec(v___x_1158_);
lean_dec(v_x_1150_);
return v___x_1177_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxUnicodeAtom___boxed(lean_object* v_x_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_Lean_Fmt_fmtSyntaxUnicodeAtom(v_x_1234_, v_a_1235_, v_a_1236_);
lean_dec_ref(v_a_1235_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1(){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1244_ = l_Lean_Fmt_fmtAttribute;
v___x_1245_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___closed__1));
v___x_1246_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___closed__1));
v___x_1247_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxUnicodeAtom___boxed), 3, 0);
v___x_1248_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1244_, v___x_1245_, v___x_1246_, v___x_1247_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1___boxed(lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1();
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName(lean_object* v_x_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1261_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_x_1258_);
v___x_1262_ = l_Lean_Syntax_isOfKind(v_x_1258_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v___x_1264_; 
lean_dec(v_x_1258_);
v___x_1263_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
lean_ctor_set(v___x_1264_, 1, v_a_1260_);
return v___x_1264_;
}
else
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1265_ = lean_unsigned_to_nat(3u);
v___x_1266_ = l_Lean_Syntax_getArg(v_x_1258_, v___x_1265_);
v___x_1267_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_1266_);
v___x_1268_ = l_Lean_Syntax_isOfKind(v___x_1266_, v___x_1267_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
lean_dec(v___x_1266_);
lean_dec(v_x_1258_);
v___x_1269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1269_);
lean_ctor_set(v___x_1270_, 1, v_a_1260_);
return v___x_1270_;
}
else
{
lean_object* v___x_1271_; lean_object* v_lbTk_1272_; lean_object* v___x_1273_; lean_object* v_nameTk_1274_; lean_object* v___x_1275_; lean_object* v_colonEqTk_1276_; lean_object* v___x_1277_; lean_object* v_rbTk_1278_; lean_object* v___x_1279_; 
v___x_1271_ = lean_unsigned_to_nat(0u);
v_lbTk_1272_ = l_Lean_Syntax_getArg(v_x_1258_, v___x_1271_);
v___x_1273_ = lean_unsigned_to_nat(1u);
v_nameTk_1274_ = l_Lean_Syntax_getArg(v_x_1258_, v___x_1273_);
v___x_1275_ = lean_unsigned_to_nat(2u);
v_colonEqTk_1276_ = l_Lean_Syntax_getArg(v_x_1258_, v___x_1275_);
v___x_1277_ = lean_unsigned_to_nat(4u);
v_rbTk_1278_ = l_Lean_Syntax_getArg(v_x_1258_, v___x_1277_);
lean_dec(v_x_1258_);
v___x_1279_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_1272_, v_nameTk_1274_, v_colonEqTk_1276_, v___x_1266_, v_rbTk_1278_, v_a_1259_, v_a_1260_);
return v___x_1279_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNamedName___boxed(lean_object* v_x_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Lean_Fmt_fmtNamedName(v_x_1280_, v_a_1281_, v_a_1282_);
lean_dec_ref(v_a_1281_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1(){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1290_ = l_Lean_Fmt_fmtAttribute;
v___x_1291_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
v___x_1292_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___closed__1));
v___x_1293_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNamedName___boxed), 3, 0);
v___x_1294_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1290_, v___x_1291_, v___x_1292_, v___x_1293_);
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1___boxed(lean_object* v_a_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1();
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec(lean_object* v_x_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___x_1323_; uint8_t v___x_1324_; 
v___x_1323_ = ((lean_object*)(l_Lean_Fmt_fmtIdentPrec___closed__1));
lean_inc(v_x_1303_);
v___x_1324_ = l_Lean_Syntax_isOfKind(v_x_1303_, v___x_1323_);
if (v___x_1324_ == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
lean_dec(v_x_1303_);
v___x_1325_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
lean_ctor_set(v___x_1326_, 1, v_a_1305_);
return v___x_1326_;
}
else
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v_prec_x3f_1330_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = l_Lean_Syntax_getArg(v_x_1303_, v___x_1327_);
v___x_1347_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_1328_);
v___x_1348_ = l_Lean_Syntax_isOfKind(v___x_1328_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_dec(v___x_1328_);
lean_dec(v_x_1303_);
v___x_1349_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
lean_ctor_set(v___x_1350_, 1, v_a_1305_);
return v___x_1350_;
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1352_; uint8_t v___x_1353_; 
v___x_1351_ = lean_unsigned_to_nat(1u);
v___x_1352_ = l_Lean_Syntax_getArg(v_x_1303_, v___x_1351_);
lean_dec(v_x_1303_);
v___x_1353_ = l_Lean_Syntax_isNone(v___x_1352_);
if (v___x_1353_ == 0)
{
uint8_t v___x_1354_; 
lean_inc(v___x_1352_);
v___x_1354_ = l_Lean_Syntax_matchesNull(v___x_1352_, v___x_1351_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
lean_dec(v___x_1352_);
lean_dec(v___x_1328_);
v___x_1355_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1355_);
lean_ctor_set(v___x_1356_, 1, v_a_1305_);
return v___x_1356_;
}
else
{
lean_object* v_prec_x3f_1357_; lean_object* v___x_1358_; uint8_t v___x_1359_; 
v_prec_x3f_1357_ = l_Lean_Syntax_getArg(v___x_1352_, v___x_1327_);
lean_dec(v___x_1352_);
v___x_1358_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_1357_);
v___x_1359_ = l_Lean_Syntax_isOfKind(v_prec_x3f_1357_, v___x_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
lean_dec(v_prec_x3f_1357_);
lean_dec(v___x_1328_);
v___x_1360_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v_a_1305_);
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; 
v___x_1362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1362_, 0, v_prec_x3f_1357_);
v_prec_x3f_1330_ = v___x_1362_;
v___y_1331_ = v_a_1304_;
v___y_1332_ = v_a_1305_;
goto v___jp_1329_;
}
}
}
else
{
lean_object* v___x_1363_; 
lean_dec(v___x_1352_);
v___x_1363_ = lean_box(0);
v_prec_x3f_1330_ = v___x_1363_;
v___y_1331_ = v_a_1304_;
v___y_1332_ = v_a_1305_;
goto v___jp_1329_;
}
}
v___jp_1329_:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_Lean_Fmt_fmt(v___x_1328_, v___y_1331_, v___y_1332_);
if (lean_ptr_tag(v___x_1333_) == 0)
{
if (!lean_is_scalar(v_prec_x3f_1330_))
{
lean_object* v_a_1337_; lean_object* v_a_1338_; lean_object* v_val_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1346_; 
v_a_1337_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1337_);
v_a_1338_ = lean_ctor_get(v___x_1333_, 1);
lean_inc(v_a_1338_);
lean_dec_ref_known(v___x_1333_, 2);
v_val_1339_ = lean_ctor_get(v_prec_x3f_1330_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_prec_x3f_1330_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1341_ = v_prec_x3f_1330_;
v_isShared_1342_ = v_isSharedCheck_1346_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_val_1339_);
lean_dec(v_prec_x3f_1330_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1346_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
lean_object* v___x_1344_; 
if (v_isShared_1342_ == 0)
{
v___x_1344_ = v___x_1341_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_val_1339_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
v___y_1307_ = v_a_1338_;
v___y_1308_ = v_a_1337_;
v___y_1309_ = v___y_1331_;
v___y_1310_ = v___x_1344_;
goto v___jp_1306_;
}
}
}
else
{
lean_object* v_a_1334_; lean_object* v_a_1335_; lean_object* v___x_1336_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1334_);
v_a_1335_ = lean_ctor_get(v___x_1333_, 1);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1333_, 2);
v___x_1336_ = lean_box(0);
v___y_1307_ = v_a_1335_;
v___y_1308_ = v_a_1334_;
v___y_1309_ = v___y_1331_;
v___y_1310_ = v___x_1336_;
goto v___jp_1306_;
}
}
else
{
lean_dec(v_prec_x3f_1330_);
return v___x_1333_;
}
}
}
v___jp_1306_:
{
lean_object* v___x_1311_; 
v___x_1311_ = l_Lean_Fmt_fmt_x3f(v___y_1310_, v___y_1309_, v___y_1307_);
if (lean_ptr_tag(v___x_1311_) == 0)
{
lean_object* v_a_1312_; lean_object* v_a_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1322_; 
v_a_1312_ = lean_ctor_get(v___x_1311_, 0);
v_a_1313_ = lean_ctor_get(v___x_1311_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1315_ = v___x_1311_;
v_isShared_1316_ = v_isSharedCheck_1322_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_a_1313_);
lean_inc(v_a_1312_);
lean_dec(v___x_1311_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1322_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
uint8_t v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1320_; 
v___x_1317_ = 0;
v___x_1318_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_1308_, v_a_1312_, v___x_1317_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 0, v___x_1318_);
v___x_1320_ = v___x_1315_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_a_1313_);
v___x_1320_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
return v___x_1320_;
}
}
}
else
{
lean_dec_ref(v___y_1308_);
return v___x_1311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIdentPrec___boxed(lean_object* v_x_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Lean_Fmt_fmtIdentPrec(v_x_1364_, v_a_1365_, v_a_1366_);
lean_dec_ref(v_a_1365_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1(){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1374_ = l_Lean_Fmt_fmtAttribute;
v___x_1375_ = ((lean_object*)(l_Lean_Fmt_fmtIdentPrec___closed__1));
v___x_1376_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___closed__1));
v___x_1377_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIdentPrec___boxed), 3, 0);
v___x_1378_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1374_, v___x_1375_, v___x_1376_, v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1___boxed(lean_object* v_a_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1();
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix(lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v___x_1384_; 
v___x_1384_ = l_Lean_Fmt_fmtAtomic(v_a_1381_, v_a_1382_, v_a_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefix___boxed(lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_Lean_Fmt_fmtPrefix(v_a_1385_, v_a_1386_, v_a_1387_);
lean_dec_ref(v_a_1386_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1(){
_start:
{
lean_object* v___f_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___f_1402_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1403_ = l_Lean_Fmt_fmtAttribute;
v___x_1404_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__2));
v___x_1405_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__4));
v___x_1406_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1403_, v___x_1404_, v___x_1405_, v___f_1402_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___boxed(lean_object* v_a_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1();
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix(lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_Fmt_fmtAtomic(v_a_1409_, v_a_1410_, v_a_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfix___boxed(lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_Lean_Fmt_fmtInfix(v_a_1413_, v_a_1414_, v_a_1415_);
lean_dec_ref(v_a_1414_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1(){
_start:
{
lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___f_1429_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1430_ = l_Lean_Fmt_fmtAttribute;
v___x_1431_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__1));
v___x_1432_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___closed__3));
v___x_1433_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1430_, v___x_1431_, v___x_1432_, v___f_1429_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1___boxed(lean_object* v_a_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1();
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl(lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l_Lean_Fmt_fmtAtomic(v_a_1436_, v_a_1437_, v_a_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixl___boxed(lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_Fmt_fmtInfixl(v_a_1440_, v_a_1441_, v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1(){
_start:
{
lean_object* v___f_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___f_1456_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1457_ = l_Lean_Fmt_fmtAttribute;
v___x_1458_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__1));
v___x_1459_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___closed__3));
v___x_1460_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1457_, v___x_1458_, v___x_1459_, v___f_1456_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1___boxed(lean_object* v_a_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1();
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr(lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
lean_object* v___x_1466_; 
v___x_1466_ = l_Lean_Fmt_fmtAtomic(v_a_1463_, v_a_1464_, v_a_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixr___boxed(lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_){
_start:
{
lean_object* v_res_1470_; 
v_res_1470_ = l_Lean_Fmt_fmtInfixr(v_a_1467_, v_a_1468_, v_a_1469_);
lean_dec_ref(v_a_1468_);
return v_res_1470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1(){
_start:
{
lean_object* v___f_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___f_1483_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1484_ = l_Lean_Fmt_fmtAttribute;
v___x_1485_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__1));
v___x_1486_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___closed__3));
v___x_1487_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1484_, v___x_1485_, v___x_1486_, v___f_1483_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1___boxed(lean_object* v_a_1488_){
_start:
{
lean_object* v_res_1489_; 
v_res_1489_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1();
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix(lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Lean_Fmt_fmtAtomic(v_a_1490_, v_a_1491_, v_a_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfix___boxed(lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_Lean_Fmt_fmtPostfix(v_a_1494_, v_a_1495_, v_a_1496_);
lean_dec_ref(v_a_1495_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1(){
_start:
{
lean_object* v___f_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___f_1510_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_1511_ = l_Lean_Fmt_fmtAttribute;
v___x_1512_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__1));
v___x_1513_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___closed__3));
v___x_1514_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1511_, v___x_1512_, v___x_1513_, v___f_1510_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1___boxed(lean_object* v_a_1515_){
_start:
{
lean_object* v_res_1516_; 
v_res_1516_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1();
return v_res_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix(lean_object* v_x_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_){
_start:
{
lean_object* v___x_1551_; uint8_t v___x_1552_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1586_; lean_object* v___y_1587_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1590_; lean_object* v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v_namedPrio_x3f_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; 
v___x_1551_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__1));
lean_inc(v_x_1548_);
v___x_1552_ = l_Lean_Syntax_isOfKind(v_x_1548_, v___x_1551_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
lean_dec(v_x_1548_);
v___x_1641_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
lean_ctor_set(v___x_1642_, 1, v_a_1550_);
return v___x_1642_;
}
else
{
lean_object* v___x_1643_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v_namedName_x3f_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v_attributes_x3f_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v_docComment_x3f_1702_; lean_object* v___y_1703_; lean_object* v___y_1704_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1718_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1643_);
v___x_1719_ = l_Lean_Syntax_isNone(v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1718_);
v___x_1721_ = l_Lean_Syntax_matchesNull(v___x_1718_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
lean_dec(v___x_1718_);
lean_dec(v_x_1548_);
v___x_1722_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
lean_ctor_set(v___x_1723_, 1, v_a_1550_);
return v___x_1723_;
}
else
{
lean_object* v_docComment_x3f_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v_docComment_x3f_1724_ = l_Lean_Syntax_getArg(v___x_1718_, v___x_1643_);
lean_dec(v___x_1718_);
v___x_1725_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_1724_);
v___x_1726_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_dec(v_docComment_x3f_1724_);
lean_dec(v_x_1548_);
v___x_1727_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
lean_ctor_set(v___x_1728_, 1, v_a_1550_);
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v_docComment_x3f_1724_);
v_docComment_x3f_1702_ = v___x_1729_;
v___y_1703_ = v_a_1549_;
v___y_1704_ = v_a_1550_;
goto v___jp_1701_;
}
}
}
else
{
lean_object* v___x_1730_; 
lean_dec(v___x_1718_);
v___x_1730_ = lean_box(0);
v_docComment_x3f_1702_ = v___x_1730_;
v___y_1703_ = v_a_1549_;
v___y_1704_ = v_a_1550_;
goto v___jp_1701_;
}
v___jp_1644_:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1655_ = lean_unsigned_to_nat(6u);
v___x_1656_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1655_);
v___x_1657_ = l_Lean_Syntax_isNone(v___x_1656_);
if (v___x_1657_ == 0)
{
uint8_t v___x_1658_; 
lean_inc(v___x_1656_);
v___x_1658_ = l_Lean_Syntax_matchesNull(v___x_1656_, v___y_1649_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
lean_dec(v___x_1656_);
lean_dec(v_namedName_x3f_1652_);
lean_dec(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec(v_x_1548_);
v___x_1659_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1659_);
lean_ctor_set(v___x_1660_, 1, v___y_1654_);
return v___x_1660_;
}
else
{
lean_object* v_namedPrio_x3f_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; 
v_namedPrio_x3f_1661_ = l_Lean_Syntax_getArg(v___x_1656_, v___x_1643_);
lean_dec(v___x_1656_);
v___x_1662_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_1661_);
v___x_1663_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_1661_, v___x_1662_);
if (v___x_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___x_1665_; 
lean_dec(v_namedPrio_x3f_1661_);
lean_dec(v_namedName_x3f_1652_);
lean_dec(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec(v_x_1548_);
v___x_1664_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1664_);
lean_ctor_set(v___x_1665_, 1, v___y_1654_);
return v___x_1665_;
}
else
{
lean_object* v___x_1666_; 
v___x_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1666_, 0, v_namedPrio_x3f_1661_);
v___y_1615_ = v___y_1645_;
v___y_1616_ = v___y_1647_;
v___y_1617_ = v___y_1646_;
v___y_1618_ = v_namedName_x3f_1652_;
v___y_1619_ = v___y_1648_;
v___y_1620_ = v___y_1649_;
v___y_1621_ = v___y_1650_;
v___y_1622_ = v___y_1651_;
v_namedPrio_x3f_1623_ = v___x_1666_;
v___y_1624_ = v___y_1653_;
v___y_1625_ = v___y_1654_;
goto v___jp_1614_;
}
}
}
else
{
lean_object* v___x_1667_; 
lean_dec(v___x_1656_);
v___x_1667_ = lean_box(0);
v___y_1615_ = v___y_1645_;
v___y_1616_ = v___y_1647_;
v___y_1617_ = v___y_1646_;
v___y_1618_ = v_namedName_x3f_1652_;
v___y_1619_ = v___y_1648_;
v___y_1620_ = v___y_1649_;
v___y_1621_ = v___y_1650_;
v___y_1622_ = v___y_1651_;
v_namedPrio_x3f_1623_ = v___x_1667_;
v___y_1624_ = v___y_1653_;
v___y_1625_ = v___y_1654_;
goto v___jp_1614_;
}
}
v___jp_1668_:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; uint8_t v___x_1677_; 
v___x_1674_ = lean_unsigned_to_nat(2u);
v___x_1675_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1674_);
v___x_1676_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_1675_);
v___x_1677_ = l_Lean_Syntax_isOfKind(v___x_1675_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_dec(v___x_1675_);
lean_dec(v_attributes_x3f_1671_);
lean_dec(v___y_1669_);
lean_dec(v_x_1548_);
v___x_1678_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1678_);
lean_ctor_set(v___x_1679_, 1, v___y_1673_);
return v___x_1679_;
}
else
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; uint8_t v___x_1683_; 
v___x_1680_ = lean_unsigned_to_nat(4u);
v___x_1681_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1680_);
v___x_1682_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v___x_1681_);
v___x_1683_ = l_Lean_Syntax_isOfKind(v___x_1681_, v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_dec(v___x_1681_);
lean_dec(v___x_1675_);
lean_dec(v_attributes_x3f_1671_);
lean_dec(v___y_1669_);
lean_dec(v_x_1548_);
v___x_1684_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
lean_ctor_set(v___x_1685_, 1, v___y_1673_);
return v___x_1685_;
}
else
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1686_ = lean_unsigned_to_nat(3u);
v___x_1687_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1686_);
v___x_1688_ = lean_unsigned_to_nat(5u);
v___x_1689_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1688_);
v___x_1690_ = l_Lean_Syntax_isNone(v___x_1689_);
if (v___x_1690_ == 0)
{
uint8_t v___x_1691_; 
lean_inc(v___x_1689_);
v___x_1691_ = l_Lean_Syntax_matchesNull(v___x_1689_, v___y_1670_);
if (v___x_1691_ == 0)
{
lean_object* v___x_1692_; lean_object* v___x_1693_; 
lean_dec(v___x_1689_);
lean_dec(v___x_1687_);
lean_dec(v___x_1681_);
lean_dec(v___x_1675_);
lean_dec(v_attributes_x3f_1671_);
lean_dec(v___y_1669_);
lean_dec(v_x_1548_);
v___x_1692_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
lean_ctor_set(v___x_1693_, 1, v___y_1673_);
return v___x_1693_;
}
else
{
lean_object* v_namedName_x3f_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v_namedName_x3f_1694_ = l_Lean_Syntax_getArg(v___x_1689_, v___x_1643_);
lean_dec(v___x_1689_);
v___x_1695_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_1694_);
v___x_1696_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_1694_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
lean_dec(v_namedName_x3f_1694_);
lean_dec(v___x_1687_);
lean_dec(v___x_1681_);
lean_dec(v___x_1675_);
lean_dec(v_attributes_x3f_1671_);
lean_dec(v___y_1669_);
lean_dec(v_x_1548_);
v___x_1697_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
lean_ctor_set(v___x_1698_, 1, v___y_1673_);
return v___x_1698_;
}
else
{
lean_object* v___x_1699_; 
v___x_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1699_, 0, v_namedName_x3f_1694_);
v___y_1645_ = v___x_1674_;
v___y_1646_ = v_attributes_x3f_1671_;
v___y_1647_ = v___y_1669_;
v___y_1648_ = v___x_1687_;
v___y_1649_ = v___y_1670_;
v___y_1650_ = v___x_1681_;
v___y_1651_ = v___x_1675_;
v_namedName_x3f_1652_ = v___x_1699_;
v___y_1653_ = v___y_1672_;
v___y_1654_ = v___y_1673_;
goto v___jp_1644_;
}
}
}
else
{
lean_object* v___x_1700_; 
lean_dec(v___x_1689_);
v___x_1700_ = lean_box(0);
v___y_1645_ = v___x_1674_;
v___y_1646_ = v_attributes_x3f_1671_;
v___y_1647_ = v___y_1669_;
v___y_1648_ = v___x_1687_;
v___y_1649_ = v___y_1670_;
v___y_1650_ = v___x_1681_;
v___y_1651_ = v___x_1675_;
v_namedName_x3f_1652_ = v___x_1700_;
v___y_1653_ = v___y_1672_;
v___y_1654_ = v___y_1673_;
goto v___jp_1644_;
}
}
}
}
v___jp_1701_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1705_ = lean_unsigned_to_nat(1u);
v___x_1706_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1705_);
v___x_1707_ = l_Lean_Syntax_isNone(v___x_1706_);
if (v___x_1707_ == 0)
{
uint8_t v___x_1708_; 
lean_inc(v___x_1706_);
v___x_1708_ = l_Lean_Syntax_matchesNull(v___x_1706_, v___x_1705_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
lean_dec(v___x_1706_);
lean_dec(v_docComment_x3f_1702_);
lean_dec(v_x_1548_);
v___x_1709_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
lean_ctor_set(v___x_1710_, 1, v___y_1704_);
return v___x_1710_;
}
else
{
lean_object* v_attributes_x3f_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v_attributes_x3f_1711_ = l_Lean_Syntax_getArg(v___x_1706_, v___x_1643_);
lean_dec(v___x_1706_);
v___x_1712_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_1711_);
v___x_1713_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_1711_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
lean_dec(v_attributes_x3f_1711_);
lean_dec(v_docComment_x3f_1702_);
lean_dec(v_x_1548_);
v___x_1714_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___y_1704_);
return v___x_1715_;
}
else
{
lean_object* v___x_1716_; 
v___x_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1716_, 0, v_attributes_x3f_1711_);
v___y_1669_ = v_docComment_x3f_1702_;
v___y_1670_ = v___x_1705_;
v_attributes_x3f_1671_ = v___x_1716_;
v___y_1672_ = v___y_1703_;
v___y_1673_ = v___y_1704_;
goto v___jp_1668_;
}
}
}
else
{
lean_object* v___x_1717_; 
lean_dec(v___x_1706_);
v___x_1717_ = lean_box(0);
v___y_1669_ = v_docComment_x3f_1702_;
v___y_1670_ = v___x_1705_;
v_attributes_x3f_1671_ = v___x_1717_;
v___y_1672_ = v___y_1703_;
v___y_1673_ = v___y_1704_;
goto v___jp_1668_;
}
}
}
v___jp_1553_:
{
lean_object* v___x_1568_; 
v___x_1568_ = l_Lean_Fmt_fmt_x3f(v___y_1567_, v___y_1562_, v___y_1563_);
if (lean_ptr_tag(v___x_1568_) == 0)
{
lean_object* v_a_1569_; lean_object* v_a_1570_; lean_object* v___x_1571_; 
v_a_1569_ = lean_ctor_get(v___x_1568_, 0);
lean_inc(v_a_1569_);
v_a_1570_ = lean_ctor_get(v___x_1568_, 1);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1568_, 2);
v___x_1571_ = l_Lean_Fmt_fmt(v___y_1554_, v___y_1562_, v_a_1570_);
if (lean_ptr_tag(v___x_1571_) == 0)
{
lean_object* v_a_1572_; lean_object* v_a_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v_a_1572_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_a_1572_);
v_a_1573_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_a_1573_);
lean_dec_ref_known(v___x_1571_, 2);
v___x_1574_ = lean_mk_empty_array_with_capacity(v___y_1561_);
lean_inc_ref(v___x_1574_);
v___x_1575_ = lean_array_push(v___x_1574_, v_a_1572_);
v___x_1576_ = l_Lean_Fmt_Layouts_fill(v___x_1575_);
lean_dec_ref(v___x_1575_);
v___x_1577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1577_, 0, v___y_1564_);
v___x_1578_ = lean_array_push(v___x_1574_, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1579_, 0, v___y_1557_);
v___x_1580_ = lean_mk_empty_array_with_capacity(v___y_1559_);
v___x_1581_ = lean_array_push(v___x_1580_, v___y_1565_);
v___x_1582_ = lean_array_push(v___x_1581_, v_a_1569_);
v___x_1583_ = lean_box(0);
v___x_1584_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_1560_, v___y_1555_, v___x_1578_, v___y_1556_, v___x_1579_, v___x_1582_, v___x_1576_, v___x_1583_, v___x_1583_, v___y_1558_, v___y_1566_, v___x_1552_, v___y_1562_, v_a_1573_);
lean_dec_ref(v___x_1582_);
lean_dec_ref(v___x_1578_);
return v___x_1584_;
}
else
{
lean_dec(v_a_1569_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec(v___y_1560_);
lean_dec(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec(v___y_1555_);
return v___x_1571_;
}
}
else
{
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec(v___y_1560_);
lean_dec(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec(v___y_1554_);
return v___x_1568_;
}
}
v___jp_1585_:
{
lean_object* v___x_1600_; 
v___x_1600_ = l_Lean_Fmt_fmt_x3f(v___y_1599_, v___y_1595_, v___y_1592_);
if (lean_ptr_tag(v___x_1600_) == 0)
{
if (!lean_is_scalar(v___y_1598_))
{
lean_object* v_a_1604_; lean_object* v_a_1605_; lean_object* v_val_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1613_; 
v_a_1604_ = lean_ctor_get(v___x_1600_, 0);
lean_inc(v_a_1604_);
v_a_1605_ = lean_ctor_get(v___x_1600_, 1);
lean_inc(v_a_1605_);
lean_dec_ref_known(v___x_1600_, 2);
v_val_1606_ = lean_ctor_get(v___y_1598_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v___y_1598_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1608_ = v___y_1598_;
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_val_1606_);
lean_dec(v___y_1598_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_val_1606_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
v___y_1554_ = v___y_1586_;
v___y_1555_ = v___y_1587_;
v___y_1556_ = v___y_1588_;
v___y_1557_ = v___y_1589_;
v___y_1558_ = v___y_1590_;
v___y_1559_ = v___y_1591_;
v___y_1560_ = v___y_1593_;
v___y_1561_ = v___y_1594_;
v___y_1562_ = v___y_1595_;
v___y_1563_ = v_a_1605_;
v___y_1564_ = v___y_1596_;
v___y_1565_ = v_a_1604_;
v___y_1566_ = v___y_1597_;
v___y_1567_ = v___x_1611_;
goto v___jp_1553_;
}
}
}
else
{
lean_object* v_a_1601_; lean_object* v_a_1602_; lean_object* v___x_1603_; 
v_a_1601_ = lean_ctor_get(v___x_1600_, 0);
lean_inc(v_a_1601_);
v_a_1602_ = lean_ctor_get(v___x_1600_, 1);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1600_, 2);
v___x_1603_ = lean_box(0);
v___y_1554_ = v___y_1586_;
v___y_1555_ = v___y_1587_;
v___y_1556_ = v___y_1588_;
v___y_1557_ = v___y_1589_;
v___y_1558_ = v___y_1590_;
v___y_1559_ = v___y_1591_;
v___y_1560_ = v___y_1593_;
v___y_1561_ = v___y_1594_;
v___y_1562_ = v___y_1595_;
v___y_1563_ = v_a_1602_;
v___y_1564_ = v___y_1596_;
v___y_1565_ = v_a_1601_;
v___y_1566_ = v___y_1597_;
v___y_1567_ = v___x_1603_;
goto v___jp_1553_;
}
}
else
{
lean_dec(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec(v___y_1596_);
lean_dec(v___y_1593_);
lean_dec(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec(v___y_1587_);
lean_dec(v___y_1586_);
return v___x_1600_;
}
}
v___jp_1614_:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v_darrowTk_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1626_ = lean_unsigned_to_nat(7u);
v___x_1627_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1626_);
v___x_1628_ = lean_unsigned_to_nat(8u);
v_darrowTk_1629_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1628_);
v___x_1630_ = lean_unsigned_to_nat(9u);
v___x_1631_ = l_Lean_Syntax_getArg(v_x_1548_, v___x_1630_);
lean_dec(v_x_1548_);
if (!lean_is_scalar(v___y_1618_))
{
lean_object* v_val_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1640_; 
v_val_1633_ = lean_ctor_get(v___y_1618_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v___y_1618_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1635_ = v___y_1618_;
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_val_1633_);
lean_dec(v___y_1618_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_val_1633_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
v___y_1586_ = v___x_1627_;
v___y_1587_ = v___y_1617_;
v___y_1588_ = v___y_1619_;
v___y_1589_ = v___y_1621_;
v___y_1590_ = v_darrowTk_1629_;
v___y_1591_ = v___y_1615_;
v___y_1592_ = v___y_1625_;
v___y_1593_ = v___y_1616_;
v___y_1594_ = v___y_1620_;
v___y_1595_ = v___y_1624_;
v___y_1596_ = v___y_1622_;
v___y_1597_ = v___x_1631_;
v___y_1598_ = v_namedPrio_x3f_1623_;
v___y_1599_ = v___x_1638_;
goto v___jp_1585_;
}
}
}
else
{
lean_object* v___x_1632_; 
v___x_1632_ = lean_box(0);
v___y_1586_ = v___x_1627_;
v___y_1587_ = v___y_1617_;
v___y_1588_ = v___y_1619_;
v___y_1589_ = v___y_1621_;
v___y_1590_ = v_darrowTk_1629_;
v___y_1591_ = v___y_1615_;
v___y_1592_ = v___y_1625_;
v___y_1593_ = v___y_1616_;
v___y_1594_ = v___y_1620_;
v___y_1595_ = v___y_1624_;
v___y_1596_ = v___y_1622_;
v___y_1597_ = v___x_1631_;
v___y_1598_ = v_namedPrio_x3f_1623_;
v___y_1599_ = v___x_1632_;
goto v___jp_1585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMixfix___boxed(lean_object* v_x_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_Fmt_fmtMixfix(v_x_1731_, v_a_1732_, v_a_1733_);
lean_dec_ref(v_a_1732_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1(){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1741_ = l_Lean_Fmt_fmtAttribute;
v___x_1742_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__1));
v___x_1743_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___closed__1));
v___x_1744_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMixfix___boxed), 3, 0);
v___x_1745_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1741_, v___x_1742_, v___x_1743_, v___x_1744_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1___boxed(lean_object* v_a_1746_){
_start:
{
lean_object* v_res_1747_; 
v_res_1747_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1();
return v_res_1747_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(size_t v_sz_1748_, size_t v_i_1749_, lean_object* v_bs_1750_){
_start:
{
uint8_t v___x_1751_; 
v___x_1751_ = lean_usize_dec_lt(v_i_1749_, v_sz_1748_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; 
v___x_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1752_, 0, v_bs_1750_);
return v___x_1752_;
}
else
{
lean_object* v_v_1753_; lean_object* v___x_1754_; lean_object* v_bs_x27_1755_; size_t v___x_1756_; size_t v___x_1757_; lean_object* v___x_1758_; 
v_v_1753_ = lean_array_uget(v_bs_1750_, v_i_1749_);
v___x_1754_ = lean_unsigned_to_nat(0u);
v_bs_x27_1755_ = lean_array_uset(v_bs_1750_, v_i_1749_, v___x_1754_);
v___x_1756_ = ((size_t)1ULL);
v___x_1757_ = lean_usize_add(v_i_1749_, v___x_1756_);
v___x_1758_ = lean_array_uset(v_bs_x27_1755_, v_i_1749_, v_v_1753_);
v_i_1749_ = v___x_1757_;
v_bs_1750_ = v___x_1758_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0___boxed(lean_object* v_sz_1760_, lean_object* v_i_1761_, lean_object* v_bs_1762_){
_start:
{
size_t v_sz_boxed_1763_; size_t v_i_boxed_1764_; lean_object* v_res_1765_; 
v_sz_boxed_1763_ = lean_unbox_usize(v_sz_1760_);
lean_dec(v_sz_1760_);
v_i_boxed_1764_ = lean_unbox_usize(v_i_1761_);
lean_dec(v_i_1761_);
v_res_1765_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(v_sz_boxed_1763_, v_i_boxed_1764_, v_bs_1762_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation(lean_object* v_x_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v___x_1775_; uint8_t v___x_1776_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v___y_1780_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1790_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1840_; lean_object* v___y_1841_; lean_object* v___y_1842_; lean_object* v___y_1843_; lean_object* v___y_1844_; lean_object* v___y_1845_; lean_object* v___y_1846_; lean_object* v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v___y_1872_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v_namedPrio_x3f_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; 
v___x_1775_ = ((lean_object*)(l_Lean_Fmt_fmtNotation___closed__1));
lean_inc(v_x_1772_);
v___x_1776_ = l_Lean_Syntax_isOfKind(v_x_1772_, v___x_1775_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
lean_dec(v_x_1772_);
v___x_1902_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
lean_ctor_set(v___x_1903_, 1, v_a_1774_);
return v___x_1903_;
}
else
{
lean_object* v___x_1904_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v___y_1912_; lean_object* v_namedName_x3f_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v___y_1934_; lean_object* v___y_1935_; lean_object* v_prec_x3f_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v_attributes_x3f_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v_docComment_x3f_1980_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v___x_1996_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1904_);
v___x_1997_ = l_Lean_Syntax_isNone(v___x_1996_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; uint8_t v___x_1999_; 
v___x_1998_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1996_);
v___x_1999_ = l_Lean_Syntax_matchesNull(v___x_1996_, v___x_1998_);
if (v___x_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
lean_dec(v___x_1996_);
lean_dec(v_x_1772_);
v___x_2000_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
lean_ctor_set(v___x_2001_, 1, v_a_1774_);
return v___x_2001_;
}
else
{
lean_object* v_docComment_x3f_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; 
v_docComment_x3f_2002_ = l_Lean_Syntax_getArg(v___x_1996_, v___x_1904_);
lean_dec(v___x_1996_);
v___x_2003_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2002_);
v___x_2004_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2002_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
lean_dec(v_docComment_x3f_2002_);
lean_dec(v_x_1772_);
v___x_2005_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
lean_ctor_set(v___x_2006_, 1, v_a_1774_);
return v___x_2006_;
}
else
{
lean_object* v___x_2007_; 
v___x_2007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2007_, 0, v_docComment_x3f_2002_);
v_docComment_x3f_1980_ = v___x_2007_;
v___y_1981_ = v_a_1773_;
v___y_1982_ = v_a_1774_;
goto v___jp_1979_;
}
}
}
else
{
lean_object* v___x_2008_; 
lean_dec(v___x_1996_);
v___x_2008_ = lean_box(0);
v_docComment_x3f_1980_ = v___x_2008_;
v___y_1981_ = v_a_1773_;
v___y_1982_ = v_a_1774_;
goto v___jp_1979_;
}
v___jp_1905_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; uint8_t v___x_1918_; 
v___x_1916_ = lean_unsigned_to_nat(6u);
v___x_1917_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1916_);
v___x_1918_ = l_Lean_Syntax_isNone(v___x_1917_);
if (v___x_1918_ == 0)
{
uint8_t v___x_1919_; 
lean_inc(v___x_1917_);
v___x_1919_ = l_Lean_Syntax_matchesNull(v___x_1917_, v___y_1908_);
if (v___x_1919_ == 0)
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
lean_dec(v___x_1917_);
lean_dec(v_namedName_x3f_1913_);
lean_dec(v___y_1912_);
lean_dec(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec(v___y_1907_);
lean_dec(v___y_1906_);
lean_dec(v_x_1772_);
v___x_1920_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
lean_ctor_set(v___x_1921_, 1, v___y_1915_);
return v___x_1921_;
}
else
{
lean_object* v_namedPrio_x3f_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v_namedPrio_x3f_1922_ = l_Lean_Syntax_getArg(v___x_1917_, v___x_1904_);
lean_dec(v___x_1917_);
v___x_1923_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_1922_);
v___x_1924_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_1922_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
lean_dec(v_namedPrio_x3f_1922_);
lean_dec(v_namedName_x3f_1913_);
lean_dec(v___y_1912_);
lean_dec(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec(v___y_1907_);
lean_dec(v___y_1906_);
lean_dec(v_x_1772_);
v___x_1925_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set(v___x_1926_, 1, v___y_1915_);
return v___x_1926_;
}
else
{
lean_object* v___x_1927_; 
v___x_1927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1927_, 0, v_namedPrio_x3f_1922_);
v___y_1869_ = v_namedName_x3f_1913_;
v___y_1870_ = v___y_1906_;
v___y_1871_ = v___y_1907_;
v___y_1872_ = v___y_1909_;
v___y_1873_ = v___y_1908_;
v___y_1874_ = v___y_1910_;
v___y_1875_ = v___y_1911_;
v___y_1876_ = v___y_1912_;
v_namedPrio_x3f_1877_ = v___x_1927_;
v___y_1878_ = v___y_1914_;
v___y_1879_ = v___y_1915_;
goto v___jp_1868_;
}
}
}
else
{
lean_object* v___x_1928_; 
lean_dec(v___x_1917_);
v___x_1928_ = lean_box(0);
v___y_1869_ = v_namedName_x3f_1913_;
v___y_1870_ = v___y_1906_;
v___y_1871_ = v___y_1907_;
v___y_1872_ = v___y_1909_;
v___y_1873_ = v___y_1908_;
v___y_1874_ = v___y_1910_;
v___y_1875_ = v___y_1911_;
v___y_1876_ = v___y_1912_;
v_namedPrio_x3f_1877_ = v___x_1928_;
v___y_1878_ = v___y_1914_;
v___y_1879_ = v___y_1915_;
goto v___jp_1868_;
}
}
v___jp_1929_:
{
lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v___x_1941_; 
v___x_1939_ = lean_unsigned_to_nat(5u);
v___x_1940_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1939_);
v___x_1941_ = l_Lean_Syntax_isNone(v___x_1940_);
if (v___x_1941_ == 0)
{
uint8_t v___x_1942_; 
lean_inc(v___x_1940_);
v___x_1942_ = l_Lean_Syntax_matchesNull(v___x_1940_, v___y_1932_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
lean_dec(v___x_1940_);
lean_dec(v_prec_x3f_1936_);
lean_dec(v___y_1935_);
lean_dec(v___y_1933_);
lean_dec(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec(v_x_1772_);
v___x_1943_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1943_);
lean_ctor_set(v___x_1944_, 1, v___y_1938_);
return v___x_1944_;
}
else
{
lean_object* v_namedName_x3f_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; 
v_namedName_x3f_1945_ = l_Lean_Syntax_getArg(v___x_1940_, v___x_1904_);
lean_dec(v___x_1940_);
v___x_1946_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_1945_);
v___x_1947_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_1945_, v___x_1946_);
if (v___x_1947_ == 0)
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_dec(v_namedName_x3f_1945_);
lean_dec(v_prec_x3f_1936_);
lean_dec(v___y_1935_);
lean_dec(v___y_1933_);
lean_dec(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec(v_x_1772_);
v___x_1948_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1948_);
lean_ctor_set(v___x_1949_, 1, v___y_1938_);
return v___x_1949_;
}
else
{
lean_object* v___x_1950_; 
v___x_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1950_, 0, v_namedName_x3f_1945_);
v___y_1906_ = v___y_1930_;
v___y_1907_ = v___y_1931_;
v___y_1908_ = v___y_1932_;
v___y_1909_ = v_prec_x3f_1936_;
v___y_1910_ = v___y_1933_;
v___y_1911_ = v___y_1934_;
v___y_1912_ = v___y_1935_;
v_namedName_x3f_1913_ = v___x_1950_;
v___y_1914_ = v___y_1937_;
v___y_1915_ = v___y_1938_;
goto v___jp_1905_;
}
}
}
else
{
lean_object* v___x_1951_; 
lean_dec(v___x_1940_);
v___x_1951_ = lean_box(0);
v___y_1906_ = v___y_1930_;
v___y_1907_ = v___y_1931_;
v___y_1908_ = v___y_1932_;
v___y_1909_ = v_prec_x3f_1936_;
v___y_1910_ = v___y_1933_;
v___y_1911_ = v___y_1934_;
v___y_1912_ = v___y_1935_;
v_namedName_x3f_1913_ = v___x_1951_;
v___y_1914_ = v___y_1937_;
v___y_1915_ = v___y_1938_;
goto v___jp_1905_;
}
}
v___jp_1952_:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1958_ = lean_unsigned_to_nat(2u);
v___x_1959_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1958_);
v___x_1960_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_1959_);
v___x_1961_ = l_Lean_Syntax_isOfKind(v___x_1959_, v___x_1960_);
if (v___x_1961_ == 0)
{
lean_object* v___x_1962_; lean_object* v___x_1963_; 
lean_dec(v___x_1959_);
lean_dec(v_attributes_x3f_1955_);
lean_dec(v___y_1954_);
lean_dec(v_x_1772_);
v___x_1962_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
lean_ctor_set(v___x_1963_, 1, v___y_1957_);
return v___x_1963_;
}
else
{
lean_object* v___x_1964_; lean_object* v_notationTk_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1964_ = lean_unsigned_to_nat(3u);
v_notationTk_1965_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1964_);
v___x_1966_ = lean_unsigned_to_nat(4u);
v___x_1967_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1966_);
v___x_1968_ = l_Lean_Syntax_isNone(v___x_1967_);
if (v___x_1968_ == 0)
{
uint8_t v___x_1969_; 
lean_inc(v___x_1967_);
v___x_1969_ = l_Lean_Syntax_matchesNull(v___x_1967_, v___y_1953_);
if (v___x_1969_ == 0)
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
lean_dec(v___x_1967_);
lean_dec(v_notationTk_1965_);
lean_dec(v___x_1959_);
lean_dec(v_attributes_x3f_1955_);
lean_dec(v___y_1954_);
lean_dec(v_x_1772_);
v___x_1970_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1971_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
lean_ctor_set(v___x_1971_, 1, v___y_1957_);
return v___x_1971_;
}
else
{
lean_object* v_prec_x3f_1972_; lean_object* v___x_1973_; uint8_t v___x_1974_; 
v_prec_x3f_1972_ = l_Lean_Syntax_getArg(v___x_1967_, v___x_1904_);
lean_dec(v___x_1967_);
v___x_1973_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_1972_);
v___x_1974_ = l_Lean_Syntax_isOfKind(v_prec_x3f_1972_, v___x_1973_);
if (v___x_1974_ == 0)
{
lean_object* v___x_1975_; lean_object* v___x_1976_; 
lean_dec(v_prec_x3f_1972_);
lean_dec(v_notationTk_1965_);
lean_dec(v___x_1959_);
lean_dec(v_attributes_x3f_1955_);
lean_dec(v___y_1954_);
lean_dec(v_x_1772_);
v___x_1975_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
lean_ctor_set(v___x_1976_, 1, v___y_1957_);
return v___x_1976_;
}
else
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1977_, 0, v_prec_x3f_1972_);
v___y_1930_ = v_attributes_x3f_1955_;
v___y_1931_ = v___x_1959_;
v___y_1932_ = v___y_1953_;
v___y_1933_ = v___y_1954_;
v___y_1934_ = v___x_1958_;
v___y_1935_ = v_notationTk_1965_;
v_prec_x3f_1936_ = v___x_1977_;
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1957_;
goto v___jp_1929_;
}
}
}
else
{
lean_object* v___x_1978_; 
lean_dec(v___x_1967_);
v___x_1978_ = lean_box(0);
v___y_1930_ = v_attributes_x3f_1955_;
v___y_1931_ = v___x_1959_;
v___y_1932_ = v___y_1953_;
v___y_1933_ = v___y_1954_;
v___y_1934_ = v___x_1958_;
v___y_1935_ = v_notationTk_1965_;
v_prec_x3f_1936_ = v___x_1978_;
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1957_;
goto v___jp_1929_;
}
}
}
v___jp_1979_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1983_ = lean_unsigned_to_nat(1u);
v___x_1984_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1983_);
v___x_1985_ = l_Lean_Syntax_isNone(v___x_1984_);
if (v___x_1985_ == 0)
{
uint8_t v___x_1986_; 
lean_inc(v___x_1984_);
v___x_1986_ = l_Lean_Syntax_matchesNull(v___x_1984_, v___x_1983_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; lean_object* v___x_1988_; 
lean_dec(v___x_1984_);
lean_dec(v_docComment_x3f_1980_);
lean_dec(v_x_1772_);
v___x_1987_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
lean_ctor_set(v___x_1988_, 1, v___y_1982_);
return v___x_1988_;
}
else
{
lean_object* v_attributes_x3f_1989_; lean_object* v___x_1990_; uint8_t v___x_1991_; 
v_attributes_x3f_1989_ = l_Lean_Syntax_getArg(v___x_1984_, v___x_1904_);
lean_dec(v___x_1984_);
v___x_1990_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_1989_);
v___x_1991_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_1989_, v___x_1990_);
if (v___x_1991_ == 0)
{
lean_object* v___x_1992_; lean_object* v___x_1993_; 
lean_dec(v_attributes_x3f_1989_);
lean_dec(v_docComment_x3f_1980_);
lean_dec(v_x_1772_);
v___x_1992_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1992_);
lean_ctor_set(v___x_1993_, 1, v___y_1982_);
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; 
v___x_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1994_, 0, v_attributes_x3f_1989_);
v___y_1953_ = v___x_1983_;
v___y_1954_ = v_docComment_x3f_1980_;
v_attributes_x3f_1955_ = v___x_1994_;
v___y_1956_ = v___y_1981_;
v___y_1957_ = v___y_1982_;
goto v___jp_1952_;
}
}
}
else
{
lean_object* v___x_1995_; 
lean_dec(v___x_1984_);
v___x_1995_ = lean_box(0);
v___y_1953_ = v___x_1983_;
v___y_1954_ = v_docComment_x3f_1980_;
v_attributes_x3f_1955_ = v___x_1995_;
v___y_1956_ = v___y_1981_;
v___y_1957_ = v___y_1982_;
goto v___jp_1952_;
}
}
}
v___jp_1777_:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1791_ = lean_mk_empty_array_with_capacity(v___y_1786_);
v___x_1792_ = lean_array_push(v___x_1791_, v___y_1782_);
v___x_1793_ = lean_array_push(v___x_1792_, v___y_1788_);
v___x_1794_ = lean_box(0);
v___x_1795_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_1785_, v___y_1781_, v___y_1780_, v___y_1787_, v___y_1790_, v___x_1793_, v___y_1784_, v___x_1794_, v___x_1794_, v___y_1778_, v___y_1779_, v___x_1776_, v___y_1783_, v___y_1789_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v___y_1780_);
return v___x_1795_;
}
v___jp_1796_:
{
lean_object* v___x_1811_; 
v___x_1811_ = l_Lean_Fmt_fmt_x3f(v___y_1810_, v___y_1798_, v___y_1807_);
if (lean_ptr_tag(v___x_1811_) == 0)
{
lean_object* v_a_1812_; lean_object* v_a_1813_; lean_object* v___x_1814_; 
v_a_1812_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_a_1812_);
v_a_1813_ = lean_ctor_get(v___x_1811_, 1);
lean_inc(v_a_1813_);
lean_dec_ref_known(v___x_1811_, 2);
v___x_1814_ = l_Lean_Fmt_fmtArray___redArg(v___y_1799_, v___y_1798_, v_a_1813_);
if (lean_ptr_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; lean_object* v_a_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_a_1815_);
v_a_1816_ = lean_ctor_get(v___x_1814_, 1);
lean_inc(v_a_1816_);
lean_dec_ref_known(v___x_1814_, 2);
v___x_1817_ = l_Lean_Fmt_Layouts_fill(v_a_1815_);
lean_dec(v_a_1815_);
v___x_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1818_, 0, v___y_1802_);
v___x_1819_ = lean_mk_empty_array_with_capacity(v___y_1804_);
v___x_1820_ = lean_array_push(v___x_1819_, v___x_1818_);
if (!lean_is_scalar(v___y_1805_))
{
lean_object* v_val_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1829_; 
v_val_1822_ = lean_ctor_get(v___y_1805_, 0);
v_isSharedCheck_1829_ = !lean_is_exclusive(v___y_1805_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1824_ = v___y_1805_;
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_val_1822_);
lean_dec(v___y_1805_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1827_; 
if (v_isShared_1825_ == 0)
{
v___x_1827_ = v___x_1824_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_val_1822_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
v___y_1778_ = v___y_1797_;
v___y_1779_ = v___y_1800_;
v___y_1780_ = v___x_1820_;
v___y_1781_ = v___y_1801_;
v___y_1782_ = v___y_1803_;
v___y_1783_ = v___y_1798_;
v___y_1784_ = v___x_1817_;
v___y_1785_ = v___y_1806_;
v___y_1786_ = v___y_1808_;
v___y_1787_ = v___y_1809_;
v___y_1788_ = v_a_1812_;
v___y_1789_ = v_a_1816_;
v___y_1790_ = v___x_1827_;
goto v___jp_1777_;
}
}
}
else
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_box(0);
v___y_1778_ = v___y_1797_;
v___y_1779_ = v___y_1800_;
v___y_1780_ = v___x_1820_;
v___y_1781_ = v___y_1801_;
v___y_1782_ = v___y_1803_;
v___y_1783_ = v___y_1798_;
v___y_1784_ = v___x_1817_;
v___y_1785_ = v___y_1806_;
v___y_1786_ = v___y_1808_;
v___y_1787_ = v___y_1809_;
v___y_1788_ = v_a_1812_;
v___y_1789_ = v_a_1816_;
v___y_1790_ = v___x_1821_;
goto v___jp_1777_;
}
}
else
{
lean_object* v_a_1830_; lean_object* v_a_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1838_; 
lean_dec(v_a_1812_);
lean_dec(v___y_1809_);
lean_dec(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1803_);
lean_dec(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec(v___y_1797_);
v_a_1830_ = lean_ctor_get(v___x_1814_, 0);
v_a_1831_ = lean_ctor_get(v___x_1814_, 1);
v_isSharedCheck_1838_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1833_ = v___x_1814_;
v_isShared_1834_ = v_isSharedCheck_1838_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_a_1831_);
lean_inc(v_a_1830_);
lean_dec(v___x_1814_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1838_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v___x_1836_; 
if (v_isShared_1834_ == 0)
{
v___x_1836_ = v___x_1833_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_a_1830_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v_a_1831_);
v___x_1836_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
return v___x_1836_;
}
}
}
}
else
{
lean_dec(v___y_1809_);
lean_dec(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1803_);
lean_dec(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec(v___y_1797_);
return v___x_1811_;
}
}
v___jp_1839_:
{
lean_object* v___x_1854_; 
v___x_1854_ = l_Lean_Fmt_fmt_x3f(v___y_1853_, v___y_1841_, v___y_1846_);
if (lean_ptr_tag(v___x_1854_) == 0)
{
if (!lean_is_scalar(v___y_1852_))
{
lean_object* v_a_1858_; lean_object* v_a_1859_; lean_object* v_val_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1867_; 
v_a_1858_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_a_1858_);
v_a_1859_ = lean_ctor_get(v___x_1854_, 1);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1854_, 2);
v_val_1860_ = lean_ctor_get(v___y_1852_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___y_1852_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1862_ = v___y_1852_;
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_val_1860_);
lean_dec(v___y_1852_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1865_; 
if (v_isShared_1863_ == 0)
{
v___x_1865_ = v___x_1862_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_val_1860_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
v___y_1797_ = v___y_1840_;
v___y_1798_ = v___y_1841_;
v___y_1799_ = v___y_1842_;
v___y_1800_ = v___y_1843_;
v___y_1801_ = v___y_1844_;
v___y_1802_ = v___y_1845_;
v___y_1803_ = v_a_1858_;
v___y_1804_ = v___y_1847_;
v___y_1805_ = v___y_1848_;
v___y_1806_ = v___y_1849_;
v___y_1807_ = v_a_1859_;
v___y_1808_ = v___y_1850_;
v___y_1809_ = v___y_1851_;
v___y_1810_ = v___x_1865_;
goto v___jp_1796_;
}
}
}
else
{
lean_object* v_a_1855_; lean_object* v_a_1856_; lean_object* v___x_1857_; 
v_a_1855_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_a_1855_);
v_a_1856_ = lean_ctor_get(v___x_1854_, 1);
lean_inc(v_a_1856_);
lean_dec_ref_known(v___x_1854_, 2);
v___x_1857_ = lean_box(0);
v___y_1797_ = v___y_1840_;
v___y_1798_ = v___y_1841_;
v___y_1799_ = v___y_1842_;
v___y_1800_ = v___y_1843_;
v___y_1801_ = v___y_1844_;
v___y_1802_ = v___y_1845_;
v___y_1803_ = v_a_1855_;
v___y_1804_ = v___y_1847_;
v___y_1805_ = v___y_1848_;
v___y_1806_ = v___y_1849_;
v___y_1807_ = v_a_1856_;
v___y_1808_ = v___y_1850_;
v___y_1809_ = v___y_1851_;
v___y_1810_ = v___x_1857_;
goto v___jp_1796_;
}
}
else
{
lean_dec(v___y_1852_);
lean_dec(v___y_1851_);
lean_dec(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
lean_dec(v___y_1840_);
return v___x_1854_;
}
}
v___jp_1868_:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; size_t v_sz_1883_; size_t v___x_1884_; lean_object* v___x_1885_; 
v___x_1880_ = lean_unsigned_to_nat(7u);
v___x_1881_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1880_);
v___x_1882_ = l_Lean_Syntax_getArgs(v___x_1881_);
lean_dec(v___x_1881_);
v_sz_1883_ = lean_array_size(v___x_1882_);
v___x_1884_ = ((size_t)0ULL);
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtNotation_spec__0(v_sz_1883_, v___x_1884_, v___x_1882_);
if (!lean_is_scalar(v___x_1885_))
{
lean_object* v_val_1888_; lean_object* v___x_1889_; lean_object* v_darrowTk_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
v_val_1888_ = lean_ctor_get(v___x_1885_, 0);
lean_inc(v_val_1888_);
lean_dec_ref_known(v___x_1885_, 1);
v___x_1889_ = lean_unsigned_to_nat(8u);
v_darrowTk_1890_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1889_);
v___x_1891_ = lean_unsigned_to_nat(9u);
v___x_1892_ = l_Lean_Syntax_getArg(v_x_1772_, v___x_1891_);
lean_dec(v_x_1772_);
if (!lean_is_scalar(v___y_1869_))
{
lean_object* v_val_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1901_; 
v_val_1894_ = lean_ctor_get(v___y_1869_, 0);
v_isSharedCheck_1901_ = !lean_is_exclusive(v___y_1869_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1896_ = v___y_1869_;
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_val_1894_);
lean_dec(v___y_1869_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1899_; 
if (v_isShared_1897_ == 0)
{
v___x_1899_ = v___x_1896_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v_val_1894_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
v___y_1840_ = v_darrowTk_1890_;
v___y_1841_ = v___y_1878_;
v___y_1842_ = v_val_1888_;
v___y_1843_ = v___x_1892_;
v___y_1844_ = v___y_1870_;
v___y_1845_ = v___y_1871_;
v___y_1846_ = v___y_1879_;
v___y_1847_ = v___y_1873_;
v___y_1848_ = v___y_1872_;
v___y_1849_ = v___y_1874_;
v___y_1850_ = v___y_1875_;
v___y_1851_ = v___y_1876_;
v___y_1852_ = v_namedPrio_x3f_1877_;
v___y_1853_ = v___x_1899_;
goto v___jp_1839_;
}
}
}
else
{
lean_object* v___x_1893_; 
v___x_1893_ = lean_box(0);
v___y_1840_ = v_darrowTk_1890_;
v___y_1841_ = v___y_1878_;
v___y_1842_ = v_val_1888_;
v___y_1843_ = v___x_1892_;
v___y_1844_ = v___y_1870_;
v___y_1845_ = v___y_1871_;
v___y_1846_ = v___y_1879_;
v___y_1847_ = v___y_1873_;
v___y_1848_ = v___y_1872_;
v___y_1849_ = v___y_1874_;
v___y_1850_ = v___y_1875_;
v___y_1851_ = v___y_1876_;
v___y_1852_ = v_namedPrio_x3f_1877_;
v___y_1853_ = v___x_1893_;
goto v___jp_1839_;
}
}
else
{
lean_object* v___x_1886_; lean_object* v___x_1887_; 
lean_dec(v_namedPrio_x3f_1877_);
lean_dec(v___y_1876_);
lean_dec(v___y_1874_);
lean_dec(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec(v_x_1772_);
v___x_1886_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
lean_ctor_set(v___x_1887_, 1, v___y_1879_);
return v___x_1887_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNotation___boxed(lean_object* v_x_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v_res_2012_; 
v_res_2012_ = l_Lean_Fmt_fmtNotation(v_x_2009_, v_a_2010_, v_a_2011_);
lean_dec_ref(v_a_2010_);
return v_res_2012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1(){
_start:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2019_ = l_Lean_Fmt_fmtAttribute;
v___x_2020_ = ((lean_object*)(l_Lean_Fmt_fmtNotation___closed__1));
v___x_2021_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___closed__1));
v___x_2022_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNotation___boxed), 3, 0);
v___x_2023_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2019_, v___x_2020_, v___x_2021_, v___x_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1___boxed(lean_object* v_a_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1();
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules(lean_object* v_x_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v___y_2037_; lean_object* v___y_2038_; lean_object* v___y_2039_; lean_object* v___y_2040_; lean_object* v___y_2041_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v_lbTk_x3f_2069_; lean_object* v_kindTk_x3f_2070_; lean_object* v_colonEqTk_x3f_2071_; lean_object* v_kindId_x3f_2072_; lean_object* v_rbTk_x3f_2073_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___x_2092_; uint8_t v___x_2093_; 
v___x_2060_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__0));
v___x_2061_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__1));
v___x_2092_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__2));
lean_inc(v_x_2033_);
v___x_2093_ = l_Lean_Syntax_isOfKind(v_x_2033_, v___x_2092_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; lean_object* v___x_2095_; 
lean_dec(v_x_2033_);
v___x_2094_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2095_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2094_);
lean_ctor_set(v___x_2095_, 1, v_a_2035_);
return v___x_2095_;
}
else
{
lean_object* v___x_2096_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v_attributes_x3f_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v_docComment_x3f_2135_; lean_object* v___y_2136_; lean_object* v___y_2137_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2151_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2096_);
v___x_2152_ = l_Lean_Syntax_isNone(v___x_2151_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2153_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2151_);
v___x_2154_ = l_Lean_Syntax_matchesNull(v___x_2151_, v___x_2153_);
if (v___x_2154_ == 0)
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
lean_dec(v___x_2151_);
lean_dec(v_x_2033_);
v___x_2155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
lean_ctor_set(v___x_2156_, 1, v_a_2035_);
return v___x_2156_;
}
else
{
lean_object* v_docComment_x3f_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v_docComment_x3f_2157_ = l_Lean_Syntax_getArg(v___x_2151_, v___x_2096_);
lean_dec(v___x_2151_);
v___x_2158_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2157_);
v___x_2159_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2157_, v___x_2158_);
if (v___x_2159_ == 0)
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
lean_dec(v_docComment_x3f_2157_);
lean_dec(v_x_2033_);
v___x_2160_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2160_);
lean_ctor_set(v___x_2161_, 1, v_a_2035_);
return v___x_2161_;
}
else
{
lean_object* v___x_2162_; 
v___x_2162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2162_, 0, v_docComment_x3f_2157_);
v_docComment_x3f_2135_ = v___x_2162_;
v___y_2136_ = v_a_2034_;
v___y_2137_ = v_a_2035_;
goto v___jp_2134_;
}
}
}
else
{
lean_object* v___x_2163_; 
lean_dec(v___x_2151_);
v___x_2163_ = lean_box(0);
v_docComment_x3f_2135_ = v___x_2163_;
v___y_2136_ = v_a_2034_;
v___y_2137_ = v_a_2035_;
goto v___jp_2134_;
}
v___jp_2097_:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2103_ = lean_unsigned_to_nat(2u);
v___x_2104_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2103_);
v___x_2105_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__4));
v___x_2106_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_2104_);
v___x_2107_ = l_Lean_Syntax_isOfKind(v___x_2104_, v___x_2106_);
if (v___x_2107_ == 0)
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_dec(v___x_2104_);
lean_dec(v_attributes_x3f_2100_);
lean_dec(v___y_2099_);
lean_dec(v_x_2033_);
v___x_2108_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
lean_ctor_set(v___x_2109_, 1, v___y_2102_);
return v___x_2109_;
}
else
{
lean_object* v___x_2110_; lean_object* v_macroRulesTk_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; uint8_t v___x_2114_; 
v___x_2110_ = lean_unsigned_to_nat(3u);
v_macroRulesTk_2111_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2110_);
v___x_2112_ = lean_unsigned_to_nat(4u);
v___x_2113_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2112_);
v___x_2114_ = l_Lean_Syntax_isNone(v___x_2113_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2113_);
v___x_2116_ = l_Lean_Syntax_matchesNull(v___x_2113_, v___x_2115_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_dec(v___x_2113_);
lean_dec(v_macroRulesTk_2111_);
lean_dec(v___x_2104_);
lean_dec(v_attributes_x3f_2100_);
lean_dec(v___y_2099_);
lean_dec(v_x_2033_);
v___x_2117_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
lean_ctor_set(v___x_2118_, 1, v___y_2102_);
return v___x_2118_;
}
else
{
lean_object* v_kindId_x3f_2119_; lean_object* v___x_2120_; uint8_t v___x_2121_; 
v_kindId_x3f_2119_ = l_Lean_Syntax_getArg(v___x_2113_, v___x_2110_);
v___x_2120_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_kindId_x3f_2119_);
v___x_2121_ = l_Lean_Syntax_isOfKind(v_kindId_x3f_2119_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_dec(v_kindId_x3f_2119_);
lean_dec(v___x_2113_);
lean_dec(v_macroRulesTk_2111_);
lean_dec(v___x_2104_);
lean_dec(v_attributes_x3f_2100_);
lean_dec(v___y_2099_);
lean_dec(v_x_2033_);
v___x_2122_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
lean_ctor_set(v___x_2123_, 1, v___y_2102_);
return v___x_2123_;
}
else
{
lean_object* v_lbTk_x3f_2124_; lean_object* v_kindTk_x3f_2125_; lean_object* v_colonEqTk_x3f_2126_; lean_object* v_rbTk_x3f_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v_lbTk_x3f_2124_ = l_Lean_Syntax_getArg(v___x_2113_, v___x_2096_);
v_kindTk_x3f_2125_ = l_Lean_Syntax_getArg(v___x_2113_, v___y_2098_);
v_colonEqTk_x3f_2126_ = l_Lean_Syntax_getArg(v___x_2113_, v___x_2103_);
v_rbTk_x3f_2127_ = l_Lean_Syntax_getArg(v___x_2113_, v___x_2112_);
lean_dec(v___x_2113_);
v___x_2128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2128_, 0, v_lbTk_x3f_2124_);
v___x_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2129_, 0, v_kindTk_x3f_2125_);
v___x_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2130_, 0, v_colonEqTk_x3f_2126_);
v___x_2131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2131_, 0, v_kindId_x3f_2119_);
v___x_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2132_, 0, v_rbTk_x3f_2127_);
v___y_2063_ = v_macroRulesTk_2111_;
v___y_2064_ = v___y_2098_;
v___y_2065_ = v___x_2105_;
v___y_2066_ = v___x_2104_;
v___y_2067_ = v___y_2099_;
v___y_2068_ = v_attributes_x3f_2100_;
v_lbTk_x3f_2069_ = v___x_2128_;
v_kindTk_x3f_2070_ = v___x_2129_;
v_colonEqTk_x3f_2071_ = v___x_2130_;
v_kindId_x3f_2072_ = v___x_2131_;
v_rbTk_x3f_2073_ = v___x_2132_;
v___y_2074_ = v___y_2101_;
v___y_2075_ = v___y_2102_;
goto v___jp_2062_;
}
}
}
else
{
lean_object* v___x_2133_; 
lean_dec(v___x_2113_);
v___x_2133_ = lean_box(0);
v___y_2063_ = v_macroRulesTk_2111_;
v___y_2064_ = v___y_2098_;
v___y_2065_ = v___x_2105_;
v___y_2066_ = v___x_2104_;
v___y_2067_ = v___y_2099_;
v___y_2068_ = v_attributes_x3f_2100_;
v_lbTk_x3f_2069_ = v___x_2133_;
v_kindTk_x3f_2070_ = v___x_2133_;
v_colonEqTk_x3f_2071_ = v___x_2133_;
v_kindId_x3f_2072_ = v___x_2133_;
v_rbTk_x3f_2073_ = v___x_2133_;
v___y_2074_ = v___y_2101_;
v___y_2075_ = v___y_2102_;
goto v___jp_2062_;
}
}
}
v___jp_2134_:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2138_ = lean_unsigned_to_nat(1u);
v___x_2139_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2138_);
v___x_2140_ = l_Lean_Syntax_isNone(v___x_2139_);
if (v___x_2140_ == 0)
{
uint8_t v___x_2141_; 
lean_inc(v___x_2139_);
v___x_2141_ = l_Lean_Syntax_matchesNull(v___x_2139_, v___x_2138_);
if (v___x_2141_ == 0)
{
lean_object* v___x_2142_; lean_object* v___x_2143_; 
lean_dec(v___x_2139_);
lean_dec(v_docComment_x3f_2135_);
lean_dec(v_x_2033_);
v___x_2142_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2142_);
lean_ctor_set(v___x_2143_, 1, v___y_2137_);
return v___x_2143_;
}
else
{
lean_object* v_attributes_x3f_2144_; lean_object* v___x_2145_; uint8_t v___x_2146_; 
v_attributes_x3f_2144_ = l_Lean_Syntax_getArg(v___x_2139_, v___x_2096_);
lean_dec(v___x_2139_);
v___x_2145_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_2144_);
v___x_2146_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2144_, v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; 
lean_dec(v_attributes_x3f_2144_);
lean_dec(v_docComment_x3f_2135_);
lean_dec(v_x_2033_);
v___x_2147_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2147_);
lean_ctor_set(v___x_2148_, 1, v___y_2137_);
return v___x_2148_;
}
else
{
lean_object* v___x_2149_; 
v___x_2149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2149_, 0, v_attributes_x3f_2144_);
v___y_2098_ = v___x_2138_;
v___y_2099_ = v_docComment_x3f_2135_;
v_attributes_x3f_2100_ = v___x_2149_;
v___y_2101_ = v___y_2136_;
v___y_2102_ = v___y_2137_;
goto v___jp_2097_;
}
}
}
else
{
lean_object* v___x_2150_; 
lean_dec(v___x_2139_);
v___x_2150_ = lean_box(0);
v___y_2098_ = v___x_2138_;
v___y_2099_ = v_docComment_x3f_2135_;
v_attributes_x3f_2100_ = v___x_2150_;
v___y_2101_ = v___y_2136_;
v___y_2102_ = v___y_2137_;
goto v___jp_2097_;
}
}
}
v___jp_2036_:
{
lean_object* v___x_2050_; 
v___x_2050_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2040_, v___y_2047_, v___y_2046_, v___y_2049_, v___y_2041_, v___y_2042_, v___y_2039_);
if (lean_ptr_tag(v___x_2050_) == 0)
{
lean_object* v_a_2051_; lean_object* v_a_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; 
v_a_2051_ = lean_ctor_get(v___x_2050_, 0);
lean_inc(v_a_2051_);
v_a_2052_ = lean_ctor_get(v___x_2050_, 1);
lean_inc(v_a_2052_);
lean_dec_ref_known(v___x_2050_, 2);
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___y_2045_);
v___x_2054_ = lean_mk_empty_array_with_capacity(v___y_2038_);
lean_inc_ref(v___x_2054_);
v___x_2055_ = lean_array_push(v___x_2054_, v___x_2053_);
v___x_2056_ = lean_box(0);
v___x_2057_ = lean_array_push(v___x_2054_, v_a_2051_);
v___x_2058_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_2059_ = l_Lean_Fmt_fmtMetaMatchDeclaration(v___y_2044_, v___y_2048_, v___x_2055_, v___y_2037_, v___x_2056_, v___x_2057_, v___x_2058_, v___x_2056_, v___x_2056_, v___y_2043_, v___y_2042_, v_a_2052_);
lean_dec_ref(v___x_2057_);
lean_dec_ref(v___x_2055_);
return v___x_2059_;
}
else
{
lean_dec(v___y_2048_);
lean_dec(v___y_2045_);
lean_dec(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec(v___y_2037_);
return v___x_2050_;
}
}
v___jp_2062_:
{
lean_object* v___x_2076_; lean_object* v_alts_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; uint8_t v___x_2080_; 
v___x_2076_ = lean_unsigned_to_nat(5u);
v_alts_2077_ = l_Lean_Syntax_getArg(v_x_2033_, v___x_2076_);
lean_dec(v_x_2033_);
v___x_2078_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__0));
lean_inc_ref(v___y_2065_);
v___x_2079_ = l_Lean_Name_mkStr4(v___x_2060_, v___x_2061_, v___y_2065_, v___x_2078_);
lean_inc(v_alts_2077_);
v___x_2080_ = l_Lean_Syntax_isOfKind(v_alts_2077_, v___x_2079_);
lean_dec(v___x_2079_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
lean_dec(v_alts_2077_);
lean_dec(v_rbTk_x3f_2073_);
lean_dec(v_kindId_x3f_2072_);
lean_dec(v_colonEqTk_x3f_2071_);
lean_dec(v_kindTk_x3f_2070_);
lean_dec(v_lbTk_x3f_2069_);
lean_dec(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec(v___y_2063_);
v___x_2081_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
lean_ctor_set(v___x_2082_, 1, v___y_2075_);
return v___x_2082_;
}
else
{
if (!lean_is_scalar(v_kindId_x3f_2072_))
{
lean_object* v_val_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2091_; 
v_val_2084_ = lean_ctor_get(v_kindId_x3f_2072_, 0);
v_isSharedCheck_2091_ = !lean_is_exclusive(v_kindId_x3f_2072_);
if (v_isSharedCheck_2091_ == 0)
{
v___x_2086_ = v_kindId_x3f_2072_;
v_isShared_2087_ = v_isSharedCheck_2091_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_val_2084_);
lean_dec(v_kindId_x3f_2072_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2091_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2089_; 
if (v_isShared_2087_ == 0)
{
v___x_2089_ = v___x_2086_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v_val_2084_);
v___x_2089_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
v___y_2037_ = v___y_2063_;
v___y_2038_ = v___y_2064_;
v___y_2039_ = v___y_2075_;
v___y_2040_ = v_lbTk_x3f_2069_;
v___y_2041_ = v_rbTk_x3f_2073_;
v___y_2042_ = v___y_2074_;
v___y_2043_ = v_alts_2077_;
v___y_2044_ = v___y_2067_;
v___y_2045_ = v___y_2066_;
v___y_2046_ = v_colonEqTk_x3f_2071_;
v___y_2047_ = v_kindTk_x3f_2070_;
v___y_2048_ = v___y_2068_;
v___y_2049_ = v___x_2089_;
goto v___jp_2036_;
}
}
}
else
{
lean_object* v___x_2083_; 
v___x_2083_ = lean_box(0);
v___y_2037_ = v___y_2063_;
v___y_2038_ = v___y_2064_;
v___y_2039_ = v___y_2075_;
v___y_2040_ = v_lbTk_x3f_2069_;
v___y_2041_ = v_rbTk_x3f_2073_;
v___y_2042_ = v___y_2074_;
v___y_2043_ = v_alts_2077_;
v___y_2044_ = v___y_2067_;
v___y_2045_ = v___y_2066_;
v___y_2046_ = v_colonEqTk_x3f_2071_;
v___y_2047_ = v_kindTk_x3f_2070_;
v___y_2048_ = v___y_2068_;
v___y_2049_ = v___x_2083_;
goto v___jp_2036_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRules___boxed(lean_object* v_x_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v_res_2167_; 
v_res_2167_ = l_Lean_Fmt_fmtMacroRules(v_x_2164_, v_a_2165_, v_a_2166_);
lean_dec_ref(v_a_2165_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1(){
_start:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2174_ = l_Lean_Fmt_fmtAttribute;
v___x_2175_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__2));
v___x_2176_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___closed__1));
v___x_2177_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroRules___boxed), 3, 0);
v___x_2178_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2174_, v___x_2175_, v___x_2176_, v___x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1___boxed(lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1();
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd(lean_object* v_x_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2218_; lean_object* v___y_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v_namedPrio_x3f_2295_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___x_2324_; uint8_t v___x_2325_; 
v___x_2324_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCmd___closed__1));
lean_inc(v_x_2187_);
v___x_2325_ = l_Lean_Syntax_isOfKind(v_x_2187_, v___x_2324_);
if (v___x_2325_ == 0)
{
lean_object* v___x_2326_; lean_object* v___x_2327_; 
lean_dec(v_x_2187_);
v___x_2326_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2326_);
lean_ctor_set(v___x_2327_, 1, v_a_2189_);
return v___x_2327_;
}
else
{
lean_object* v___x_2328_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v_namedName_x3f_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v_prec_x3f_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v_attributes_x3f_2379_; lean_object* v___y_2380_; lean_object* v___y_2381_; lean_object* v_docComment_x3f_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2328_ = lean_unsigned_to_nat(0u);
v___x_2420_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2328_);
v___x_2421_ = l_Lean_Syntax_isNone(v___x_2420_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2420_);
v___x_2423_ = l_Lean_Syntax_matchesNull(v___x_2420_, v___x_2422_);
if (v___x_2423_ == 0)
{
lean_object* v___x_2424_; lean_object* v___x_2425_; 
lean_dec(v___x_2420_);
lean_dec(v_x_2187_);
v___x_2424_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2425_, 0, v___x_2424_);
lean_ctor_set(v___x_2425_, 1, v_a_2189_);
return v___x_2425_;
}
else
{
lean_object* v_docComment_x3f_2426_; lean_object* v___x_2427_; uint8_t v___x_2428_; 
v_docComment_x3f_2426_ = l_Lean_Syntax_getArg(v___x_2420_, v___x_2328_);
lean_dec(v___x_2420_);
v___x_2427_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2426_);
v___x_2428_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2426_, v___x_2427_);
if (v___x_2428_ == 0)
{
lean_object* v___x_2429_; lean_object* v___x_2430_; 
lean_dec(v_docComment_x3f_2426_);
lean_dec(v_x_2187_);
v___x_2429_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
lean_ctor_set(v___x_2430_, 1, v_a_2189_);
return v___x_2430_;
}
else
{
lean_object* v___x_2431_; 
v___x_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2431_, 0, v_docComment_x3f_2426_);
v_docComment_x3f_2404_ = v___x_2431_;
v___y_2405_ = v_a_2188_;
v___y_2406_ = v_a_2189_;
goto v___jp_2403_;
}
}
}
else
{
lean_object* v___x_2432_; 
lean_dec(v___x_2420_);
v___x_2432_ = lean_box(0);
v_docComment_x3f_2404_ = v___x_2432_;
v___y_2405_ = v_a_2188_;
v___y_2406_ = v_a_2189_;
goto v___jp_2403_;
}
v___jp_2329_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v___x_2342_; 
v___x_2340_ = lean_unsigned_to_nat(6u);
v___x_2341_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2340_);
v___x_2342_ = l_Lean_Syntax_isNone(v___x_2341_);
if (v___x_2342_ == 0)
{
uint8_t v___x_2343_; 
lean_inc(v___x_2341_);
v___x_2343_ = l_Lean_Syntax_matchesNull(v___x_2341_, v___y_2331_);
if (v___x_2343_ == 0)
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
lean_dec(v___x_2341_);
lean_dec(v_namedName_x3f_2337_);
lean_dec(v___y_2336_);
lean_dec(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec(v___y_2330_);
lean_dec(v_x_2187_);
v___x_2344_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
lean_ctor_set(v___x_2345_, 1, v___y_2339_);
return v___x_2345_;
}
else
{
lean_object* v_namedPrio_x3f_2346_; lean_object* v___x_2347_; uint8_t v___x_2348_; 
v_namedPrio_x3f_2346_ = l_Lean_Syntax_getArg(v___x_2341_, v___x_2328_);
lean_dec(v___x_2341_);
v___x_2347_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_2346_);
v___x_2348_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_2346_, v___x_2347_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
lean_dec(v_namedPrio_x3f_2346_);
lean_dec(v_namedName_x3f_2337_);
lean_dec(v___y_2336_);
lean_dec(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec(v___y_2330_);
lean_dec(v_x_2187_);
v___x_2349_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2349_);
lean_ctor_set(v___x_2350_, 1, v___y_2339_);
return v___x_2350_;
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2351_, 0, v_namedPrio_x3f_2346_);
v___y_2287_ = v___y_2330_;
v___y_2288_ = v___y_2331_;
v___y_2289_ = v_namedName_x3f_2337_;
v___y_2290_ = v___y_2333_;
v___y_2291_ = v___y_2332_;
v___y_2292_ = v___y_2334_;
v___y_2293_ = v___y_2336_;
v___y_2294_ = v___y_2335_;
v_namedPrio_x3f_2295_ = v___x_2351_;
v___y_2296_ = v___y_2338_;
v___y_2297_ = v___y_2339_;
goto v___jp_2286_;
}
}
}
else
{
lean_object* v___x_2352_; 
lean_dec(v___x_2341_);
v___x_2352_ = lean_box(0);
v___y_2287_ = v___y_2330_;
v___y_2288_ = v___y_2331_;
v___y_2289_ = v_namedName_x3f_2337_;
v___y_2290_ = v___y_2333_;
v___y_2291_ = v___y_2332_;
v___y_2292_ = v___y_2334_;
v___y_2293_ = v___y_2336_;
v___y_2294_ = v___y_2335_;
v_namedPrio_x3f_2295_ = v___x_2352_;
v___y_2296_ = v___y_2338_;
v___y_2297_ = v___y_2339_;
goto v___jp_2286_;
}
}
v___jp_2353_:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; uint8_t v___x_2365_; 
v___x_2363_ = lean_unsigned_to_nat(5u);
v___x_2364_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2363_);
v___x_2365_ = l_Lean_Syntax_isNone(v___x_2364_);
if (v___x_2365_ == 0)
{
uint8_t v___x_2366_; 
lean_inc(v___x_2364_);
v___x_2366_ = l_Lean_Syntax_matchesNull(v___x_2364_, v___y_2355_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_dec(v___x_2364_);
lean_dec(v_prec_x3f_2360_);
lean_dec(v___y_2358_);
lean_dec(v___y_2357_);
lean_dec(v___y_2356_);
lean_dec(v___y_2354_);
lean_dec(v_x_2187_);
v___x_2367_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
lean_ctor_set(v___x_2368_, 1, v___y_2362_);
return v___x_2368_;
}
else
{
lean_object* v_namedName_x3f_2369_; lean_object* v___x_2370_; uint8_t v___x_2371_; 
v_namedName_x3f_2369_ = l_Lean_Syntax_getArg(v___x_2364_, v___x_2328_);
lean_dec(v___x_2364_);
v___x_2370_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_2369_);
v___x_2371_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_2369_, v___x_2370_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
lean_dec(v_namedName_x3f_2369_);
lean_dec(v_prec_x3f_2360_);
lean_dec(v___y_2358_);
lean_dec(v___y_2357_);
lean_dec(v___y_2356_);
lean_dec(v___y_2354_);
lean_dec(v_x_2187_);
v___x_2372_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2372_);
lean_ctor_set(v___x_2373_, 1, v___y_2362_);
return v___x_2373_;
}
else
{
lean_object* v___x_2374_; 
v___x_2374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2374_, 0, v_namedName_x3f_2369_);
v___y_2330_ = v___y_2354_;
v___y_2331_ = v___y_2355_;
v___y_2332_ = v___y_2356_;
v___y_2333_ = v_prec_x3f_2360_;
v___y_2334_ = v___y_2357_;
v___y_2335_ = v___y_2359_;
v___y_2336_ = v___y_2358_;
v_namedName_x3f_2337_ = v___x_2374_;
v___y_2338_ = v___y_2361_;
v___y_2339_ = v___y_2362_;
goto v___jp_2329_;
}
}
}
else
{
lean_object* v___x_2375_; 
lean_dec(v___x_2364_);
v___x_2375_ = lean_box(0);
v___y_2330_ = v___y_2354_;
v___y_2331_ = v___y_2355_;
v___y_2332_ = v___y_2356_;
v___y_2333_ = v_prec_x3f_2360_;
v___y_2334_ = v___y_2357_;
v___y_2335_ = v___y_2359_;
v___y_2336_ = v___y_2358_;
v_namedName_x3f_2337_ = v___x_2375_;
v___y_2338_ = v___y_2361_;
v___y_2339_ = v___y_2362_;
goto v___jp_2329_;
}
}
v___jp_2376_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; uint8_t v___x_2385_; 
v___x_2382_ = lean_unsigned_to_nat(2u);
v___x_2383_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2382_);
v___x_2384_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_2383_);
v___x_2385_ = l_Lean_Syntax_isOfKind(v___x_2383_, v___x_2384_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; lean_object* v___x_2387_; 
lean_dec(v___x_2383_);
lean_dec(v_attributes_x3f_2379_);
lean_dec(v___y_2377_);
lean_dec(v_x_2187_);
v___x_2386_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
lean_ctor_set(v___x_2387_, 1, v___y_2381_);
return v___x_2387_;
}
else
{
lean_object* v___x_2388_; lean_object* v_syntaxTk_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2388_ = lean_unsigned_to_nat(3u);
v_syntaxTk_2389_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2388_);
v___x_2390_ = lean_unsigned_to_nat(4u);
v___x_2391_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2390_);
v___x_2392_ = l_Lean_Syntax_isNone(v___x_2391_);
if (v___x_2392_ == 0)
{
uint8_t v___x_2393_; 
lean_inc(v___x_2391_);
v___x_2393_ = l_Lean_Syntax_matchesNull(v___x_2391_, v___y_2378_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec(v___x_2391_);
lean_dec(v_syntaxTk_2389_);
lean_dec(v___x_2383_);
lean_dec(v_attributes_x3f_2379_);
lean_dec(v___y_2377_);
lean_dec(v_x_2187_);
v___x_2394_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2394_);
lean_ctor_set(v___x_2395_, 1, v___y_2381_);
return v___x_2395_;
}
else
{
lean_object* v_prec_x3f_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v_prec_x3f_2396_ = l_Lean_Syntax_getArg(v___x_2391_, v___x_2328_);
lean_dec(v___x_2391_);
v___x_2397_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_2396_);
v___x_2398_ = l_Lean_Syntax_isOfKind(v_prec_x3f_2396_, v___x_2397_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; lean_object* v___x_2400_; 
lean_dec(v_prec_x3f_2396_);
lean_dec(v_syntaxTk_2389_);
lean_dec(v___x_2383_);
lean_dec(v_attributes_x3f_2379_);
lean_dec(v___y_2377_);
lean_dec(v_x_2187_);
v___x_2399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___x_2399_);
lean_ctor_set(v___x_2400_, 1, v___y_2381_);
return v___x_2400_;
}
else
{
lean_object* v___x_2401_; 
v___x_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2401_, 0, v_prec_x3f_2396_);
v___y_2354_ = v___y_2377_;
v___y_2355_ = v___y_2378_;
v___y_2356_ = v_attributes_x3f_2379_;
v___y_2357_ = v___x_2383_;
v___y_2358_ = v_syntaxTk_2389_;
v___y_2359_ = v___x_2382_;
v_prec_x3f_2360_ = v___x_2401_;
v___y_2361_ = v___y_2380_;
v___y_2362_ = v___y_2381_;
goto v___jp_2353_;
}
}
}
else
{
lean_object* v___x_2402_; 
lean_dec(v___x_2391_);
v___x_2402_ = lean_box(0);
v___y_2354_ = v___y_2377_;
v___y_2355_ = v___y_2378_;
v___y_2356_ = v_attributes_x3f_2379_;
v___y_2357_ = v___x_2383_;
v___y_2358_ = v_syntaxTk_2389_;
v___y_2359_ = v___x_2382_;
v_prec_x3f_2360_ = v___x_2402_;
v___y_2361_ = v___y_2380_;
v___y_2362_ = v___y_2381_;
goto v___jp_2353_;
}
}
}
v___jp_2403_:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; uint8_t v___x_2409_; 
v___x_2407_ = lean_unsigned_to_nat(1u);
v___x_2408_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2407_);
v___x_2409_ = l_Lean_Syntax_isNone(v___x_2408_);
if (v___x_2409_ == 0)
{
uint8_t v___x_2410_; 
lean_inc(v___x_2408_);
v___x_2410_ = l_Lean_Syntax_matchesNull(v___x_2408_, v___x_2407_);
if (v___x_2410_ == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_dec(v___x_2408_);
lean_dec(v_docComment_x3f_2404_);
lean_dec(v_x_2187_);
v___x_2411_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
lean_ctor_set(v___x_2412_, 1, v___y_2406_);
return v___x_2412_;
}
else
{
lean_object* v_attributes_x3f_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; 
v_attributes_x3f_2413_ = l_Lean_Syntax_getArg(v___x_2408_, v___x_2328_);
lean_dec(v___x_2408_);
v___x_2414_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_2413_);
v___x_2415_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2413_, v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
lean_dec(v_attributes_x3f_2413_);
lean_dec(v_docComment_x3f_2404_);
lean_dec(v_x_2187_);
v___x_2416_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2416_);
lean_ctor_set(v___x_2417_, 1, v___y_2406_);
return v___x_2417_;
}
else
{
lean_object* v___x_2418_; 
v___x_2418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2418_, 0, v_attributes_x3f_2413_);
v___y_2377_ = v_docComment_x3f_2404_;
v___y_2378_ = v___x_2407_;
v_attributes_x3f_2379_ = v___x_2418_;
v___y_2380_ = v___y_2405_;
v___y_2381_ = v___y_2406_;
goto v___jp_2376_;
}
}
}
else
{
lean_object* v___x_2419_; 
lean_dec(v___x_2408_);
v___x_2419_ = lean_box(0);
v___y_2377_ = v_docComment_x3f_2404_;
v___y_2378_ = v___x_2407_;
v_attributes_x3f_2379_ = v___x_2419_;
v___y_2380_ = v___y_2405_;
v___y_2381_ = v___y_2406_;
goto v___jp_2376_;
}
}
}
v___jp_2190_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2205_ = lean_mk_empty_array_with_capacity(v___y_2198_);
v___x_2206_ = lean_array_push(v___x_2205_, v___y_2196_);
v___x_2207_ = lean_array_push(v___x_2206_, v___y_2199_);
v___x_2208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2208_, 0, v___y_2197_);
v___x_2209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2209_, 0, v___y_2193_);
v___x_2210_ = l_Lean_Fmt_fmtMetaDeclarationSignature(v___y_2203_, v___y_2204_, v___x_2207_, v___y_2201_, v___x_2208_, v___x_2209_, v___y_2200_, v___y_2194_);
lean_dec_ref(v___x_2207_);
if (lean_ptr_tag(v___x_2210_) == 0)
{
lean_object* v_a_2211_; lean_object* v_a_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v_a_2211_ = lean_ctor_get(v___x_2210_, 0);
lean_inc(v_a_2211_);
v_a_2212_ = lean_ctor_get(v___x_2210_, 1);
lean_inc(v_a_2212_);
lean_dec_ref_known(v___x_2210_, 2);
v___x_2213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2213_, 0, v___y_2202_);
v___x_2214_ = lean_mk_empty_array_with_capacity(v___y_2192_);
v___x_2215_ = lean_array_push(v___x_2214_, v___x_2213_);
v___x_2216_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2191_, v___y_2195_, v___x_2215_, v_a_2211_, v___y_2200_, v_a_2212_);
lean_dec_ref(v___x_2215_);
return v___x_2216_;
}
else
{
lean_dec(v___y_2202_);
lean_dec(v___y_2195_);
lean_dec(v___y_2191_);
return v___x_2210_;
}
}
v___jp_2217_:
{
lean_object* v___x_2232_; 
v___x_2232_ = l_Lean_Fmt_fmt_x3f(v___y_2231_, v___y_2227_, v___y_2228_);
if (lean_ptr_tag(v___x_2232_) == 0)
{
lean_object* v_a_2233_; lean_object* v_a_2234_; lean_object* v___x_2235_; 
v_a_2233_ = lean_ctor_get(v___x_2232_, 0);
lean_inc(v_a_2233_);
v_a_2234_ = lean_ctor_get(v___x_2232_, 1);
lean_inc(v_a_2234_);
lean_dec_ref_known(v___x_2232_, 2);
v___x_2235_ = l_Lean_Fmt_fmtArray___redArg(v___y_2225_, v___y_2227_, v_a_2234_);
if (lean_ptr_tag(v___x_2235_) == 0)
{
lean_object* v_a_2236_; lean_object* v_a_2237_; lean_object* v___x_2238_; 
v_a_2236_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_a_2236_);
v_a_2237_ = lean_ctor_get(v___x_2235_, 1);
lean_inc(v_a_2237_);
lean_dec_ref_known(v___x_2235_, 2);
v___x_2238_ = l_Lean_Fmt_Layouts_fill(v_a_2236_);
lean_dec(v_a_2236_);
if (!lean_is_scalar(v___y_2222_))
{
lean_object* v_val_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2247_; 
v_val_2240_ = lean_ctor_get(v___y_2222_, 0);
v_isSharedCheck_2247_ = !lean_is_exclusive(v___y_2222_);
if (v_isSharedCheck_2247_ == 0)
{
v___x_2242_ = v___y_2222_;
v_isShared_2243_ = v_isSharedCheck_2247_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_val_2240_);
lean_dec(v___y_2222_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2247_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
lean_object* v___x_2245_; 
if (v_isShared_2243_ == 0)
{
v___x_2245_ = v___x_2242_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v_val_2240_);
v___x_2245_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
v___y_2191_ = v___y_2218_;
v___y_2192_ = v___y_2219_;
v___y_2193_ = v___y_2220_;
v___y_2194_ = v_a_2237_;
v___y_2195_ = v___y_2221_;
v___y_2196_ = v___y_2223_;
v___y_2197_ = v___y_2224_;
v___y_2198_ = v___y_2226_;
v___y_2199_ = v_a_2233_;
v___y_2200_ = v___y_2227_;
v___y_2201_ = v___x_2238_;
v___y_2202_ = v___y_2229_;
v___y_2203_ = v___y_2230_;
v___y_2204_ = v___x_2245_;
goto v___jp_2190_;
}
}
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_box(0);
v___y_2191_ = v___y_2218_;
v___y_2192_ = v___y_2219_;
v___y_2193_ = v___y_2220_;
v___y_2194_ = v_a_2237_;
v___y_2195_ = v___y_2221_;
v___y_2196_ = v___y_2223_;
v___y_2197_ = v___y_2224_;
v___y_2198_ = v___y_2226_;
v___y_2199_ = v_a_2233_;
v___y_2200_ = v___y_2227_;
v___y_2201_ = v___x_2238_;
v___y_2202_ = v___y_2229_;
v___y_2203_ = v___y_2230_;
v___y_2204_ = v___x_2239_;
goto v___jp_2190_;
}
}
else
{
lean_object* v_a_2248_; lean_object* v_a_2249_; lean_object* v___x_2251_; uint8_t v_isShared_2252_; uint8_t v_isSharedCheck_2256_; 
lean_dec(v_a_2233_);
lean_dec(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec(v___y_2220_);
lean_dec(v___y_2218_);
v_a_2248_ = lean_ctor_get(v___x_2235_, 0);
v_a_2249_ = lean_ctor_get(v___x_2235_, 1);
v_isSharedCheck_2256_ = !lean_is_exclusive(v___x_2235_);
if (v_isSharedCheck_2256_ == 0)
{
v___x_2251_ = v___x_2235_;
v_isShared_2252_ = v_isSharedCheck_2256_;
goto v_resetjp_2250_;
}
else
{
lean_inc(v_a_2249_);
lean_inc(v_a_2248_);
lean_dec(v___x_2235_);
v___x_2251_ = lean_box(0);
v_isShared_2252_ = v_isSharedCheck_2256_;
goto v_resetjp_2250_;
}
v_resetjp_2250_:
{
lean_object* v___x_2254_; 
if (v_isShared_2252_ == 0)
{
v___x_2254_ = v___x_2251_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v_a_2248_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v_a_2249_);
v___x_2254_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
return v___x_2254_;
}
}
}
}
else
{
lean_dec(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec(v___y_2220_);
lean_dec(v___y_2218_);
return v___x_2232_;
}
}
v___jp_2257_:
{
lean_object* v___x_2272_; 
v___x_2272_ = l_Lean_Fmt_fmt_x3f(v___y_2271_, v___y_2268_, v___y_2263_);
if (lean_ptr_tag(v___x_2272_) == 0)
{
if (!lean_is_scalar(v___y_2267_))
{
lean_object* v_a_2276_; lean_object* v_a_2277_; lean_object* v_val_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2285_; 
v_a_2276_ = lean_ctor_get(v___x_2272_, 0);
lean_inc(v_a_2276_);
v_a_2277_ = lean_ctor_get(v___x_2272_, 1);
lean_inc(v_a_2277_);
lean_dec_ref_known(v___x_2272_, 2);
v_val_2278_ = lean_ctor_get(v___y_2267_, 0);
v_isSharedCheck_2285_ = !lean_is_exclusive(v___y_2267_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2280_ = v___y_2267_;
v_isShared_2281_ = v_isSharedCheck_2285_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_val_2278_);
lean_dec(v___y_2267_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2285_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2283_; 
if (v_isShared_2281_ == 0)
{
v___x_2283_ = v___x_2280_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v_val_2278_);
v___x_2283_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
v___y_2218_ = v___y_2258_;
v___y_2219_ = v___y_2259_;
v___y_2220_ = v___y_2260_;
v___y_2221_ = v___y_2261_;
v___y_2222_ = v___y_2262_;
v___y_2223_ = v_a_2276_;
v___y_2224_ = v___y_2264_;
v___y_2225_ = v___y_2265_;
v___y_2226_ = v___y_2266_;
v___y_2227_ = v___y_2268_;
v___y_2228_ = v_a_2277_;
v___y_2229_ = v___y_2269_;
v___y_2230_ = v___y_2270_;
v___y_2231_ = v___x_2283_;
goto v___jp_2217_;
}
}
}
else
{
lean_object* v_a_2273_; lean_object* v_a_2274_; lean_object* v___x_2275_; 
v_a_2273_ = lean_ctor_get(v___x_2272_, 0);
lean_inc(v_a_2273_);
v_a_2274_ = lean_ctor_get(v___x_2272_, 1);
lean_inc(v_a_2274_);
lean_dec_ref_known(v___x_2272_, 2);
v___x_2275_ = lean_box(0);
v___y_2218_ = v___y_2258_;
v___y_2219_ = v___y_2259_;
v___y_2220_ = v___y_2260_;
v___y_2221_ = v___y_2261_;
v___y_2222_ = v___y_2262_;
v___y_2223_ = v_a_2273_;
v___y_2224_ = v___y_2264_;
v___y_2225_ = v___y_2265_;
v___y_2226_ = v___y_2266_;
v___y_2227_ = v___y_2268_;
v___y_2228_ = v_a_2274_;
v___y_2229_ = v___y_2269_;
v___y_2230_ = v___y_2270_;
v___y_2231_ = v___x_2275_;
goto v___jp_2217_;
}
}
else
{
lean_dec(v___y_2270_);
lean_dec(v___y_2269_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec(v___y_2260_);
lean_dec(v___y_2258_);
return v___x_2272_;
}
}
v___jp_2286_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; size_t v_sz_2301_; size_t v___x_2302_; lean_object* v___x_2303_; 
v___x_2298_ = lean_unsigned_to_nat(7u);
v___x_2299_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2298_);
v___x_2300_ = l_Lean_Syntax_getArgs(v___x_2299_);
lean_dec(v___x_2299_);
v_sz_2301_ = lean_array_size(v___x_2300_);
v___x_2302_ = ((size_t)0ULL);
v___x_2303_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_2301_, v___x_2302_, v___x_2300_);
if (!lean_is_scalar(v___x_2303_))
{
lean_object* v_val_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; uint8_t v___x_2310_; 
v_val_2306_ = lean_ctor_get(v___x_2303_, 0);
lean_inc(v_val_2306_);
lean_dec_ref_known(v___x_2303_, 1);
v___x_2307_ = lean_unsigned_to_nat(9u);
v___x_2308_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2307_);
v___x_2309_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2308_);
v___x_2310_ = l_Lean_Syntax_isOfKind(v___x_2308_, v___x_2309_);
if (v___x_2310_ == 0)
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_dec(v___x_2308_);
lean_dec(v_val_2306_);
lean_dec(v_namedPrio_x3f_2295_);
lean_dec(v___y_2293_);
lean_dec(v___y_2292_);
lean_dec(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec(v___y_2287_);
lean_dec(v_x_2187_);
v___x_2311_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
lean_ctor_set(v___x_2312_, 1, v___y_2297_);
return v___x_2312_;
}
else
{
lean_object* v___x_2313_; lean_object* v_colonTk_2314_; 
v___x_2313_ = lean_unsigned_to_nat(8u);
v_colonTk_2314_ = l_Lean_Syntax_getArg(v_x_2187_, v___x_2313_);
lean_dec(v_x_2187_);
if (!lean_is_scalar(v___y_2289_))
{
lean_object* v_val_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2323_; 
v_val_2316_ = lean_ctor_get(v___y_2289_, 0);
v_isSharedCheck_2323_ = !lean_is_exclusive(v___y_2289_);
if (v_isSharedCheck_2323_ == 0)
{
v___x_2318_ = v___y_2289_;
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_val_2316_);
lean_dec(v___y_2289_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2321_; 
if (v_isShared_2319_ == 0)
{
v___x_2321_ = v___x_2318_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v_val_2316_);
v___x_2321_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
v___y_2258_ = v___y_2287_;
v___y_2259_ = v___y_2288_;
v___y_2260_ = v___x_2308_;
v___y_2261_ = v___y_2291_;
v___y_2262_ = v___y_2290_;
v___y_2263_ = v___y_2297_;
v___y_2264_ = v_colonTk_2314_;
v___y_2265_ = v_val_2306_;
v___y_2266_ = v___y_2294_;
v___y_2267_ = v_namedPrio_x3f_2295_;
v___y_2268_ = v___y_2296_;
v___y_2269_ = v___y_2292_;
v___y_2270_ = v___y_2293_;
v___y_2271_ = v___x_2321_;
goto v___jp_2257_;
}
}
}
else
{
lean_object* v___x_2315_; 
v___x_2315_ = lean_box(0);
v___y_2258_ = v___y_2287_;
v___y_2259_ = v___y_2288_;
v___y_2260_ = v___x_2308_;
v___y_2261_ = v___y_2291_;
v___y_2262_ = v___y_2290_;
v___y_2263_ = v___y_2297_;
v___y_2264_ = v_colonTk_2314_;
v___y_2265_ = v_val_2306_;
v___y_2266_ = v___y_2294_;
v___y_2267_ = v_namedPrio_x3f_2295_;
v___y_2268_ = v___y_2296_;
v___y_2269_ = v___y_2292_;
v___y_2270_ = v___y_2293_;
v___y_2271_ = v___x_2315_;
goto v___jp_2257_;
}
}
}
else
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
lean_dec(v_namedPrio_x3f_2295_);
lean_dec(v___y_2293_);
lean_dec(v___y_2292_);
lean_dec(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec(v___y_2287_);
lean_dec(v_x_2187_);
v___x_2304_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2305_, 0, v___x_2304_);
lean_ctor_set(v___x_2305_, 1, v___y_2297_);
return v___x_2305_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxCmd___boxed(lean_object* v_x_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l_Lean_Fmt_fmtSyntaxCmd(v_x_2433_, v_a_2434_, v_a_2435_);
lean_dec_ref(v_a_2434_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1(){
_start:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2443_ = l_Lean_Fmt_fmtAttribute;
v___x_2444_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCmd___closed__1));
v___x_2445_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___closed__1));
v___x_2446_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxCmd___boxed), 3, 0);
v___x_2447_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2443_, v___x_2444_, v___x_2445_, v___x_2446_);
return v___x_2447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1___boxed(lean_object* v_a_2448_){
_start:
{
lean_object* v_res_2449_; 
v_res_2449_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1();
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev(lean_object* v_x_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___x_2470_; uint8_t v___x_2471_; lean_object* v___y_2473_; lean_object* v_visibility_x3f_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; 
v___x_2470_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAbbrev___closed__1));
lean_inc(v_x_2456_);
v___x_2471_ = l_Lean_Syntax_isOfKind(v_x_2456_, v___x_2470_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
lean_dec(v_x_2456_);
v___x_2535_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
lean_ctor_set(v___x_2536_, 1, v_a_2458_);
return v___x_2536_;
}
else
{
lean_object* v___x_2537_; lean_object* v_docComment_x3f_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___x_2551_; uint8_t v___x_2552_; 
v___x_2537_ = lean_unsigned_to_nat(0u);
v___x_2551_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2537_);
v___x_2552_ = l_Lean_Syntax_isNone(v___x_2551_);
if (v___x_2552_ == 0)
{
lean_object* v___x_2553_; uint8_t v___x_2554_; 
v___x_2553_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2551_);
v___x_2554_ = l_Lean_Syntax_matchesNull(v___x_2551_, v___x_2553_);
if (v___x_2554_ == 0)
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
lean_dec(v___x_2551_);
lean_dec(v_x_2456_);
v___x_2555_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v_a_2458_);
return v___x_2556_;
}
else
{
lean_object* v_docComment_x3f_2557_; lean_object* v___x_2558_; uint8_t v___x_2559_; 
v_docComment_x3f_2557_ = l_Lean_Syntax_getArg(v___x_2551_, v___x_2537_);
lean_dec(v___x_2551_);
v___x_2558_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2557_);
v___x_2559_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2557_, v___x_2558_);
if (v___x_2559_ == 0)
{
lean_object* v___x_2560_; lean_object* v___x_2561_; 
lean_dec(v_docComment_x3f_2557_);
lean_dec(v_x_2456_);
v___x_2560_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2560_);
lean_ctor_set(v___x_2561_, 1, v_a_2458_);
return v___x_2561_;
}
else
{
lean_object* v___x_2562_; 
v___x_2562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2562_, 0, v_docComment_x3f_2557_);
v_docComment_x3f_2539_ = v___x_2562_;
v___y_2540_ = v_a_2457_;
v___y_2541_ = v_a_2458_;
goto v___jp_2538_;
}
}
}
else
{
lean_object* v___x_2563_; 
lean_dec(v___x_2551_);
v___x_2563_ = lean_box(0);
v_docComment_x3f_2539_ = v___x_2563_;
v___y_2540_ = v_a_2457_;
v___y_2541_ = v_a_2458_;
goto v___jp_2538_;
}
v___jp_2538_:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2542_ = lean_unsigned_to_nat(1u);
v___x_2543_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2542_);
v___x_2544_ = l_Lean_Syntax_isNone(v___x_2543_);
if (v___x_2544_ == 0)
{
uint8_t v___x_2545_; 
lean_inc(v___x_2543_);
v___x_2545_ = l_Lean_Syntax_matchesNull(v___x_2543_, v___x_2542_);
if (v___x_2545_ == 0)
{
lean_object* v___x_2546_; lean_object* v___x_2547_; 
lean_dec(v___x_2543_);
lean_dec(v_docComment_x3f_2539_);
lean_dec(v_x_2456_);
v___x_2546_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2546_);
lean_ctor_set(v___x_2547_, 1, v___y_2541_);
return v___x_2547_;
}
else
{
lean_object* v_visibility_x3f_2548_; lean_object* v___x_2549_; 
v_visibility_x3f_2548_ = l_Lean_Syntax_getArg(v___x_2543_, v___x_2537_);
lean_dec(v___x_2543_);
v___x_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2549_, 0, v_visibility_x3f_2548_);
v___y_2473_ = v_docComment_x3f_2539_;
v_visibility_x3f_2474_ = v___x_2549_;
v___y_2475_ = v___y_2540_;
v___y_2476_ = v___y_2541_;
goto v___jp_2472_;
}
}
else
{
lean_object* v___x_2550_; 
lean_dec(v___x_2543_);
v___x_2550_ = lean_box(0);
v___y_2473_ = v_docComment_x3f_2539_;
v_visibility_x3f_2474_ = v___x_2550_;
v___y_2475_ = v___y_2540_;
v___y_2476_ = v___y_2541_;
goto v___jp_2472_;
}
}
}
v___jp_2459_:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2466_ = lean_unsigned_to_nat(1u);
v___x_2467_ = lean_mk_empty_array_with_capacity(v___x_2466_);
v___x_2468_ = lean_array_push(v___x_2467_, v___y_2465_);
v___x_2469_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2460_, v___y_2463_, v___x_2468_, v___y_2464_, v___y_2462_, v___y_2461_);
lean_dec_ref(v___x_2468_);
return v___x_2469_;
}
v___jp_2472_:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; uint8_t v___x_2480_; 
v___x_2477_ = lean_unsigned_to_nat(3u);
v___x_2478_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2477_);
v___x_2479_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2478_);
v___x_2480_ = l_Lean_Syntax_isOfKind(v___x_2478_, v___x_2479_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; lean_object* v___x_2482_; 
lean_dec(v___x_2478_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
lean_dec(v_x_2456_);
v___x_2481_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2481_);
lean_ctor_set(v___x_2482_, 1, v___y_2476_);
return v___x_2482_;
}
else
{
lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; size_t v_sz_2486_; size_t v___x_2487_; lean_object* v___x_2488_; 
v___x_2483_ = lean_unsigned_to_nat(5u);
v___x_2484_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2483_);
v___x_2485_ = l_Lean_Syntax_getArgs(v___x_2484_);
lean_dec(v___x_2484_);
v_sz_2486_ = lean_array_size(v___x_2485_);
v___x_2487_ = ((size_t)0ULL);
v___x_2488_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSyntaxParen_spec__0(v_sz_2486_, v___x_2487_, v___x_2485_);
if (!lean_is_scalar(v___x_2488_))
{
lean_object* v_val_2491_; lean_object* v___x_2492_; lean_object* v_syntaxTk_2493_; lean_object* v___x_2494_; 
v_val_2491_ = lean_ctor_get(v___x_2488_, 0);
lean_inc(v_val_2491_);
lean_dec_ref_known(v___x_2488_, 1);
v___x_2492_ = lean_unsigned_to_nat(2u);
v_syntaxTk_2493_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2492_);
v___x_2494_ = l_Lean_Fmt_fmt(v_syntaxTk_2493_, v___y_2475_, v___y_2476_);
if (lean_ptr_tag(v___x_2494_) == 0)
{
lean_object* v_a_2495_; lean_object* v_a_2496_; lean_object* v___x_2497_; 
v_a_2495_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_a_2495_);
v_a_2496_ = lean_ctor_get(v___x_2494_, 1);
lean_inc(v_a_2496_);
lean_dec_ref_known(v___x_2494_, 2);
v___x_2497_ = l_Lean_Fmt_fmt(v___x_2478_, v___y_2475_, v_a_2496_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v_a_2499_; lean_object* v___x_2500_; lean_object* v_colonEqTk_2501_; uint8_t v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_a_2498_);
v_a_2499_ = lean_ctor_get(v___x_2497_, 1);
lean_inc(v_a_2499_);
lean_dec_ref_known(v___x_2497_, 2);
v___x_2500_ = lean_unsigned_to_nat(4u);
v_colonEqTk_2501_ = l_Lean_Syntax_getArg(v_x_2456_, v___x_2500_);
lean_dec(v_x_2456_);
v___x_2502_ = 0;
v___x_2503_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2503_, 0, v___x_2471_);
lean_ctor_set_uint8(v___x_2503_, 1, v___x_2502_);
lean_ctor_set_uint8(v___x_2503_, 2, v___x_2502_);
lean_ctor_set_uint8(v___x_2503_, 3, v___x_2502_);
v___x_2504_ = l_Lean_Fmt_fmt(v_colonEqTk_2501_, v___y_2475_, v_a_2499_);
if (lean_ptr_tag(v___x_2504_) == 0)
{
lean_object* v_a_2505_; lean_object* v_a_2506_; lean_object* v___x_2507_; 
v_a_2505_ = lean_ctor_get(v___x_2504_, 0);
lean_inc(v_a_2505_);
v_a_2506_ = lean_ctor_get(v___x_2504_, 1);
lean_inc(v_a_2506_);
lean_dec_ref_known(v___x_2504_, 2);
v___x_2507_ = l_Lean_Fmt_fmtArray___redArg(v_val_2491_, v___y_2475_, v_a_2506_);
if (lean_ptr_tag(v___x_2507_) == 0)
{
lean_object* v_a_2508_; lean_object* v_a_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; 
v_a_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_a_2508_);
v_a_2509_ = lean_ctor_get(v___x_2507_, 1);
lean_inc(v_a_2509_);
lean_dec_ref_known(v___x_2507_, 2);
v___x_2510_ = lean_mk_empty_array_with_capacity(v___x_2492_);
v___x_2511_ = lean_array_push(v___x_2510_, v_a_2495_);
v___x_2512_ = lean_array_push(v___x_2511_, v_a_2498_);
v___x_2513_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2512_, v___x_2503_);
v___x_2514_ = l_Lean_Fmt_Layouts_fill(v_a_2508_);
lean_dec(v_a_2508_);
v___x_2515_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_2514_);
v___x_2516_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_2513_, v_a_2505_, v___x_2515_, v___x_2502_);
v___x_2517_ = lean_box(0);
if (!lean_is_scalar(v_visibility_x3f_2474_))
{
lean_object* v_val_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2525_; 
v_val_2518_ = lean_ctor_get(v_visibility_x3f_2474_, 0);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_visibility_x3f_2474_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2520_ = v_visibility_x3f_2474_;
v_isShared_2521_ = v_isSharedCheck_2525_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_val_2518_);
lean_dec(v_visibility_x3f_2474_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2525_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v___x_2523_; 
if (v_isShared_2521_ == 0)
{
v___x_2523_ = v___x_2520_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v_val_2518_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
v___y_2460_ = v___y_2473_;
v___y_2461_ = v_a_2509_;
v___y_2462_ = v___y_2475_;
v___y_2463_ = v___x_2517_;
v___y_2464_ = v___x_2516_;
v___y_2465_ = v___x_2523_;
goto v___jp_2459_;
}
}
}
else
{
v___y_2460_ = v___y_2473_;
v___y_2461_ = v_a_2509_;
v___y_2462_ = v___y_2475_;
v___y_2463_ = v___x_2517_;
v___y_2464_ = v___x_2516_;
v___y_2465_ = v___x_2517_;
goto v___jp_2459_;
}
}
else
{
lean_object* v_a_2526_; lean_object* v_a_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2534_; 
lean_dec(v_a_2505_);
lean_dec_ref_known(v___x_2503_, 0);
lean_dec(v_a_2498_);
lean_dec(v_a_2495_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
v_a_2526_ = lean_ctor_get(v___x_2507_, 0);
v_a_2527_ = lean_ctor_get(v___x_2507_, 1);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2507_);
if (v_isSharedCheck_2534_ == 0)
{
v___x_2529_ = v___x_2507_;
v_isShared_2530_ = v_isSharedCheck_2534_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_a_2527_);
lean_inc(v_a_2526_);
lean_dec(v___x_2507_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2534_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v___x_2532_; 
if (v_isShared_2530_ == 0)
{
v___x_2532_ = v___x_2529_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_a_2526_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v_a_2527_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
return v___x_2532_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_2503_, 0);
lean_dec(v_a_2498_);
lean_dec(v_a_2495_);
lean_dec(v_val_2491_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
return v___x_2504_;
}
}
else
{
lean_dec(v_a_2495_);
lean_dec(v_val_2491_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
lean_dec(v_x_2456_);
return v___x_2497_;
}
}
else
{
lean_dec(v_val_2491_);
lean_dec(v___x_2478_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
lean_dec(v_x_2456_);
return v___x_2494_;
}
}
else
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
lean_dec(v___x_2478_);
lean_dec(v_visibility_x3f_2474_);
lean_dec(v___y_2473_);
lean_dec(v_x_2456_);
v___x_2489_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2489_);
lean_ctor_set(v___x_2490_, 1, v___y_2476_);
return v___x_2490_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntaxAbbrev___boxed(lean_object* v_x_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l_Lean_Fmt_fmtSyntaxAbbrev(v_x_2564_, v_a_2565_, v_a_2566_);
lean_dec_ref(v_a_2565_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1(){
_start:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2574_ = l_Lean_Fmt_fmtAttribute;
v___x_2575_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxAbbrev___closed__1));
v___x_2576_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___closed__1));
v___x_2577_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntaxAbbrev___boxed), 3, 0);
v___x_2578_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2574_, v___x_2575_, v___x_2576_, v___x_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1___boxed(lean_object* v_a_2579_){
_start:
{
lean_object* v_res_2580_; 
v_res_2580_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1();
return v_res_2580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth(lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_Lean_Fmt_fmtAtomic(v_a_2581_, v_a_2582_, v_a_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorBoth___boxed(lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Lean_Fmt_fmtCatBehaviorBoth(v_a_2585_, v_a_2586_, v_a_2587_);
lean_dec_ref(v_a_2586_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1(){
_start:
{
lean_object* v___f_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___f_2601_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_2602_ = l_Lean_Fmt_fmtAttribute;
v___x_2603_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__1));
v___x_2604_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___closed__3));
v___x_2605_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2602_, v___x_2603_, v___x_2604_, v___f_2601_);
return v___x_2605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1___boxed(lean_object* v_a_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1();
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol(lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_){
_start:
{
lean_object* v___x_2611_; 
v___x_2611_ = l_Lean_Fmt_fmtAtomic(v_a_2608_, v_a_2609_, v_a_2610_);
return v___x_2611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCatBehaviorSymbol___boxed(lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_){
_start:
{
lean_object* v_res_2615_; 
v_res_2615_ = l_Lean_Fmt_fmtCatBehaviorSymbol(v_a_2612_, v_a_2613_, v_a_2614_);
lean_dec_ref(v_a_2613_);
return v_res_2615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1(){
_start:
{
lean_object* v___f_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___f_2628_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1___closed__0));
v___x_2629_ = l_Lean_Fmt_fmtAttribute;
v___x_2630_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__1));
v___x_2631_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___closed__3));
v___x_2632_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2629_, v___x_2630_, v___x_2631_, v___f_2628_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1___boxed(lean_object* v_a_2633_){
_start:
{
lean_object* v_res_2634_; 
v_res_2634_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1();
return v_res_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat(lean_object* v_x_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v___x_2644_; uint8_t v___x_2645_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v_lbTk_x3f_2717_; lean_object* v_behaviorTk_x3f_2718_; lean_object* v_colonEqTk_x3f_2719_; lean_object* v_behavior_x3f_2720_; lean_object* v_rbTk_x3f_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; 
v___x_2644_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1));
lean_inc(v_x_2641_);
v___x_2645_ = l_Lean_Syntax_isOfKind(v_x_2641_, v___x_2644_);
if (v___x_2645_ == 0)
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
lean_dec(v_x_2641_);
v___x_2733_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2733_);
lean_ctor_set(v___x_2734_, 1, v_a_2643_);
return v___x_2734_;
}
else
{
lean_object* v___x_2735_; lean_object* v_docComment_x3f_2737_; lean_object* v___y_2738_; lean_object* v___y_2739_; lean_object* v___x_2767_; uint8_t v___x_2768_; 
v___x_2735_ = lean_unsigned_to_nat(0u);
v___x_2767_ = l_Lean_Syntax_getArg(v_x_2641_, v___x_2735_);
v___x_2768_ = l_Lean_Syntax_isNone(v___x_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2769_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2767_);
v___x_2770_ = l_Lean_Syntax_matchesNull(v___x_2767_, v___x_2769_);
if (v___x_2770_ == 0)
{
lean_object* v___x_2771_; lean_object* v___x_2772_; 
lean_dec(v___x_2767_);
lean_dec(v_x_2641_);
v___x_2771_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
lean_ctor_set(v___x_2772_, 1, v_a_2643_);
return v___x_2772_;
}
else
{
lean_object* v_docComment_x3f_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; 
v_docComment_x3f_2773_ = l_Lean_Syntax_getArg(v___x_2767_, v___x_2735_);
lean_dec(v___x_2767_);
v___x_2774_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_2773_);
v___x_2775_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2773_, v___x_2774_);
if (v___x_2775_ == 0)
{
lean_object* v___x_2776_; lean_object* v___x_2777_; 
lean_dec(v_docComment_x3f_2773_);
lean_dec(v_x_2641_);
v___x_2776_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2777_, 0, v___x_2776_);
lean_ctor_set(v___x_2777_, 1, v_a_2643_);
return v___x_2777_;
}
else
{
lean_object* v___x_2778_; 
v___x_2778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2778_, 0, v_docComment_x3f_2773_);
v_docComment_x3f_2737_ = v___x_2778_;
v___y_2738_ = v_a_2642_;
v___y_2739_ = v_a_2643_;
goto v___jp_2736_;
}
}
}
else
{
lean_object* v___x_2779_; 
lean_dec(v___x_2767_);
v___x_2779_ = lean_box(0);
v_docComment_x3f_2737_ = v___x_2779_;
v___y_2738_ = v_a_2642_;
v___y_2739_ = v_a_2643_;
goto v___jp_2736_;
}
v___jp_2736_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v___x_2743_; 
v___x_2740_ = lean_unsigned_to_nat(2u);
v___x_2741_ = l_Lean_Syntax_getArg(v_x_2641_, v___x_2740_);
v___x_2742_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_2741_);
v___x_2743_ = l_Lean_Syntax_isOfKind(v___x_2741_, v___x_2742_);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
lean_dec(v___x_2741_);
lean_dec(v_docComment_x3f_2737_);
lean_dec(v_x_2641_);
v___x_2744_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2744_);
lean_ctor_set(v___x_2745_, 1, v___y_2739_);
return v___x_2745_;
}
else
{
lean_object* v___x_2746_; lean_object* v_declareSyntaxCatTk_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; uint8_t v___x_2750_; 
v___x_2746_ = lean_unsigned_to_nat(1u);
v_declareSyntaxCatTk_2747_ = l_Lean_Syntax_getArg(v_x_2641_, v___x_2746_);
v___x_2748_ = lean_unsigned_to_nat(3u);
v___x_2749_ = l_Lean_Syntax_getArg(v_x_2641_, v___x_2748_);
lean_dec(v_x_2641_);
v___x_2750_ = l_Lean_Syntax_isNone(v___x_2749_);
if (v___x_2750_ == 0)
{
lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2749_);
v___x_2752_ = l_Lean_Syntax_matchesNull(v___x_2749_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; lean_object* v___x_2754_; 
lean_dec(v___x_2749_);
lean_dec(v_declareSyntaxCatTk_2747_);
lean_dec(v___x_2741_);
lean_dec(v_docComment_x3f_2737_);
v___x_2753_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2753_);
lean_ctor_set(v___x_2754_, 1, v___y_2739_);
return v___x_2754_;
}
else
{
lean_object* v_lbTk_x3f_2755_; lean_object* v_behaviorTk_x3f_2756_; lean_object* v_colonEqTk_x3f_2757_; lean_object* v_behavior_x3f_2758_; lean_object* v___x_2759_; lean_object* v_rbTk_x3f_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v_lbTk_x3f_2755_ = l_Lean_Syntax_getArg(v___x_2749_, v___x_2735_);
v_behaviorTk_x3f_2756_ = l_Lean_Syntax_getArg(v___x_2749_, v___x_2746_);
v_colonEqTk_x3f_2757_ = l_Lean_Syntax_getArg(v___x_2749_, v___x_2740_);
v_behavior_x3f_2758_ = l_Lean_Syntax_getArg(v___x_2749_, v___x_2748_);
v___x_2759_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_2760_ = l_Lean_Syntax_getArg(v___x_2749_, v___x_2759_);
lean_dec(v___x_2749_);
v___x_2761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2761_, 0, v_lbTk_x3f_2755_);
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v_behaviorTk_x3f_2756_);
v___x_2763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2763_, 0, v_colonEqTk_x3f_2757_);
v___x_2764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2764_, 0, v_behavior_x3f_2758_);
v___x_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2765_, 0, v_rbTk_x3f_2760_);
v___y_2713_ = v___x_2741_;
v___y_2714_ = v_docComment_x3f_2737_;
v___y_2715_ = v_declareSyntaxCatTk_2747_;
v___y_2716_ = v___x_2740_;
v_lbTk_x3f_2717_ = v___x_2761_;
v_behaviorTk_x3f_2718_ = v___x_2762_;
v_colonEqTk_x3f_2719_ = v___x_2763_;
v_behavior_x3f_2720_ = v___x_2764_;
v_rbTk_x3f_2721_ = v___x_2765_;
v___y_2722_ = v___y_2738_;
v___y_2723_ = v___y_2739_;
goto v___jp_2712_;
}
}
else
{
lean_object* v___x_2766_; 
lean_dec(v___x_2749_);
v___x_2766_ = lean_box(0);
v___y_2713_ = v___x_2741_;
v___y_2714_ = v_docComment_x3f_2737_;
v___y_2715_ = v_declareSyntaxCatTk_2747_;
v___y_2716_ = v___x_2740_;
v_lbTk_x3f_2717_ = v___x_2766_;
v_behaviorTk_x3f_2718_ = v___x_2766_;
v_colonEqTk_x3f_2719_ = v___x_2766_;
v_behavior_x3f_2720_ = v___x_2766_;
v_rbTk_x3f_2721_ = v___x_2766_;
v___y_2722_ = v___y_2738_;
v___y_2723_ = v___y_2739_;
goto v___jp_2712_;
}
}
}
}
v___jp_2646_:
{
lean_object* v___x_2658_; 
v___x_2658_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_2647_, v___y_2651_, v___y_2656_, v___y_2657_, v___y_2648_, v___y_2650_, v___y_2649_);
if (lean_ptr_tag(v___x_2658_) == 0)
{
lean_object* v_a_2659_; lean_object* v_a_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2679_; 
v_a_2659_ = lean_ctor_get(v___x_2658_, 0);
v_a_2660_ = lean_ctor_get(v___x_2658_, 1);
v_isSharedCheck_2679_ = !lean_is_exclusive(v___x_2658_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2662_ = v___x_2658_;
v_isShared_2663_ = v_isSharedCheck_2679_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_a_2660_);
lean_inc(v_a_2659_);
lean_dec(v___x_2658_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2679_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2677_; 
v___x_2664_ = lean_unsigned_to_nat(3u);
v___x_2665_ = lean_mk_empty_array_with_capacity(v___x_2664_);
v___x_2666_ = lean_array_push(v___x_2665_, v___y_2653_);
v___x_2667_ = lean_array_push(v___x_2666_, v___y_2652_);
v___x_2668_ = lean_array_push(v___x_2667_, v_a_2659_);
v___x_2669_ = 0;
v___x_2670_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2670_, 0, v___x_2645_);
lean_ctor_set_uint8(v___x_2670_, 1, v___x_2669_);
lean_ctor_set_uint8(v___x_2670_, 2, v___x_2669_);
lean_ctor_set_uint8(v___x_2670_, 3, v___x_2669_);
v___x_2671_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2668_, v___x_2670_);
v___x_2672_ = lean_mk_empty_array_with_capacity(v___y_2655_);
v___x_2673_ = lean_array_push(v___x_2672_, v___y_2654_);
v___x_2674_ = lean_array_push(v___x_2673_, v___x_2671_);
v___x_2675_ = l_Lean_Fmt_Layouts_lines(v___x_2674_);
lean_dec_ref(v___x_2674_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 0, v___x_2675_);
v___x_2677_ = v___x_2662_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v_a_2660_);
v___x_2677_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
return v___x_2677_;
}
}
}
else
{
lean_dec_ref(v___y_2654_);
lean_dec_ref(v___y_2653_);
lean_dec_ref(v___y_2652_);
return v___x_2658_;
}
}
v___jp_2680_:
{
lean_object* v___x_2692_; 
v___x_2692_ = l_Lean_Fmt_fmt_x3f(v___y_2691_, v___y_2685_, v___y_2684_);
if (lean_ptr_tag(v___x_2692_) == 0)
{
lean_object* v_a_2693_; lean_object* v_a_2694_; lean_object* v___x_2695_; 
v_a_2693_ = lean_ctor_get(v___x_2692_, 0);
lean_inc(v_a_2693_);
v_a_2694_ = lean_ctor_get(v___x_2692_, 1);
lean_inc(v_a_2694_);
lean_dec_ref_known(v___x_2692_, 2);
v___x_2695_ = l_Lean_Fmt_fmt(v___y_2687_, v___y_2685_, v_a_2694_);
if (lean_ptr_tag(v___x_2695_) == 0)
{
lean_object* v_a_2696_; lean_object* v_a_2697_; lean_object* v___x_2698_; 
v_a_2696_ = lean_ctor_get(v___x_2695_, 0);
lean_inc(v_a_2696_);
v_a_2697_ = lean_ctor_get(v___x_2695_, 1);
lean_inc(v_a_2697_);
lean_dec_ref_known(v___x_2695_, 2);
v___x_2698_ = l_Lean_Fmt_fmt(v___y_2683_, v___y_2685_, v_a_2697_);
if (lean_ptr_tag(v___x_2698_) == 0)
{
if (!lean_is_scalar(v___y_2688_))
{
lean_object* v_a_2702_; lean_object* v_a_2703_; lean_object* v_val_2704_; lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_2711_; 
v_a_2702_ = lean_ctor_get(v___x_2698_, 0);
lean_inc(v_a_2702_);
v_a_2703_ = lean_ctor_get(v___x_2698_, 1);
lean_inc(v_a_2703_);
lean_dec_ref_known(v___x_2698_, 2);
v_val_2704_ = lean_ctor_get(v___y_2688_, 0);
v_isSharedCheck_2711_ = !lean_is_exclusive(v___y_2688_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2706_ = v___y_2688_;
v_isShared_2707_ = v_isSharedCheck_2711_;
goto v_resetjp_2705_;
}
else
{
lean_inc(v_val_2704_);
lean_dec(v___y_2688_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_2711_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
lean_object* v___x_2709_; 
if (v_isShared_2707_ == 0)
{
v___x_2709_ = v___x_2706_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v_val_2704_);
v___x_2709_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
v___y_2647_ = v___y_2681_;
v___y_2648_ = v___y_2682_;
v___y_2649_ = v_a_2703_;
v___y_2650_ = v___y_2685_;
v___y_2651_ = v___y_2686_;
v___y_2652_ = v_a_2702_;
v___y_2653_ = v_a_2696_;
v___y_2654_ = v_a_2693_;
v___y_2655_ = v___y_2690_;
v___y_2656_ = v___y_2689_;
v___y_2657_ = v___x_2709_;
goto v___jp_2646_;
}
}
}
else
{
lean_object* v_a_2699_; lean_object* v_a_2700_; lean_object* v___x_2701_; 
v_a_2699_ = lean_ctor_get(v___x_2698_, 0);
lean_inc(v_a_2699_);
v_a_2700_ = lean_ctor_get(v___x_2698_, 1);
lean_inc(v_a_2700_);
lean_dec_ref_known(v___x_2698_, 2);
v___x_2701_ = lean_box(0);
v___y_2647_ = v___y_2681_;
v___y_2648_ = v___y_2682_;
v___y_2649_ = v_a_2700_;
v___y_2650_ = v___y_2685_;
v___y_2651_ = v___y_2686_;
v___y_2652_ = v_a_2699_;
v___y_2653_ = v_a_2696_;
v___y_2654_ = v_a_2693_;
v___y_2655_ = v___y_2690_;
v___y_2656_ = v___y_2689_;
v___y_2657_ = v___x_2701_;
goto v___jp_2646_;
}
}
else
{
lean_dec(v_a_2696_);
lean_dec(v_a_2693_);
lean_dec(v___y_2689_);
lean_dec(v___y_2688_);
lean_dec(v___y_2686_);
lean_dec(v___y_2682_);
lean_dec(v___y_2681_);
return v___x_2698_;
}
}
else
{
lean_dec(v_a_2693_);
lean_dec(v___y_2689_);
lean_dec(v___y_2688_);
lean_dec(v___y_2686_);
lean_dec(v___y_2683_);
lean_dec(v___y_2682_);
lean_dec(v___y_2681_);
return v___x_2695_;
}
}
else
{
lean_dec(v___y_2689_);
lean_dec(v___y_2688_);
lean_dec(v___y_2687_);
lean_dec(v___y_2686_);
lean_dec(v___y_2683_);
lean_dec(v___y_2682_);
lean_dec(v___y_2681_);
return v___x_2692_;
}
}
v___jp_2712_:
{
if (!lean_is_scalar(v___y_2714_))
{
lean_object* v_val_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2732_; 
v_val_2725_ = lean_ctor_get(v___y_2714_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___y_2714_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2727_ = v___y_2714_;
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_val_2725_);
lean_dec(v___y_2714_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2730_; 
if (v_isShared_2728_ == 0)
{
v___x_2730_ = v___x_2727_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v_val_2725_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
v___y_2681_ = v_lbTk_x3f_2717_;
v___y_2682_ = v_rbTk_x3f_2721_;
v___y_2683_ = v___y_2713_;
v___y_2684_ = v___y_2723_;
v___y_2685_ = v___y_2722_;
v___y_2686_ = v_behaviorTk_x3f_2718_;
v___y_2687_ = v___y_2715_;
v___y_2688_ = v_behavior_x3f_2720_;
v___y_2689_ = v_colonEqTk_x3f_2719_;
v___y_2690_ = v___y_2716_;
v___y_2691_ = v___x_2730_;
goto v___jp_2680_;
}
}
}
else
{
lean_object* v___x_2724_; 
v___x_2724_ = lean_box(0);
v___y_2681_ = v_lbTk_x3f_2717_;
v___y_2682_ = v_rbTk_x3f_2721_;
v___y_2683_ = v___y_2713_;
v___y_2684_ = v___y_2723_;
v___y_2685_ = v___y_2722_;
v___y_2686_ = v_behaviorTk_x3f_2718_;
v___y_2687_ = v___y_2715_;
v___y_2688_ = v_behavior_x3f_2720_;
v___y_2689_ = v_colonEqTk_x3f_2719_;
v___y_2690_ = v___y_2716_;
v___y_2691_ = v___x_2724_;
goto v___jp_2680_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareSyntaxCat___boxed(lean_object* v_x_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_){
_start:
{
lean_object* v_res_2783_; 
v_res_2783_ = l_Lean_Fmt_fmtDeclareSyntaxCat(v_x_2780_, v_a_2781_, v_a_2782_);
lean_dec_ref(v_a_2781_);
return v_res_2783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1(){
_start:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; 
v___x_2790_ = l_Lean_Fmt_fmtAttribute;
v___x_2791_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareSyntaxCat___closed__1));
v___x_2792_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___closed__1));
v___x_2793_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareSyntaxCat___boxed), 3, 0);
v___x_2794_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2790_, v___x_2791_, v___x_2792_, v___x_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1___boxed(lean_object* v_a_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1();
return v_res_2796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg(lean_object* v_x_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v_id_x3f_2835_; lean_object* v_colonTk_x3f_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___x_2850_; uint8_t v___x_2851_; 
v___x_2850_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
lean_inc(v_x_2803_);
v___x_2851_ = l_Lean_Syntax_isOfKind(v_x_2803_, v___x_2850_);
if (v___x_2851_ == 0)
{
lean_object* v___x_2852_; lean_object* v___x_2853_; 
lean_dec(v_x_2803_);
v___x_2852_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2852_);
lean_ctor_set(v___x_2853_, 1, v_a_2805_);
return v___x_2853_;
}
else
{
lean_object* v___x_2854_; lean_object* v___x_2855_; uint8_t v___x_2856_; 
v___x_2854_ = lean_unsigned_to_nat(0u);
v___x_2855_ = l_Lean_Syntax_getArg(v_x_2803_, v___x_2854_);
v___x_2856_ = l_Lean_Syntax_isNone(v___x_2855_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; uint8_t v___x_2858_; 
v___x_2857_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_2855_);
v___x_2858_ = l_Lean_Syntax_matchesNull(v___x_2855_, v___x_2857_);
if (v___x_2858_ == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
lean_dec(v___x_2855_);
lean_dec(v_x_2803_);
v___x_2859_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set(v___x_2860_, 1, v_a_2805_);
return v___x_2860_;
}
else
{
lean_object* v_id_x3f_2861_; lean_object* v___x_2862_; uint8_t v___x_2863_; 
v_id_x3f_2861_ = l_Lean_Syntax_getArg(v___x_2855_, v___x_2854_);
v___x_2862_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_id_x3f_2861_);
v___x_2863_ = l_Lean_Syntax_isOfKind(v_id_x3f_2861_, v___x_2862_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; lean_object* v___x_2865_; 
lean_dec(v_id_x3f_2861_);
lean_dec(v___x_2855_);
lean_dec(v_x_2803_);
v___x_2864_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2864_);
lean_ctor_set(v___x_2865_, 1, v_a_2805_);
return v___x_2865_;
}
else
{
lean_object* v___x_2866_; lean_object* v_colonTk_x3f_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2866_ = lean_unsigned_to_nat(1u);
v_colonTk_x3f_2867_ = l_Lean_Syntax_getArg(v___x_2855_, v___x_2866_);
lean_dec(v___x_2855_);
v___x_2868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2868_, 0, v_id_x3f_2861_);
v___x_2869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2869_, 0, v_colonTk_x3f_2867_);
v_id_x3f_2835_ = v___x_2868_;
v_colonTk_x3f_2836_ = v___x_2869_;
v___y_2837_ = v_a_2804_;
v___y_2838_ = v_a_2805_;
goto v___jp_2834_;
}
}
}
else
{
lean_object* v___x_2870_; 
lean_dec(v___x_2855_);
v___x_2870_ = lean_box(0);
v_id_x3f_2835_ = v___x_2870_;
v_colonTk_x3f_2836_ = v___x_2870_;
v___y_2837_ = v_a_2804_;
v___y_2838_ = v_a_2805_;
goto v___jp_2834_;
}
}
v___jp_2806_:
{
lean_object* v___x_2812_; 
v___x_2812_ = l_Lean_Fmt_fmt_x3f(v___y_2811_, v___y_2809_, v___y_2808_);
if (lean_ptr_tag(v___x_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v_a_2814_; lean_object* v___x_2815_; 
v_a_2813_ = lean_ctor_get(v___x_2812_, 0);
lean_inc(v_a_2813_);
v_a_2814_ = lean_ctor_get(v___x_2812_, 1);
lean_inc(v_a_2814_);
lean_dec_ref_known(v___x_2812_, 2);
v___x_2815_ = l_Lean_Fmt_fmt_x3f(v___y_2810_, v___y_2809_, v_a_2814_);
if (lean_ptr_tag(v___x_2815_) == 0)
{
lean_object* v_a_2816_; lean_object* v_a_2817_; lean_object* v___x_2818_; 
v_a_2816_ = lean_ctor_get(v___x_2815_, 0);
lean_inc(v_a_2816_);
v_a_2817_ = lean_ctor_get(v___x_2815_, 1);
lean_inc(v_a_2817_);
lean_dec_ref_known(v___x_2815_, 2);
v___x_2818_ = l_Lean_Fmt_fmt(v___y_2807_, v___y_2809_, v_a_2817_);
if (lean_ptr_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v_a_2820_; lean_object* v___x_2822_; uint8_t v_isShared_2823_; uint8_t v_isSharedCheck_2833_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 0);
v_a_2820_ = lean_ctor_get(v___x_2818_, 1);
v_isSharedCheck_2833_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2822_ = v___x_2818_;
v_isShared_2823_ = v_isSharedCheck_2833_;
goto v_resetjp_2821_;
}
else
{
lean_inc(v_a_2820_);
lean_inc(v_a_2819_);
lean_dec(v___x_2818_);
v___x_2822_ = lean_box(0);
v_isShared_2823_ = v_isSharedCheck_2833_;
goto v_resetjp_2821_;
}
v_resetjp_2821_:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2831_; 
v___x_2824_ = lean_unsigned_to_nat(3u);
v___x_2825_ = lean_mk_empty_array_with_capacity(v___x_2824_);
v___x_2826_ = lean_array_push(v___x_2825_, v_a_2813_);
v___x_2827_ = lean_array_push(v___x_2826_, v_a_2816_);
v___x_2828_ = lean_array_push(v___x_2827_, v_a_2819_);
v___x_2829_ = l_Lean_Fmt_Layouts_atomicInfixOperator(v___x_2828_);
lean_dec_ref(v___x_2828_);
if (v_isShared_2823_ == 0)
{
lean_ctor_set(v___x_2822_, 0, v___x_2829_);
v___x_2831_ = v___x_2822_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2829_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_a_2820_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
}
else
{
lean_dec(v_a_2816_);
lean_dec(v_a_2813_);
return v___x_2818_;
}
}
else
{
lean_dec(v_a_2813_);
lean_dec(v___y_2807_);
return v___x_2815_;
}
}
else
{
lean_dec(v___y_2810_);
lean_dec(v___y_2807_);
return v___x_2812_;
}
}
v___jp_2834_:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2839_ = lean_unsigned_to_nat(1u);
v___x_2840_ = l_Lean_Syntax_getArg(v_x_2803_, v___x_2839_);
lean_dec(v_x_2803_);
if (!lean_is_scalar(v_id_x3f_2835_))
{
lean_object* v_val_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2849_; 
v_val_2842_ = lean_ctor_get(v_id_x3f_2835_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v_id_x3f_2835_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2844_ = v_id_x3f_2835_;
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_val_2842_);
lean_dec(v_id_x3f_2835_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2847_; 
if (v_isShared_2845_ == 0)
{
v___x_2847_ = v___x_2844_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_val_2842_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
v___y_2807_ = v___x_2840_;
v___y_2808_ = v___y_2838_;
v___y_2809_ = v___y_2837_;
v___y_2810_ = v_colonTk_x3f_2836_;
v___y_2811_ = v___x_2847_;
goto v___jp_2806_;
}
}
}
else
{
lean_object* v___x_2841_; 
v___x_2841_ = lean_box(0);
v___y_2807_ = v___x_2840_;
v___y_2808_ = v___y_2838_;
v___y_2809_ = v___y_2837_;
v___y_2810_ = v_colonTk_x3f_2836_;
v___y_2811_ = v___x_2841_;
goto v___jp_2806_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroArg___boxed(lean_object* v_x_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v_res_2874_; 
v_res_2874_ = l_Lean_Fmt_fmtMacroArg(v_x_2871_, v_a_2872_, v_a_2873_);
lean_dec_ref(v_a_2872_);
return v_res_2874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1(){
_start:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; 
v___x_2881_ = l_Lean_Fmt_fmtAttribute;
v___x_2882_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
v___x_2883_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___closed__1));
v___x_2884_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroArg___boxed), 3, 0);
v___x_2885_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2881_, v___x_2882_, v___x_2883_, v___x_2884_);
return v___x_2885_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1___boxed(lean_object* v_a_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1();
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs(lean_object* v_x_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_){
_start:
{
lean_object* v___x_2897_; uint8_t v___x_2898_; 
v___x_2897_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
lean_inc(v_x_2894_);
v___x_2898_ = l_Lean_Syntax_isOfKind(v_x_2894_, v___x_2897_);
if (v___x_2898_ == 0)
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
lean_dec(v_x_2894_);
v___x_2899_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
lean_ctor_set(v___x_2900_, 1, v_a_2896_);
return v___x_2900_;
}
else
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; 
v___x_2901_ = lean_unsigned_to_nat(0u);
v___x_2902_ = l_Lean_Syntax_getArg(v_x_2894_, v___x_2901_);
lean_dec(v_x_2894_);
v___x_2903_ = l_Lean_Fmt_fmt(v___x_2902_, v_a_2895_, v_a_2896_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v_a_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2913_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
v_a_2905_ = lean_ctor_get(v___x_2903_, 1);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2907_ = v___x_2903_;
v_isShared_2908_ = v_isSharedCheck_2913_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_a_2905_);
lean_inc(v_a_2904_);
lean_dec(v___x_2903_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2913_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2909_; lean_object* v___x_2911_; 
v___x_2909_ = l_Lean_Fmt_TaggedDoc_withPosition(v_a_2904_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 0, v___x_2909_);
v___x_2911_ = v___x_2907_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v___x_2909_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_a_2905_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
else
{
return v___x_2903_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacroRhs___boxed(lean_object* v_x_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_Lean_Fmt_fmtMacroRhs(v_x_2914_, v_a_2915_, v_a_2916_);
lean_dec_ref(v_a_2915_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1(){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; 
v___x_2924_ = l_Lean_Fmt_fmtAttribute;
v___x_2925_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
v___x_2926_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___closed__1));
v___x_2927_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacroRhs___boxed), 3, 0);
v___x_2928_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2924_, v___x_2925_, v___x_2926_, v___x_2927_);
return v___x_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1___boxed(lean_object* v_a_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1();
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(size_t v_sz_2931_, size_t v_i_2932_, lean_object* v_bs_2933_){
_start:
{
uint8_t v___x_2934_; 
v___x_2934_ = lean_usize_dec_lt(v_i_2932_, v_sz_2931_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2935_, 0, v_bs_2933_);
return v___x_2935_;
}
else
{
lean_object* v_v_2936_; lean_object* v___x_2937_; uint8_t v___x_2938_; 
v_v_2936_ = lean_array_uget(v_bs_2933_, v_i_2932_);
v___x_2937_ = ((lean_object*)(l_Lean_Fmt_fmtMacroArg___closed__1));
lean_inc(v_v_2936_);
v___x_2938_ = l_Lean_Syntax_isOfKind(v_v_2936_, v___x_2937_);
if (v___x_2938_ == 0)
{
lean_object* v___x_2939_; 
lean_dec(v_v_2936_);
lean_dec_ref(v_bs_2933_);
v___x_2939_ = lean_box(0);
return v___x_2939_;
}
else
{
lean_object* v___x_2940_; lean_object* v_bs_x27_2941_; size_t v___x_2942_; size_t v___x_2943_; lean_object* v___x_2944_; 
v___x_2940_ = lean_unsigned_to_nat(0u);
v_bs_x27_2941_ = lean_array_uset(v_bs_2933_, v_i_2932_, v___x_2940_);
v___x_2942_ = ((size_t)1ULL);
v___x_2943_ = lean_usize_add(v_i_2932_, v___x_2942_);
v___x_2944_ = lean_array_uset(v_bs_x27_2941_, v_i_2932_, v_v_2936_);
v_i_2932_ = v___x_2943_;
v_bs_2933_ = v___x_2944_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0___boxed(lean_object* v_sz_2946_, lean_object* v_i_2947_, lean_object* v_bs_2948_){
_start:
{
size_t v_sz_boxed_2949_; size_t v_i_boxed_2950_; lean_object* v_res_2951_; 
v_sz_boxed_2949_ = lean_unbox_usize(v_sz_2946_);
lean_dec(v_sz_2946_);
v_i_boxed_2950_ = lean_unbox_usize(v_i_2947_);
lean_dec(v_i_2947_);
v_res_2951_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_boxed_2949_, v_i_boxed_2950_, v_bs_2948_);
return v_res_2951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro(lean_object* v_x_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___x_3066_; uint8_t v___x_3067_; 
v___x_3066_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__1));
lean_inc(v_x_2964_);
v___x_3067_ = l_Lean_Syntax_isOfKind(v_x_2964_, v___x_3066_);
if (v___x_3067_ == 0)
{
lean_object* v___x_3068_; lean_object* v___x_3069_; 
lean_dec(v_x_2964_);
v___x_3068_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3069_, 0, v___x_3068_);
lean_ctor_set(v___x_3069_, 1, v_a_2966_);
return v___x_3069_;
}
else
{
lean_object* v___x_3070_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v_namedPrio_x3f_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v_namedName_x3f_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v_prec_x3f_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v_attributes_x3f_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v_docComment_x3f_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___x_3070_ = lean_unsigned_to_nat(0u);
v___x_3213_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3070_);
v___x_3214_ = l_Lean_Syntax_isNone(v___x_3213_);
if (v___x_3214_ == 0)
{
lean_object* v___x_3215_; uint8_t v___x_3216_; 
v___x_3215_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3213_);
v___x_3216_ = l_Lean_Syntax_matchesNull(v___x_3213_, v___x_3215_);
if (v___x_3216_ == 0)
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
lean_dec(v___x_3213_);
lean_dec(v_x_2964_);
v___x_3217_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
lean_ctor_set(v___x_3218_, 1, v_a_2966_);
return v___x_3218_;
}
else
{
lean_object* v_docComment_x3f_3219_; lean_object* v___x_3220_; uint8_t v___x_3221_; 
v_docComment_x3f_3219_ = l_Lean_Syntax_getArg(v___x_3213_, v___x_3070_);
lean_dec(v___x_3213_);
v___x_3220_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3219_);
v___x_3221_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3219_, v___x_3220_);
if (v___x_3221_ == 0)
{
lean_object* v___x_3222_; lean_object* v___x_3223_; 
lean_dec(v_docComment_x3f_3219_);
lean_dec(v_x_2964_);
v___x_3222_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3223_, 0, v___x_3222_);
lean_ctor_set(v___x_3223_, 1, v_a_2966_);
return v___x_3223_;
}
else
{
lean_object* v___x_3224_; 
v___x_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3224_, 0, v_docComment_x3f_3219_);
v_docComment_x3f_3197_ = v___x_3224_;
v___y_3198_ = v_a_2965_;
v___y_3199_ = v_a_2966_;
goto v___jp_3196_;
}
}
}
else
{
lean_object* v___x_3225_; 
lean_dec(v___x_3213_);
v___x_3225_ = lean_box(0);
v_docComment_x3f_3197_ = v___x_3225_;
v___y_3198_ = v_a_2965_;
v___y_3199_ = v_a_2966_;
goto v___jp_3196_;
}
v___jp_3071_:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; size_t v_sz_3087_; size_t v___x_3088_; lean_object* v___x_3089_; 
v___x_3084_ = lean_unsigned_to_nat(7u);
v___x_3085_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3084_);
v___x_3086_ = l_Lean_Syntax_getArgs(v___x_3085_);
lean_dec(v___x_3085_);
v_sz_3087_ = lean_array_size(v___x_3086_);
v___x_3088_ = ((size_t)0ULL);
v___x_3089_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_3087_, v___x_3088_, v___x_3086_);
if (!lean_is_scalar(v___x_3089_))
{
lean_object* v_val_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; uint8_t v___x_3096_; 
v_val_3092_ = lean_ctor_get(v___x_3089_, 0);
lean_inc(v_val_3092_);
lean_dec_ref_known(v___x_3089_, 1);
v___x_3093_ = lean_unsigned_to_nat(8u);
v___x_3094_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3093_);
lean_dec(v_x_2964_);
v___x_3095_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__3));
lean_inc(v___x_3094_);
v___x_3096_ = l_Lean_Syntax_isOfKind(v___x_3094_, v___x_3095_);
if (v___x_3096_ == 0)
{
lean_object* v___x_3097_; lean_object* v___x_3098_; 
lean_dec(v___x_3094_);
lean_dec(v_val_3092_);
lean_dec(v_namedPrio_x3f_3081_);
lean_dec(v___y_3080_);
lean_dec(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec(v___y_3075_);
lean_dec(v___y_3073_);
lean_dec(v___y_3072_);
v___x_3097_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3098_, 0, v___x_3097_);
lean_ctor_set(v___x_3098_, 1, v___y_3083_);
return v___x_3098_;
}
else
{
lean_object* v___x_3099_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v___x_3099_ = l_Lean_Syntax_getArg(v___x_3094_, v___y_3077_);
v___x_3100_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_3099_);
v___x_3101_ = l_Lean_Syntax_isOfKind(v___x_3099_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; lean_object* v___x_3103_; 
lean_dec(v___x_3099_);
lean_dec(v___x_3094_);
lean_dec(v_val_3092_);
lean_dec(v_namedPrio_x3f_3081_);
lean_dec(v___y_3080_);
lean_dec(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec(v___y_3075_);
lean_dec(v___y_3073_);
lean_dec(v___y_3072_);
v___x_3102_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3102_);
lean_ctor_set(v___x_3103_, 1, v___y_3083_);
return v___x_3103_;
}
else
{
lean_object* v___x_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3104_ = l_Lean_Syntax_getArg(v___x_3094_, v___y_3076_);
v___x_3105_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRhs___closed__1));
lean_inc(v___x_3104_);
v___x_3106_ = l_Lean_Syntax_isOfKind(v___x_3104_, v___x_3105_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; lean_object* v___x_3108_; 
lean_dec(v___x_3104_);
lean_dec(v___x_3099_);
lean_dec(v___x_3094_);
lean_dec(v_val_3092_);
lean_dec(v_namedPrio_x3f_3081_);
lean_dec(v___y_3080_);
lean_dec(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec(v___y_3075_);
lean_dec(v___y_3073_);
lean_dec(v___y_3072_);
v___x_3107_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3107_);
lean_ctor_set(v___x_3108_, 1, v___y_3083_);
return v___x_3108_;
}
else
{
lean_object* v_colonTk_3109_; lean_object* v_darrowTk_3110_; 
v_colonTk_3109_ = l_Lean_Syntax_getArg(v___x_3094_, v___x_3070_);
v_darrowTk_3110_ = l_Lean_Syntax_getArg(v___x_3094_, v___y_3074_);
lean_dec(v___x_3094_);
if (!lean_is_scalar(v___y_3079_))
{
lean_object* v_val_3112_; lean_object* v___x_3114_; uint8_t v_isShared_3115_; uint8_t v_isSharedCheck_3119_; 
v_val_3112_ = lean_ctor_get(v___y_3079_, 0);
v_isSharedCheck_3119_ = !lean_is_exclusive(v___y_3079_);
if (v_isSharedCheck_3119_ == 0)
{
v___x_3114_ = v___y_3079_;
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
else
{
lean_inc(v_val_3112_);
lean_dec(v___y_3079_);
v___x_3114_ = lean_box(0);
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
v_resetjp_3113_:
{
lean_object* v___x_3117_; 
if (v_isShared_3115_ == 0)
{
v___x_3117_ = v___x_3114_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v_val_3112_);
v___x_3117_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
v___y_3036_ = v___y_3073_;
v___y_3037_ = v___y_3074_;
v___y_3038_ = v___x_3104_;
v___y_3039_ = v___y_3075_;
v___y_3040_ = v___y_3077_;
v___y_3041_ = v_val_3092_;
v___y_3042_ = v___y_3082_;
v___y_3043_ = v_namedPrio_x3f_3081_;
v___y_3044_ = v___y_3072_;
v___y_3045_ = v___y_3083_;
v___y_3046_ = v___x_3099_;
v___y_3047_ = v___y_3078_;
v___y_3048_ = v_colonTk_3109_;
v___y_3049_ = v_darrowTk_3110_;
v___y_3050_ = v___y_3080_;
v___y_3051_ = v___x_3117_;
goto v___jp_3035_;
}
}
}
else
{
lean_object* v___x_3111_; 
v___x_3111_ = lean_box(0);
v___y_3036_ = v___y_3073_;
v___y_3037_ = v___y_3074_;
v___y_3038_ = v___x_3104_;
v___y_3039_ = v___y_3075_;
v___y_3040_ = v___y_3077_;
v___y_3041_ = v_val_3092_;
v___y_3042_ = v___y_3082_;
v___y_3043_ = v_namedPrio_x3f_3081_;
v___y_3044_ = v___y_3072_;
v___y_3045_ = v___y_3083_;
v___y_3046_ = v___x_3099_;
v___y_3047_ = v___y_3078_;
v___y_3048_ = v_colonTk_3109_;
v___y_3049_ = v_darrowTk_3110_;
v___y_3050_ = v___y_3080_;
v___y_3051_ = v___x_3111_;
goto v___jp_3035_;
}
}
}
}
}
else
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
lean_dec(v_namedPrio_x3f_3081_);
lean_dec(v___y_3080_);
lean_dec(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec(v___y_3075_);
lean_dec(v___y_3073_);
lean_dec(v___y_3072_);
lean_dec(v_x_2964_);
v___x_3090_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3091_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3091_, 0, v___x_3090_);
lean_ctor_set(v___x_3091_, 1, v___y_3083_);
return v___x_3091_;
}
}
v___jp_3120_:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; 
v___x_3132_ = lean_unsigned_to_nat(6u);
v___x_3133_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3132_);
v___x_3134_ = l_Lean_Syntax_isNone(v___x_3133_);
if (v___x_3134_ == 0)
{
uint8_t v___x_3135_; 
lean_inc(v___x_3133_);
v___x_3135_ = l_Lean_Syntax_matchesNull(v___x_3133_, v___y_3126_);
if (v___x_3135_ == 0)
{
lean_object* v___x_3136_; lean_object* v___x_3137_; 
lean_dec(v___x_3133_);
lean_dec(v_namedName_x3f_3129_);
lean_dec(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec(v___y_3125_);
lean_dec(v___y_3123_);
lean_dec(v___y_3121_);
lean_dec(v_x_2964_);
v___x_3136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set(v___x_3137_, 1, v___y_3131_);
return v___x_3137_;
}
else
{
lean_object* v_namedPrio_x3f_3138_; lean_object* v___x_3139_; uint8_t v___x_3140_; 
v_namedPrio_x3f_3138_ = l_Lean_Syntax_getArg(v___x_3133_, v___x_3070_);
lean_dec(v___x_3133_);
v___x_3139_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_3138_);
v___x_3140_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_3138_, v___x_3139_);
if (v___x_3140_ == 0)
{
lean_object* v___x_3141_; lean_object* v___x_3142_; 
lean_dec(v_namedPrio_x3f_3138_);
lean_dec(v_namedName_x3f_3129_);
lean_dec(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec(v___y_3125_);
lean_dec(v___y_3123_);
lean_dec(v___y_3121_);
lean_dec(v_x_2964_);
v___x_3141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3142_, 0, v___x_3141_);
lean_ctor_set(v___x_3142_, 1, v___y_3131_);
return v___x_3142_;
}
else
{
lean_object* v___x_3143_; 
v___x_3143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3143_, 0, v_namedPrio_x3f_3138_);
v___y_3072_ = v___y_3121_;
v___y_3073_ = v___y_3123_;
v___y_3074_ = v___y_3122_;
v___y_3075_ = v___y_3125_;
v___y_3076_ = v___y_3124_;
v___y_3077_ = v___y_3126_;
v___y_3078_ = v___y_3127_;
v___y_3079_ = v_namedName_x3f_3129_;
v___y_3080_ = v___y_3128_;
v_namedPrio_x3f_3081_ = v___x_3143_;
v___y_3082_ = v___y_3130_;
v___y_3083_ = v___y_3131_;
goto v___jp_3071_;
}
}
}
else
{
lean_object* v___x_3144_; 
lean_dec(v___x_3133_);
v___x_3144_ = lean_box(0);
v___y_3072_ = v___y_3121_;
v___y_3073_ = v___y_3123_;
v___y_3074_ = v___y_3122_;
v___y_3075_ = v___y_3125_;
v___y_3076_ = v___y_3124_;
v___y_3077_ = v___y_3126_;
v___y_3078_ = v___y_3127_;
v___y_3079_ = v_namedName_x3f_3129_;
v___y_3080_ = v___y_3128_;
v_namedPrio_x3f_3081_ = v___x_3144_;
v___y_3082_ = v___y_3130_;
v___y_3083_ = v___y_3131_;
goto v___jp_3071_;
}
}
v___jp_3145_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; uint8_t v___x_3158_; 
v___x_3156_ = lean_unsigned_to_nat(5u);
v___x_3157_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3156_);
v___x_3158_ = l_Lean_Syntax_isNone(v___x_3157_);
if (v___x_3158_ == 0)
{
uint8_t v___x_3159_; 
lean_inc(v___x_3157_);
v___x_3159_ = l_Lean_Syntax_matchesNull(v___x_3157_, v___y_3150_);
if (v___x_3159_ == 0)
{
lean_object* v___x_3160_; lean_object* v___x_3161_; 
lean_dec(v___x_3157_);
lean_dec(v_prec_x3f_3153_);
lean_dec(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec(v___y_3148_);
lean_dec(v___y_3146_);
lean_dec(v_x_2964_);
v___x_3160_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3160_);
lean_ctor_set(v___x_3161_, 1, v___y_3155_);
return v___x_3161_;
}
else
{
lean_object* v_namedName_x3f_3162_; lean_object* v___x_3163_; uint8_t v___x_3164_; 
v_namedName_x3f_3162_ = l_Lean_Syntax_getArg(v___x_3157_, v___x_3070_);
lean_dec(v___x_3157_);
v___x_3163_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_3162_);
v___x_3164_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_3162_, v___x_3163_);
if (v___x_3164_ == 0)
{
lean_object* v___x_3165_; lean_object* v___x_3166_; 
lean_dec(v_namedName_x3f_3162_);
lean_dec(v_prec_x3f_3153_);
lean_dec(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec(v___y_3148_);
lean_dec(v___y_3146_);
lean_dec(v_x_2964_);
v___x_3165_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
lean_ctor_set(v___x_3166_, 1, v___y_3155_);
return v___x_3166_;
}
else
{
lean_object* v___x_3167_; 
v___x_3167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3167_, 0, v_namedName_x3f_3162_);
v___y_3121_ = v___y_3146_;
v___y_3122_ = v___y_3147_;
v___y_3123_ = v_prec_x3f_3153_;
v___y_3124_ = v___y_3149_;
v___y_3125_ = v___y_3148_;
v___y_3126_ = v___y_3150_;
v___y_3127_ = v___y_3151_;
v___y_3128_ = v___y_3152_;
v_namedName_x3f_3129_ = v___x_3167_;
v___y_3130_ = v___y_3154_;
v___y_3131_ = v___y_3155_;
goto v___jp_3120_;
}
}
}
else
{
lean_object* v___x_3168_; 
lean_dec(v___x_3157_);
v___x_3168_ = lean_box(0);
v___y_3121_ = v___y_3146_;
v___y_3122_ = v___y_3147_;
v___y_3123_ = v_prec_x3f_3153_;
v___y_3124_ = v___y_3149_;
v___y_3125_ = v___y_3148_;
v___y_3126_ = v___y_3150_;
v___y_3127_ = v___y_3151_;
v___y_3128_ = v___y_3152_;
v_namedName_x3f_3129_ = v___x_3168_;
v___y_3130_ = v___y_3154_;
v___y_3131_ = v___y_3155_;
goto v___jp_3120_;
}
}
v___jp_3169_:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3175_ = lean_unsigned_to_nat(2u);
v___x_3176_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3175_);
v___x_3177_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3176_);
v___x_3178_ = l_Lean_Syntax_isOfKind(v___x_3176_, v___x_3177_);
if (v___x_3178_ == 0)
{
lean_object* v___x_3179_; lean_object* v___x_3180_; 
lean_dec(v___x_3176_);
lean_dec(v_attributes_x3f_3172_);
lean_dec(v___y_3171_);
lean_dec(v_x_2964_);
v___x_3179_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3180_, 0, v___x_3179_);
lean_ctor_set(v___x_3180_, 1, v___y_3174_);
return v___x_3180_;
}
else
{
lean_object* v___x_3181_; lean_object* v_macroTk_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3181_ = lean_unsigned_to_nat(3u);
v_macroTk_3182_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3181_);
v___x_3183_ = lean_unsigned_to_nat(4u);
v___x_3184_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3183_);
v___x_3185_ = l_Lean_Syntax_isNone(v___x_3184_);
if (v___x_3185_ == 0)
{
uint8_t v___x_3186_; 
lean_inc(v___x_3184_);
v___x_3186_ = l_Lean_Syntax_matchesNull(v___x_3184_, v___y_3170_);
if (v___x_3186_ == 0)
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
lean_dec(v___x_3184_);
lean_dec(v_macroTk_3182_);
lean_dec(v___x_3176_);
lean_dec(v_attributes_x3f_3172_);
lean_dec(v___y_3171_);
lean_dec(v_x_2964_);
v___x_3187_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v___y_3174_);
return v___x_3188_;
}
else
{
lean_object* v_prec_x3f_3189_; lean_object* v___x_3190_; uint8_t v___x_3191_; 
v_prec_x3f_3189_ = l_Lean_Syntax_getArg(v___x_3184_, v___x_3070_);
lean_dec(v___x_3184_);
v___x_3190_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_3189_);
v___x_3191_ = l_Lean_Syntax_isOfKind(v_prec_x3f_3189_, v___x_3190_);
if (v___x_3191_ == 0)
{
lean_object* v___x_3192_; lean_object* v___x_3193_; 
lean_dec(v_prec_x3f_3189_);
lean_dec(v_macroTk_3182_);
lean_dec(v___x_3176_);
lean_dec(v_attributes_x3f_3172_);
lean_dec(v___y_3171_);
lean_dec(v_x_2964_);
v___x_3192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
lean_ctor_set(v___x_3193_, 1, v___y_3174_);
return v___x_3193_;
}
else
{
lean_object* v___x_3194_; 
v___x_3194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3194_, 0, v_prec_x3f_3189_);
v___y_3146_ = v___x_3176_;
v___y_3147_ = v___x_3175_;
v___y_3148_ = v_attributes_x3f_3172_;
v___y_3149_ = v___x_3181_;
v___y_3150_ = v___y_3170_;
v___y_3151_ = v___y_3171_;
v___y_3152_ = v_macroTk_3182_;
v_prec_x3f_3153_ = v___x_3194_;
v___y_3154_ = v___y_3173_;
v___y_3155_ = v___y_3174_;
goto v___jp_3145_;
}
}
}
else
{
lean_object* v___x_3195_; 
lean_dec(v___x_3184_);
v___x_3195_ = lean_box(0);
v___y_3146_ = v___x_3176_;
v___y_3147_ = v___x_3175_;
v___y_3148_ = v_attributes_x3f_3172_;
v___y_3149_ = v___x_3181_;
v___y_3150_ = v___y_3170_;
v___y_3151_ = v___y_3171_;
v___y_3152_ = v_macroTk_3182_;
v_prec_x3f_3153_ = v___x_3195_;
v___y_3154_ = v___y_3173_;
v___y_3155_ = v___y_3174_;
goto v___jp_3145_;
}
}
}
v___jp_3196_:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; uint8_t v___x_3202_; 
v___x_3200_ = lean_unsigned_to_nat(1u);
v___x_3201_ = l_Lean_Syntax_getArg(v_x_2964_, v___x_3200_);
v___x_3202_ = l_Lean_Syntax_isNone(v___x_3201_);
if (v___x_3202_ == 0)
{
uint8_t v___x_3203_; 
lean_inc(v___x_3201_);
v___x_3203_ = l_Lean_Syntax_matchesNull(v___x_3201_, v___x_3200_);
if (v___x_3203_ == 0)
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
lean_dec(v___x_3201_);
lean_dec(v_docComment_x3f_3197_);
lean_dec(v_x_2964_);
v___x_3204_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
lean_ctor_set(v___x_3205_, 1, v___y_3199_);
return v___x_3205_;
}
else
{
lean_object* v_attributes_x3f_3206_; lean_object* v___x_3207_; uint8_t v___x_3208_; 
v_attributes_x3f_3206_ = l_Lean_Syntax_getArg(v___x_3201_, v___x_3070_);
lean_dec(v___x_3201_);
v___x_3207_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3206_);
v___x_3208_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3206_, v___x_3207_);
if (v___x_3208_ == 0)
{
lean_object* v___x_3209_; lean_object* v___x_3210_; 
lean_dec(v_attributes_x3f_3206_);
lean_dec(v_docComment_x3f_3197_);
lean_dec(v_x_2964_);
v___x_3209_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3209_);
lean_ctor_set(v___x_3210_, 1, v___y_3199_);
return v___x_3210_;
}
else
{
lean_object* v___x_3211_; 
v___x_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3211_, 0, v_attributes_x3f_3206_);
v___y_3170_ = v___x_3200_;
v___y_3171_ = v_docComment_x3f_3197_;
v_attributes_x3f_3172_ = v___x_3211_;
v___y_3173_ = v___y_3198_;
v___y_3174_ = v___y_3199_;
goto v___jp_3169_;
}
}
}
else
{
lean_object* v___x_3212_; 
lean_dec(v___x_3201_);
v___x_3212_ = lean_box(0);
v___y_3170_ = v___x_3200_;
v___y_3171_ = v_docComment_x3f_3197_;
v_attributes_x3f_3172_ = v___x_3212_;
v___y_3173_ = v___y_3198_;
v___y_3174_ = v___y_3199_;
goto v___jp_3169_;
}
}
}
v___jp_2967_:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; uint8_t v___x_2988_; lean_object* v___x_2989_; 
v___x_2983_ = lean_mk_empty_array_with_capacity(v___y_2968_);
v___x_2984_ = lean_array_push(v___x_2983_, v___y_2975_);
v___x_2985_ = lean_array_push(v___x_2984_, v___y_2970_);
v___x_2986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2986_, 0, v___y_2979_);
v___x_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2987_, 0, v___y_2977_);
v___x_2988_ = 0;
v___x_2989_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_2978_, v___y_2971_, v___y_2973_, v___y_2981_, v___y_2982_, v___x_2985_, v___y_2976_, v___x_2986_, v___x_2987_, v___y_2980_, v___y_2969_, v___x_2988_, v___y_2972_, v___y_2974_);
lean_dec_ref(v___x_2985_);
lean_dec_ref(v___y_2973_);
return v___x_2989_;
}
v___jp_2990_:
{
lean_object* v___x_3007_; 
v___x_3007_ = l_Lean_Fmt_fmt_x3f(v___y_3006_, v___y_2997_, v___y_2998_);
if (lean_ptr_tag(v___x_3007_) == 0)
{
lean_object* v_a_3008_; lean_object* v_a_3009_; lean_object* v___x_3010_; 
v_a_3008_ = lean_ctor_get(v___x_3007_, 0);
lean_inc(v_a_3008_);
v_a_3009_ = lean_ctor_get(v___x_3007_, 1);
lean_inc(v_a_3009_);
lean_dec_ref_known(v___x_3007_, 2);
v___x_3010_ = l_Lean_Fmt_fmtArray___redArg(v___y_2996_, v___y_2997_, v_a_3009_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v_a_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
v_a_3012_ = lean_ctor_get(v___x_3010_, 1);
lean_inc(v_a_3012_);
lean_dec_ref_known(v___x_3010_, 2);
v___x_3013_ = l_Lean_Fmt_Layouts_fill(v_a_3011_);
lean_dec(v_a_3011_);
v___x_3014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3014_, 0, v___y_2999_);
v___x_3015_ = lean_mk_empty_array_with_capacity(v___y_2995_);
v___x_3016_ = lean_array_push(v___x_3015_, v___x_3014_);
if (!lean_is_scalar(v___y_2991_))
{
lean_object* v_val_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
v_val_3018_ = lean_ctor_get(v___y_2991_, 0);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___y_2991_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3020_ = v___y_2991_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_val_3018_);
lean_dec(v___y_2991_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_val_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
v___y_2968_ = v___y_2992_;
v___y_2969_ = v___y_2993_;
v___y_2970_ = v_a_3008_;
v___y_2971_ = v___y_2994_;
v___y_2972_ = v___y_2997_;
v___y_2973_ = v___x_3016_;
v___y_2974_ = v_a_3012_;
v___y_2975_ = v___y_3000_;
v___y_2976_ = v___x_3013_;
v___y_2977_ = v___y_3001_;
v___y_2978_ = v___y_3002_;
v___y_2979_ = v___y_3003_;
v___y_2980_ = v___y_3004_;
v___y_2981_ = v___y_3005_;
v___y_2982_ = v___x_3023_;
goto v___jp_2967_;
}
}
}
else
{
lean_object* v___x_3017_; 
v___x_3017_ = lean_box(0);
v___y_2968_ = v___y_2992_;
v___y_2969_ = v___y_2993_;
v___y_2970_ = v_a_3008_;
v___y_2971_ = v___y_2994_;
v___y_2972_ = v___y_2997_;
v___y_2973_ = v___x_3016_;
v___y_2974_ = v_a_3012_;
v___y_2975_ = v___y_3000_;
v___y_2976_ = v___x_3013_;
v___y_2977_ = v___y_3001_;
v___y_2978_ = v___y_3002_;
v___y_2979_ = v___y_3003_;
v___y_2980_ = v___y_3004_;
v___y_2981_ = v___y_3005_;
v___y_2982_ = v___x_3017_;
goto v___jp_2967_;
}
}
else
{
lean_object* v_a_3026_; lean_object* v_a_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3034_; 
lean_dec(v_a_3008_);
lean_dec(v___y_3005_);
lean_dec(v___y_3004_);
lean_dec(v___y_3003_);
lean_dec(v___y_3002_);
lean_dec(v___y_3001_);
lean_dec_ref(v___y_3000_);
lean_dec(v___y_2999_);
lean_dec(v___y_2994_);
lean_dec(v___y_2993_);
lean_dec(v___y_2991_);
v_a_3026_ = lean_ctor_get(v___x_3010_, 0);
v_a_3027_ = lean_ctor_get(v___x_3010_, 1);
v_isSharedCheck_3034_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3034_ == 0)
{
v___x_3029_ = v___x_3010_;
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
else
{
lean_inc(v_a_3027_);
lean_inc(v_a_3026_);
lean_dec(v___x_3010_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
lean_object* v___x_3032_; 
if (v_isShared_3030_ == 0)
{
v___x_3032_ = v___x_3029_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v_a_3026_);
lean_ctor_set(v_reuseFailAlloc_3033_, 1, v_a_3027_);
v___x_3032_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
return v___x_3032_;
}
}
}
}
else
{
lean_dec(v___y_3005_);
lean_dec(v___y_3004_);
lean_dec(v___y_3003_);
lean_dec(v___y_3002_);
lean_dec(v___y_3001_);
lean_dec_ref(v___y_3000_);
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2996_);
lean_dec(v___y_2994_);
lean_dec(v___y_2993_);
lean_dec(v___y_2991_);
return v___x_3007_;
}
}
v___jp_3035_:
{
lean_object* v___x_3052_; 
v___x_3052_ = l_Lean_Fmt_fmt_x3f(v___y_3051_, v___y_3042_, v___y_3045_);
if (lean_ptr_tag(v___x_3052_) == 0)
{
if (!lean_is_scalar(v___y_3043_))
{
lean_object* v_a_3056_; lean_object* v_a_3057_; lean_object* v_val_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3065_; 
v_a_3056_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_a_3056_);
v_a_3057_ = lean_ctor_get(v___x_3052_, 1);
lean_inc(v_a_3057_);
lean_dec_ref_known(v___x_3052_, 2);
v_val_3058_ = lean_ctor_get(v___y_3043_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v___y_3043_);
if (v_isSharedCheck_3065_ == 0)
{
v___x_3060_ = v___y_3043_;
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_val_3058_);
lean_dec(v___y_3043_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3063_; 
if (v_isShared_3061_ == 0)
{
v___x_3063_ = v___x_3060_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v_val_3058_);
v___x_3063_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
v___y_2991_ = v___y_3036_;
v___y_2992_ = v___y_3037_;
v___y_2993_ = v___y_3038_;
v___y_2994_ = v___y_3039_;
v___y_2995_ = v___y_3040_;
v___y_2996_ = v___y_3041_;
v___y_2997_ = v___y_3042_;
v___y_2998_ = v_a_3057_;
v___y_2999_ = v___y_3044_;
v___y_3000_ = v_a_3056_;
v___y_3001_ = v___y_3046_;
v___y_3002_ = v___y_3047_;
v___y_3003_ = v___y_3048_;
v___y_3004_ = v___y_3049_;
v___y_3005_ = v___y_3050_;
v___y_3006_ = v___x_3063_;
goto v___jp_2990_;
}
}
}
else
{
lean_object* v_a_3053_; lean_object* v_a_3054_; lean_object* v___x_3055_; 
v_a_3053_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_a_3053_);
v_a_3054_ = lean_ctor_get(v___x_3052_, 1);
lean_inc(v_a_3054_);
lean_dec_ref_known(v___x_3052_, 2);
v___x_3055_ = lean_box(0);
v___y_2991_ = v___y_3036_;
v___y_2992_ = v___y_3037_;
v___y_2993_ = v___y_3038_;
v___y_2994_ = v___y_3039_;
v___y_2995_ = v___y_3040_;
v___y_2996_ = v___y_3041_;
v___y_2997_ = v___y_3042_;
v___y_2998_ = v_a_3054_;
v___y_2999_ = v___y_3044_;
v___y_3000_ = v_a_3053_;
v___y_3001_ = v___y_3046_;
v___y_3002_ = v___y_3047_;
v___y_3003_ = v___y_3048_;
v___y_3004_ = v___y_3049_;
v___y_3005_ = v___y_3050_;
v___y_3006_ = v___x_3055_;
goto v___jp_2990_;
}
}
else
{
lean_dec(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec(v___y_3048_);
lean_dec(v___y_3047_);
lean_dec(v___y_3046_);
lean_dec(v___y_3044_);
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3041_);
lean_dec(v___y_3039_);
lean_dec(v___y_3038_);
lean_dec(v___y_3036_);
return v___x_3052_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMacro___boxed(lean_object* v_x_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_Lean_Fmt_fmtMacro(v_x_3226_, v_a_3227_, v_a_3228_);
lean_dec_ref(v_a_3227_);
return v_res_3229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1(){
_start:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3236_ = l_Lean_Fmt_fmtAttribute;
v___x_3237_ = ((lean_object*)(l_Lean_Fmt_fmtMacro___closed__1));
v___x_3238_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___closed__1));
v___x_3239_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMacro___boxed), 3, 0);
v___x_3240_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3236_, v___x_3237_, v___x_3238_, v___x_3239_);
return v___x_3240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1___boxed(lean_object* v_a_3241_){
_start:
{
lean_object* v_res_3242_; 
v_res_3242_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1();
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules(lean_object* v_x_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_){
_start:
{
lean_object* v___y_3253_; lean_object* v___y_3254_; lean_object* v___y_3255_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; lean_object* v___y_3263_; lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v___y_3266_; lean_object* v___y_3267_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v___y_3348_; lean_object* v___y_3349_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v_leTk_x3f_3352_; lean_object* v_expectedType_x3f_3353_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___x_3372_; uint8_t v___x_3373_; 
v___x_3336_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__0));
v___x_3337_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__1));
v___x_3372_ = ((lean_object*)(l_Lean_Fmt_fmtElabRules___closed__1));
lean_inc(v_x_3249_);
v___x_3373_ = l_Lean_Syntax_isOfKind(v_x_3249_, v___x_3372_);
if (v___x_3373_ == 0)
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
lean_dec(v_x_3249_);
v___x_3374_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3375_, 0, v___x_3374_);
lean_ctor_set(v___x_3375_, 1, v_a_3251_);
return v___x_3375_;
}
else
{
lean_object* v___x_3376_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3385_; lean_object* v___y_3386_; lean_object* v___y_3387_; lean_object* v___y_3388_; lean_object* v___y_3389_; lean_object* v_catColonTk_x3f_3390_; lean_object* v_cat_x3f_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3410_; lean_object* v___y_3411_; lean_object* v___y_3412_; lean_object* v___y_3413_; lean_object* v___y_3414_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v_lbTk_x3f_3417_; lean_object* v_kindTk_x3f_3418_; lean_object* v_colonEqTk_x3f_3419_; lean_object* v_kindId_x3f_3420_; lean_object* v_rbTk_x3f_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3440_; lean_object* v___y_3441_; lean_object* v_attributes_x3f_3442_; lean_object* v___y_3443_; lean_object* v___y_3444_; lean_object* v_docComment_x3f_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___x_3493_; uint8_t v___x_3494_; 
v___x_3376_ = lean_unsigned_to_nat(0u);
v___x_3493_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3376_);
v___x_3494_ = l_Lean_Syntax_isNone(v___x_3493_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; uint8_t v___x_3496_; 
v___x_3495_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3493_);
v___x_3496_ = l_Lean_Syntax_matchesNull(v___x_3493_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_object* v___x_3497_; lean_object* v___x_3498_; 
lean_dec(v___x_3493_);
lean_dec(v_x_3249_);
v___x_3497_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3497_);
lean_ctor_set(v___x_3498_, 1, v_a_3251_);
return v___x_3498_;
}
else
{
lean_object* v_docComment_x3f_3499_; lean_object* v___x_3500_; uint8_t v___x_3501_; 
v_docComment_x3f_3499_ = l_Lean_Syntax_getArg(v___x_3493_, v___x_3376_);
lean_dec(v___x_3493_);
v___x_3500_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3499_);
v___x_3501_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3499_, v___x_3500_);
if (v___x_3501_ == 0)
{
lean_object* v___x_3502_; lean_object* v___x_3503_; 
lean_dec(v_docComment_x3f_3499_);
lean_dec(v_x_3249_);
v___x_3502_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3502_);
lean_ctor_set(v___x_3503_, 1, v_a_3251_);
return v___x_3503_;
}
else
{
lean_object* v___x_3504_; 
v___x_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3504_, 0, v_docComment_x3f_3499_);
v_docComment_x3f_3477_ = v___x_3504_;
v___y_3478_ = v_a_3250_;
v___y_3479_ = v_a_3251_;
goto v___jp_3476_;
}
}
}
else
{
lean_object* v___x_3505_; 
lean_dec(v___x_3493_);
v___x_3505_ = lean_box(0);
v_docComment_x3f_3477_ = v___x_3505_;
v___y_3478_ = v_a_3250_;
v___y_3479_ = v_a_3251_;
goto v___jp_3476_;
}
v___jp_3377_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v___x_3394_ = lean_unsigned_to_nat(6u);
v___x_3395_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3394_);
v___x_3396_ = l_Lean_Syntax_isNone(v___x_3395_);
if (v___x_3396_ == 0)
{
uint8_t v___x_3397_; 
lean_inc(v___x_3395_);
v___x_3397_ = l_Lean_Syntax_matchesNull(v___x_3395_, v___y_3385_);
if (v___x_3397_ == 0)
{
lean_object* v___x_3398_; lean_object* v___x_3399_; 
lean_dec(v___x_3395_);
lean_dec(v_cat_x3f_3391_);
lean_dec(v_catColonTk_x3f_3390_);
lean_dec(v___y_3389_);
lean_dec(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec(v___y_3386_);
lean_dec(v___y_3383_);
lean_dec(v___y_3381_);
lean_dec(v___y_3380_);
lean_dec(v___y_3379_);
lean_dec(v___y_3378_);
lean_dec(v_x_3249_);
v___x_3398_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3399_, 0, v___x_3398_);
lean_ctor_set(v___x_3399_, 1, v___y_3393_);
return v___x_3399_;
}
else
{
lean_object* v_expectedType_x3f_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; 
v_expectedType_x3f_3400_ = l_Lean_Syntax_getArg(v___x_3395_, v___y_3384_);
v___x_3401_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_expectedType_x3f_3400_);
v___x_3402_ = l_Lean_Syntax_isOfKind(v_expectedType_x3f_3400_, v___x_3401_);
if (v___x_3402_ == 0)
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
lean_dec(v_expectedType_x3f_3400_);
lean_dec(v___x_3395_);
lean_dec(v_cat_x3f_3391_);
lean_dec(v_catColonTk_x3f_3390_);
lean_dec(v___y_3389_);
lean_dec(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec(v___y_3386_);
lean_dec(v___y_3383_);
lean_dec(v___y_3381_);
lean_dec(v___y_3380_);
lean_dec(v___y_3379_);
lean_dec(v___y_3378_);
lean_dec(v_x_3249_);
v___x_3403_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
lean_ctor_set(v___x_3404_, 1, v___y_3393_);
return v___x_3404_;
}
else
{
lean_object* v_leTk_x3f_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; 
v_leTk_x3f_3405_ = l_Lean_Syntax_getArg(v___x_3395_, v___x_3376_);
lean_dec(v___x_3395_);
v___x_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3406_, 0, v_leTk_x3f_3405_);
v___x_3407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3407_, 0, v_expectedType_x3f_3400_);
v___y_3339_ = v___y_3379_;
v___y_3340_ = v___y_3382_;
v___y_3341_ = v_cat_x3f_3391_;
v___y_3342_ = v___y_3387_;
v___y_3343_ = v___y_3389_;
v___y_3344_ = v___y_3378_;
v___y_3345_ = v___y_3380_;
v___y_3346_ = v_catColonTk_x3f_3390_;
v___y_3347_ = v___y_3381_;
v___y_3348_ = v___y_3384_;
v___y_3349_ = v___y_3383_;
v___y_3350_ = v___y_3386_;
v___y_3351_ = v___y_3388_;
v_leTk_x3f_3352_ = v___x_3406_;
v_expectedType_x3f_3353_ = v___x_3407_;
v___y_3354_ = v___y_3392_;
v___y_3355_ = v___y_3393_;
goto v___jp_3338_;
}
}
}
else
{
lean_object* v___x_3408_; 
lean_dec(v___x_3395_);
v___x_3408_ = lean_box(0);
v___y_3339_ = v___y_3379_;
v___y_3340_ = v___y_3382_;
v___y_3341_ = v_cat_x3f_3391_;
v___y_3342_ = v___y_3387_;
v___y_3343_ = v___y_3389_;
v___y_3344_ = v___y_3378_;
v___y_3345_ = v___y_3380_;
v___y_3346_ = v_catColonTk_x3f_3390_;
v___y_3347_ = v___y_3381_;
v___y_3348_ = v___y_3384_;
v___y_3349_ = v___y_3383_;
v___y_3350_ = v___y_3386_;
v___y_3351_ = v___y_3388_;
v_leTk_x3f_3352_ = v___x_3408_;
v_expectedType_x3f_3353_ = v___x_3408_;
v___y_3354_ = v___y_3392_;
v___y_3355_ = v___y_3393_;
goto v___jp_3338_;
}
}
v___jp_3409_:
{
lean_object* v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3424_ = lean_unsigned_to_nat(5u);
v___x_3425_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3424_);
v___x_3426_ = l_Lean_Syntax_isNone(v___x_3425_);
if (v___x_3426_ == 0)
{
uint8_t v___x_3427_; 
lean_inc(v___x_3425_);
v___x_3427_ = l_Lean_Syntax_matchesNull(v___x_3425_, v___y_3415_);
if (v___x_3427_ == 0)
{
lean_object* v___x_3428_; lean_object* v___x_3429_; 
lean_dec(v___x_3425_);
lean_dec(v_rbTk_x3f_3421_);
lean_dec(v_kindId_x3f_3420_);
lean_dec(v_colonEqTk_x3f_3419_);
lean_dec(v_kindTk_x3f_3418_);
lean_dec(v_lbTk_x3f_3417_);
lean_dec(v___y_3416_);
lean_dec(v___y_3414_);
lean_dec(v___y_3412_);
lean_dec(v___y_3410_);
lean_dec(v_x_3249_);
v___x_3428_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3429_, 0, v___x_3428_);
lean_ctor_set(v___x_3429_, 1, v___y_3423_);
return v___x_3429_;
}
else
{
lean_object* v_cat_x3f_3430_; lean_object* v___x_3431_; uint8_t v___x_3432_; 
v_cat_x3f_3430_ = l_Lean_Syntax_getArg(v___x_3425_, v___y_3413_);
v___x_3431_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_cat_x3f_3430_);
v___x_3432_ = l_Lean_Syntax_isOfKind(v_cat_x3f_3430_, v___x_3431_);
if (v___x_3432_ == 0)
{
lean_object* v___x_3433_; lean_object* v___x_3434_; 
lean_dec(v_cat_x3f_3430_);
lean_dec(v___x_3425_);
lean_dec(v_rbTk_x3f_3421_);
lean_dec(v_kindId_x3f_3420_);
lean_dec(v_colonEqTk_x3f_3419_);
lean_dec(v_kindTk_x3f_3418_);
lean_dec(v_lbTk_x3f_3417_);
lean_dec(v___y_3416_);
lean_dec(v___y_3414_);
lean_dec(v___y_3412_);
lean_dec(v___y_3410_);
lean_dec(v_x_3249_);
v___x_3433_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3434_, 0, v___x_3433_);
lean_ctor_set(v___x_3434_, 1, v___y_3423_);
return v___x_3434_;
}
else
{
lean_object* v_catColonTk_x3f_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v_catColonTk_x3f_3435_ = l_Lean_Syntax_getArg(v___x_3425_, v___x_3376_);
lean_dec(v___x_3425_);
v___x_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3436_, 0, v_catColonTk_x3f_3435_);
v___x_3437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3437_, 0, v_cat_x3f_3430_);
v___y_3378_ = v___y_3410_;
v___y_3379_ = v_lbTk_x3f_3417_;
v___y_3380_ = v_rbTk_x3f_3421_;
v___y_3381_ = v___y_3412_;
v___y_3382_ = v___y_3411_;
v___y_3383_ = v___y_3414_;
v___y_3384_ = v___y_3413_;
v___y_3385_ = v___y_3415_;
v___y_3386_ = v___y_3416_;
v___y_3387_ = v_kindId_x3f_3420_;
v___y_3388_ = v_kindTk_x3f_3418_;
v___y_3389_ = v_colonEqTk_x3f_3419_;
v_catColonTk_x3f_3390_ = v___x_3436_;
v_cat_x3f_3391_ = v___x_3437_;
v___y_3392_ = v___y_3422_;
v___y_3393_ = v___y_3423_;
goto v___jp_3377_;
}
}
}
else
{
lean_object* v___x_3438_; 
lean_dec(v___x_3425_);
v___x_3438_ = lean_box(0);
v___y_3378_ = v___y_3410_;
v___y_3379_ = v_lbTk_x3f_3417_;
v___y_3380_ = v_rbTk_x3f_3421_;
v___y_3381_ = v___y_3412_;
v___y_3382_ = v___y_3411_;
v___y_3383_ = v___y_3414_;
v___y_3384_ = v___y_3413_;
v___y_3385_ = v___y_3415_;
v___y_3386_ = v___y_3416_;
v___y_3387_ = v_kindId_x3f_3420_;
v___y_3388_ = v_kindTk_x3f_3418_;
v___y_3389_ = v_colonEqTk_x3f_3419_;
v_catColonTk_x3f_3390_ = v___x_3438_;
v_cat_x3f_3391_ = v___x_3438_;
v___y_3392_ = v___y_3422_;
v___y_3393_ = v___y_3423_;
goto v___jp_3377_;
}
}
v___jp_3439_:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; uint8_t v___x_3449_; 
v___x_3445_ = lean_unsigned_to_nat(2u);
v___x_3446_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3445_);
v___x_3447_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__4));
v___x_3448_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3446_);
v___x_3449_ = l_Lean_Syntax_isOfKind(v___x_3446_, v___x_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3450_; lean_object* v___x_3451_; 
lean_dec(v___x_3446_);
lean_dec(v_attributes_x3f_3442_);
lean_dec(v___y_3440_);
lean_dec(v_x_3249_);
v___x_3450_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3450_);
lean_ctor_set(v___x_3451_, 1, v___y_3444_);
return v___x_3451_;
}
else
{
lean_object* v___x_3452_; lean_object* v_elabRulesTk_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; uint8_t v___x_3456_; 
v___x_3452_ = lean_unsigned_to_nat(3u);
v_elabRulesTk_3453_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3452_);
v___x_3454_ = lean_unsigned_to_nat(4u);
v___x_3455_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3454_);
v___x_3456_ = l_Lean_Syntax_isNone(v___x_3455_);
if (v___x_3456_ == 0)
{
lean_object* v___x_3457_; uint8_t v___x_3458_; 
v___x_3457_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3455_);
v___x_3458_ = l_Lean_Syntax_matchesNull(v___x_3455_, v___x_3457_);
if (v___x_3458_ == 0)
{
lean_object* v___x_3459_; lean_object* v___x_3460_; 
lean_dec(v___x_3455_);
lean_dec(v_elabRulesTk_3453_);
lean_dec(v___x_3446_);
lean_dec(v_attributes_x3f_3442_);
lean_dec(v___y_3440_);
lean_dec(v_x_3249_);
v___x_3459_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3460_, 0, v___x_3459_);
lean_ctor_set(v___x_3460_, 1, v___y_3444_);
return v___x_3460_;
}
else
{
lean_object* v_kindId_x3f_3461_; lean_object* v___x_3462_; uint8_t v___x_3463_; 
v_kindId_x3f_3461_ = l_Lean_Syntax_getArg(v___x_3455_, v___x_3452_);
v___x_3462_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v_kindId_x3f_3461_);
v___x_3463_ = l_Lean_Syntax_isOfKind(v_kindId_x3f_3461_, v___x_3462_);
if (v___x_3463_ == 0)
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
lean_dec(v_kindId_x3f_3461_);
lean_dec(v___x_3455_);
lean_dec(v_elabRulesTk_3453_);
lean_dec(v___x_3446_);
lean_dec(v_attributes_x3f_3442_);
lean_dec(v___y_3440_);
lean_dec(v_x_3249_);
v___x_3464_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3465_, 0, v___x_3464_);
lean_ctor_set(v___x_3465_, 1, v___y_3444_);
return v___x_3465_;
}
else
{
lean_object* v_lbTk_x3f_3466_; lean_object* v_kindTk_x3f_3467_; lean_object* v_colonEqTk_x3f_3468_; lean_object* v_rbTk_x3f_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v_lbTk_x3f_3466_ = l_Lean_Syntax_getArg(v___x_3455_, v___x_3376_);
v_kindTk_x3f_3467_ = l_Lean_Syntax_getArg(v___x_3455_, v___y_3441_);
v_colonEqTk_x3f_3468_ = l_Lean_Syntax_getArg(v___x_3455_, v___x_3445_);
v_rbTk_x3f_3469_ = l_Lean_Syntax_getArg(v___x_3455_, v___x_3454_);
lean_dec(v___x_3455_);
v___x_3470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3470_, 0, v_lbTk_x3f_3466_);
v___x_3471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3471_, 0, v_kindTk_x3f_3467_);
v___x_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3472_, 0, v_colonEqTk_x3f_3468_);
v___x_3473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3473_, 0, v_kindId_x3f_3461_);
v___x_3474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3474_, 0, v_rbTk_x3f_3469_);
v___y_3410_ = v___x_3446_;
v___y_3411_ = v___x_3447_;
v___y_3412_ = v_elabRulesTk_3453_;
v___y_3413_ = v___y_3441_;
v___y_3414_ = v___y_3440_;
v___y_3415_ = v___x_3445_;
v___y_3416_ = v_attributes_x3f_3442_;
v_lbTk_x3f_3417_ = v___x_3470_;
v_kindTk_x3f_3418_ = v___x_3471_;
v_colonEqTk_x3f_3419_ = v___x_3472_;
v_kindId_x3f_3420_ = v___x_3473_;
v_rbTk_x3f_3421_ = v___x_3474_;
v___y_3422_ = v___y_3443_;
v___y_3423_ = v___y_3444_;
goto v___jp_3409_;
}
}
}
else
{
lean_object* v___x_3475_; 
lean_dec(v___x_3455_);
v___x_3475_ = lean_box(0);
v___y_3410_ = v___x_3446_;
v___y_3411_ = v___x_3447_;
v___y_3412_ = v_elabRulesTk_3453_;
v___y_3413_ = v___y_3441_;
v___y_3414_ = v___y_3440_;
v___y_3415_ = v___x_3445_;
v___y_3416_ = v_attributes_x3f_3442_;
v_lbTk_x3f_3417_ = v___x_3475_;
v_kindTk_x3f_3418_ = v___x_3475_;
v_colonEqTk_x3f_3419_ = v___x_3475_;
v_kindId_x3f_3420_ = v___x_3475_;
v_rbTk_x3f_3421_ = v___x_3475_;
v___y_3422_ = v___y_3443_;
v___y_3423_ = v___y_3444_;
goto v___jp_3409_;
}
}
}
v___jp_3476_:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v___x_3482_; 
v___x_3480_ = lean_unsigned_to_nat(1u);
v___x_3481_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3480_);
v___x_3482_ = l_Lean_Syntax_isNone(v___x_3481_);
if (v___x_3482_ == 0)
{
uint8_t v___x_3483_; 
lean_inc(v___x_3481_);
v___x_3483_ = l_Lean_Syntax_matchesNull(v___x_3481_, v___x_3480_);
if (v___x_3483_ == 0)
{
lean_object* v___x_3484_; lean_object* v___x_3485_; 
lean_dec(v___x_3481_);
lean_dec(v_docComment_x3f_3477_);
lean_dec(v_x_3249_);
v___x_3484_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3484_);
lean_ctor_set(v___x_3485_, 1, v___y_3479_);
return v___x_3485_;
}
else
{
lean_object* v_attributes_x3f_3486_; lean_object* v___x_3487_; uint8_t v___x_3488_; 
v_attributes_x3f_3486_ = l_Lean_Syntax_getArg(v___x_3481_, v___x_3376_);
lean_dec(v___x_3481_);
v___x_3487_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3486_);
v___x_3488_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3486_, v___x_3487_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
lean_dec(v_attributes_x3f_3486_);
lean_dec(v_docComment_x3f_3477_);
lean_dec(v_x_3249_);
v___x_3489_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3489_);
lean_ctor_set(v___x_3490_, 1, v___y_3479_);
return v___x_3490_;
}
else
{
lean_object* v___x_3491_; 
v___x_3491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3491_, 0, v_attributes_x3f_3486_);
v___y_3440_ = v_docComment_x3f_3477_;
v___y_3441_ = v___x_3480_;
v_attributes_x3f_3442_ = v___x_3491_;
v___y_3443_ = v___y_3478_;
v___y_3444_ = v___y_3479_;
goto v___jp_3439_;
}
}
}
else
{
lean_object* v___x_3492_; 
lean_dec(v___x_3481_);
v___x_3492_ = lean_box(0);
v___y_3440_ = v_docComment_x3f_3477_;
v___y_3441_ = v___x_3480_;
v_attributes_x3f_3442_ = v___x_3492_;
v___y_3443_ = v___y_3478_;
v___y_3444_ = v___y_3479_;
goto v___jp_3439_;
}
}
}
v___jp_3252_:
{
lean_object* v___x_3268_; 
lean_inc_ref(v___y_3257_);
v___x_3268_ = l_Lean_Fmt_fmtElabDeclarationSignature(v___y_3260_, v___y_3256_, v___y_3253_, v___y_3257_, v___y_3259_, v___y_3255_, v___y_3264_, v___y_3267_, v___y_3263_, v___y_3266_);
lean_dec_ref(v___y_3253_);
if (lean_ptr_tag(v___x_3268_) == 0)
{
lean_object* v_a_3269_; lean_object* v_a_3270_; lean_object* v___x_3271_; 
v_a_3269_ = lean_ctor_get(v___x_3268_, 0);
lean_inc(v_a_3269_);
v_a_3270_ = lean_ctor_get(v___x_3268_, 1);
lean_inc(v_a_3270_);
lean_dec_ref_known(v___x_3268_, 2);
v___x_3271_ = l_Lean_Fmt_fmt(v___y_3254_, v___y_3263_, v_a_3270_);
if (lean_ptr_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; lean_object* v_a_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
v_a_3273_ = lean_ctor_get(v___x_3271_, 1);
lean_inc(v_a_3273_);
lean_dec_ref_known(v___x_3271_, 2);
v___x_3274_ = l_Lean_Fmt_Layouts_matchDeclaration(v_a_3269_, v_a_3272_);
v___x_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3275_, 0, v___y_3258_);
v___x_3276_ = lean_mk_empty_array_with_capacity(v___y_3261_);
v___x_3277_ = lean_array_push(v___x_3276_, v___x_3275_);
v___x_3278_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_3262_, v___y_3265_, v___x_3277_, v___x_3274_, v___y_3263_, v_a_3273_);
lean_dec_ref(v___x_3277_);
return v___x_3278_;
}
else
{
lean_dec(v_a_3269_);
lean_dec(v___y_3265_);
lean_dec(v___y_3262_);
lean_dec(v___y_3258_);
return v___x_3271_;
}
}
else
{
lean_dec(v___y_3265_);
lean_dec(v___y_3262_);
lean_dec(v___y_3258_);
lean_dec(v___y_3254_);
return v___x_3268_;
}
}
v___jp_3279_:
{
if (!lean_is_scalar(v___y_3282_))
{
lean_object* v_val_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
v_val_3295_ = lean_ctor_get(v___y_3282_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___y_3282_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___y_3282_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_val_3295_);
lean_dec(v___y_3282_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_val_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
v___y_3253_ = v___y_3280_;
v___y_3254_ = v___y_3281_;
v___y_3255_ = v___y_3294_;
v___y_3256_ = v___y_3283_;
v___y_3257_ = v___y_3284_;
v___y_3258_ = v___y_3285_;
v___y_3259_ = v___y_3286_;
v___y_3260_ = v___y_3287_;
v___y_3261_ = v___y_3288_;
v___y_3262_ = v___y_3289_;
v___y_3263_ = v___y_3290_;
v___y_3264_ = v___y_3291_;
v___y_3265_ = v___y_3292_;
v___y_3266_ = v___y_3293_;
v___y_3267_ = v___x_3300_;
goto v___jp_3252_;
}
}
}
else
{
lean_inc(v___y_3283_);
v___y_3253_ = v___y_3280_;
v___y_3254_ = v___y_3281_;
v___y_3255_ = v___y_3294_;
v___y_3256_ = v___y_3283_;
v___y_3257_ = v___y_3284_;
v___y_3258_ = v___y_3285_;
v___y_3259_ = v___y_3286_;
v___y_3260_ = v___y_3287_;
v___y_3261_ = v___y_3288_;
v___y_3262_ = v___y_3289_;
v___y_3263_ = v___y_3290_;
v___y_3264_ = v___y_3291_;
v___y_3265_ = v___y_3292_;
v___y_3266_ = v___y_3293_;
v___y_3267_ = v___y_3283_;
goto v___jp_3252_;
}
}
v___jp_3303_:
{
lean_object* v___x_3321_; 
v___x_3321_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_3304_, v___y_3318_, v___y_3308_, v___y_3320_, v___y_3310_, v___y_3315_, v___y_3319_);
if (lean_ptr_tag(v___x_3321_) == 0)
{
lean_object* v_a_3322_; lean_object* v_a_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v_a_3322_ = lean_ctor_get(v___x_3321_, 0);
lean_inc(v_a_3322_);
v_a_3323_ = lean_ctor_get(v___x_3321_, 1);
lean_inc(v_a_3323_);
lean_dec_ref_known(v___x_3321_, 2);
v___x_3324_ = lean_box(0);
v___x_3325_ = lean_mk_empty_array_with_capacity(v___y_3313_);
v___x_3326_ = lean_array_push(v___x_3325_, v_a_3322_);
v___x_3327_ = l_Lean_Fmt_TaggedDoc_empty;
if (!lean_is_scalar(v___y_3306_))
{
lean_object* v_val_3328_; lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3335_; 
v_val_3328_ = lean_ctor_get(v___y_3306_, 0);
v_isSharedCheck_3335_ = !lean_is_exclusive(v___y_3306_);
if (v_isSharedCheck_3335_ == 0)
{
v___x_3330_ = v___y_3306_;
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
else
{
lean_inc(v_val_3328_);
lean_dec(v___y_3306_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
lean_object* v___x_3333_; 
if (v_isShared_3331_ == 0)
{
v___x_3333_ = v___x_3330_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v_val_3328_);
v___x_3333_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
v___y_3280_ = v___x_3326_;
v___y_3281_ = v___y_3305_;
v___y_3282_ = v___y_3307_;
v___y_3283_ = v___x_3324_;
v___y_3284_ = v___x_3327_;
v___y_3285_ = v___y_3309_;
v___y_3286_ = v___y_3311_;
v___y_3287_ = v___y_3312_;
v___y_3288_ = v___y_3313_;
v___y_3289_ = v___y_3314_;
v___y_3290_ = v___y_3315_;
v___y_3291_ = v___y_3316_;
v___y_3292_ = v___y_3317_;
v___y_3293_ = v_a_3323_;
v___y_3294_ = v___x_3333_;
goto v___jp_3279_;
}
}
}
else
{
v___y_3280_ = v___x_3326_;
v___y_3281_ = v___y_3305_;
v___y_3282_ = v___y_3307_;
v___y_3283_ = v___x_3324_;
v___y_3284_ = v___x_3327_;
v___y_3285_ = v___y_3309_;
v___y_3286_ = v___y_3311_;
v___y_3287_ = v___y_3312_;
v___y_3288_ = v___y_3313_;
v___y_3289_ = v___y_3314_;
v___y_3290_ = v___y_3315_;
v___y_3291_ = v___y_3316_;
v___y_3292_ = v___y_3317_;
v___y_3293_ = v_a_3323_;
v___y_3294_ = v___x_3324_;
goto v___jp_3279_;
}
}
else
{
lean_dec(v___y_3317_);
lean_dec(v___y_3316_);
lean_dec(v___y_3314_);
lean_dec(v___y_3312_);
lean_dec(v___y_3311_);
lean_dec(v___y_3309_);
lean_dec(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec(v___y_3305_);
return v___x_3321_;
}
}
v___jp_3338_:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; uint8_t v___x_3360_; 
v___x_3356_ = lean_unsigned_to_nat(7u);
v___x_3357_ = l_Lean_Syntax_getArg(v_x_3249_, v___x_3356_);
lean_dec(v_x_3249_);
v___x_3358_ = ((lean_object*)(l_Lean_Fmt_fmtMacroRules___closed__0));
lean_inc_ref(v___y_3340_);
v___x_3359_ = l_Lean_Name_mkStr4(v___x_3336_, v___x_3337_, v___y_3340_, v___x_3358_);
lean_inc(v___x_3357_);
v___x_3360_ = l_Lean_Syntax_isOfKind(v___x_3357_, v___x_3359_);
lean_dec(v___x_3359_);
if (v___x_3360_ == 0)
{
lean_object* v___x_3361_; lean_object* v___x_3362_; 
lean_dec(v___x_3357_);
lean_dec(v_expectedType_x3f_3353_);
lean_dec(v_leTk_x3f_3352_);
lean_dec(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec(v___y_3349_);
lean_dec(v___y_3347_);
lean_dec(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec(v___y_3342_);
lean_dec(v___y_3341_);
lean_dec(v___y_3339_);
v___x_3361_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3361_);
lean_ctor_set(v___x_3362_, 1, v___y_3355_);
return v___x_3362_;
}
else
{
if (!lean_is_scalar(v___y_3342_))
{
lean_object* v_val_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3371_; 
v_val_3364_ = lean_ctor_get(v___y_3342_, 0);
v_isSharedCheck_3371_ = !lean_is_exclusive(v___y_3342_);
if (v_isSharedCheck_3371_ == 0)
{
v___x_3366_ = v___y_3342_;
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_val_3364_);
lean_dec(v___y_3342_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v___x_3369_; 
if (v_isShared_3367_ == 0)
{
v___x_3369_ = v___x_3366_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v_val_3364_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
v___y_3304_ = v___y_3339_;
v___y_3305_ = v___x_3357_;
v___y_3306_ = v___y_3341_;
v___y_3307_ = v_expectedType_x3f_3353_;
v___y_3308_ = v___y_3343_;
v___y_3309_ = v___y_3344_;
v___y_3310_ = v___y_3345_;
v___y_3311_ = v___y_3346_;
v___y_3312_ = v___y_3347_;
v___y_3313_ = v___y_3348_;
v___y_3314_ = v___y_3349_;
v___y_3315_ = v___y_3354_;
v___y_3316_ = v_leTk_x3f_3352_;
v___y_3317_ = v___y_3350_;
v___y_3318_ = v___y_3351_;
v___y_3319_ = v___y_3355_;
v___y_3320_ = v___x_3369_;
goto v___jp_3303_;
}
}
}
else
{
lean_object* v___x_3363_; 
v___x_3363_ = lean_box(0);
v___y_3304_ = v___y_3339_;
v___y_3305_ = v___x_3357_;
v___y_3306_ = v___y_3341_;
v___y_3307_ = v_expectedType_x3f_3353_;
v___y_3308_ = v___y_3343_;
v___y_3309_ = v___y_3344_;
v___y_3310_ = v___y_3345_;
v___y_3311_ = v___y_3346_;
v___y_3312_ = v___y_3347_;
v___y_3313_ = v___y_3348_;
v___y_3314_ = v___y_3349_;
v___y_3315_ = v___y_3354_;
v___y_3316_ = v_leTk_x3f_3352_;
v___y_3317_ = v___y_3350_;
v___y_3318_ = v___y_3351_;
v___y_3319_ = v___y_3355_;
v___y_3320_ = v___x_3363_;
goto v___jp_3303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElabRules___boxed(lean_object* v_x_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_){
_start:
{
lean_object* v_res_3509_; 
v_res_3509_ = l_Lean_Fmt_fmtElabRules(v_x_3506_, v_a_3507_, v_a_3508_);
lean_dec_ref(v_a_3507_);
return v_res_3509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1(){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3516_ = l_Lean_Fmt_fmtAttribute;
v___x_3517_ = ((lean_object*)(l_Lean_Fmt_fmtElabRules___closed__1));
v___x_3518_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___closed__1));
v___x_3519_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtElabRules___boxed), 3, 0);
v___x_3520_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3516_, v___x_3517_, v___x_3518_, v___x_3519_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1___boxed(lean_object* v_a_3521_){
_start:
{
lean_object* v_res_3522_; 
v_res_3522_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1();
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab(lean_object* v_x_3535_, lean_object* v_a_3536_, lean_object* v_a_3537_){
_start:
{
lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3542_; lean_object* v___y_3543_; lean_object* v___y_3544_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; lean_object* v___y_3582_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3612_; lean_object* v___y_3613_; lean_object* v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3648_; lean_object* v___y_3649_; lean_object* v___y_3650_; lean_object* v___y_3651_; lean_object* v___y_3652_; lean_object* v___y_3653_; lean_object* v___y_3654_; lean_object* v___y_3655_; lean_object* v___y_3656_; lean_object* v___y_3657_; lean_object* v___y_3658_; lean_object* v___y_3659_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v___y_3662_; lean_object* v___y_3663_; lean_object* v___y_3664_; lean_object* v___y_3665_; lean_object* v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___y_3688_; lean_object* v___y_3689_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v_leTk_x3f_3696_; lean_object* v_expectedType_x3f_3697_; lean_object* v___y_3698_; lean_object* v___y_3699_; lean_object* v___x_3711_; uint8_t v___x_3712_; 
v___x_3711_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__1));
lean_inc(v_x_3535_);
v___x_3712_ = l_Lean_Syntax_isOfKind(v_x_3535_, v___x_3711_);
if (v___x_3712_ == 0)
{
lean_object* v___x_3713_; lean_object* v___x_3714_; 
lean_dec(v_x_3535_);
v___x_3713_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3714_, 0, v___x_3713_);
lean_ctor_set(v___x_3714_, 1, v_a_3537_);
return v___x_3714_;
}
else
{
lean_object* v___x_3715_; lean_object* v___y_3717_; lean_object* v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v_namedPrio_x3f_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3771_; lean_object* v___y_3772_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v_namedName_x3f_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v_prec_x3f_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v_attributes_x3f_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v_docComment_x3f_3849_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___x_3865_; uint8_t v___x_3866_; 
v___x_3715_ = lean_unsigned_to_nat(0u);
v___x_3865_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3715_);
v___x_3866_ = l_Lean_Syntax_isNone(v___x_3865_);
if (v___x_3866_ == 0)
{
lean_object* v___x_3867_; uint8_t v___x_3868_; 
v___x_3867_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3865_);
v___x_3868_ = l_Lean_Syntax_matchesNull(v___x_3865_, v___x_3867_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; 
lean_dec(v___x_3865_);
lean_dec(v_x_3535_);
v___x_3869_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
lean_ctor_set(v___x_3870_, 1, v_a_3537_);
return v___x_3870_;
}
else
{
lean_object* v_docComment_x3f_3871_; lean_object* v___x_3872_; uint8_t v___x_3873_; 
v_docComment_x3f_3871_ = l_Lean_Syntax_getArg(v___x_3865_, v___x_3715_);
lean_dec(v___x_3865_);
v___x_3872_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_3871_);
v___x_3873_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_3871_, v___x_3872_);
if (v___x_3873_ == 0)
{
lean_object* v___x_3874_; lean_object* v___x_3875_; 
lean_dec(v_docComment_x3f_3871_);
lean_dec(v_x_3535_);
v___x_3874_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3875_, 0, v___x_3874_);
lean_ctor_set(v___x_3875_, 1, v_a_3537_);
return v___x_3875_;
}
else
{
lean_object* v___x_3876_; 
v___x_3876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3876_, 0, v_docComment_x3f_3871_);
v_docComment_x3f_3849_ = v___x_3876_;
v___y_3850_ = v_a_3536_;
v___y_3851_ = v_a_3537_;
goto v___jp_3848_;
}
}
}
else
{
lean_object* v___x_3877_; 
lean_dec(v___x_3865_);
v___x_3877_ = lean_box(0);
v_docComment_x3f_3849_ = v___x_3877_;
v___y_3850_ = v_a_3536_;
v___y_3851_ = v_a_3537_;
goto v___jp_3848_;
}
v___jp_3716_:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; size_t v_sz_3733_; size_t v___x_3734_; lean_object* v___x_3735_; 
v___x_3730_ = lean_unsigned_to_nat(7u);
v___x_3731_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3730_);
v___x_3732_ = l_Lean_Syntax_getArgs(v___x_3731_);
lean_dec(v___x_3731_);
v_sz_3733_ = lean_array_size(v___x_3732_);
v___x_3734_ = ((size_t)0ULL);
v___x_3735_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_3733_, v___x_3734_, v___x_3732_);
if (!lean_is_scalar(v___x_3735_))
{
lean_object* v_val_3738_; lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3769_; 
v_val_3738_ = lean_ctor_get(v___x_3735_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3735_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3740_ = v___x_3735_;
v_isShared_3741_ = v_isSharedCheck_3769_;
goto v_resetjp_3739_;
}
else
{
lean_inc(v_val_3738_);
lean_dec(v___x_3735_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3769_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; uint8_t v___x_3745_; 
v___x_3742_ = lean_unsigned_to_nat(8u);
v___x_3743_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3742_);
lean_dec(v_x_3535_);
v___x_3744_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__3));
lean_inc(v___x_3743_);
v___x_3745_ = l_Lean_Syntax_isOfKind(v___x_3743_, v___x_3744_);
if (v___x_3745_ == 0)
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
lean_dec(v___x_3743_);
lean_del_object(v___x_3740_);
lean_dec(v_val_3738_);
lean_dec(v_namedPrio_x3f_3727_);
lean_dec(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec(v___y_3722_);
lean_dec(v___y_3720_);
lean_dec(v___y_3717_);
v___x_3746_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3747_, 0, v___x_3746_);
lean_ctor_set(v___x_3747_, 1, v___y_3729_);
return v___x_3747_;
}
else
{
lean_object* v___x_3748_; lean_object* v___x_3749_; uint8_t v___x_3750_; 
v___x_3748_ = l_Lean_Syntax_getArg(v___x_3743_, v___y_3723_);
v___x_3749_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_3748_);
v___x_3750_ = l_Lean_Syntax_isOfKind(v___x_3748_, v___x_3749_);
if (v___x_3750_ == 0)
{
lean_object* v___x_3751_; lean_object* v___x_3752_; 
lean_dec(v___x_3748_);
lean_dec(v___x_3743_);
lean_del_object(v___x_3740_);
lean_dec(v_val_3738_);
lean_dec(v_namedPrio_x3f_3727_);
lean_dec(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec(v___y_3722_);
lean_dec(v___y_3720_);
lean_dec(v___y_3717_);
v___x_3751_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3752_, 0, v___x_3751_);
lean_ctor_set(v___x_3752_, 1, v___y_3729_);
return v___x_3752_;
}
else
{
lean_object* v_colonTk_3753_; lean_object* v___x_3754_; uint8_t v___x_3755_; 
v_colonTk_3753_ = l_Lean_Syntax_getArg(v___x_3743_, v___x_3715_);
v___x_3754_ = l_Lean_Syntax_getArg(v___x_3743_, v___y_3719_);
v___x_3755_ = l_Lean_Syntax_isNone(v___x_3754_);
if (v___x_3755_ == 0)
{
uint8_t v___x_3756_; 
lean_inc(v___x_3754_);
v___x_3756_ = l_Lean_Syntax_matchesNull(v___x_3754_, v___y_3719_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; lean_object* v___x_3758_; 
lean_dec(v___x_3754_);
lean_dec(v_colonTk_3753_);
lean_dec(v___x_3748_);
lean_dec(v___x_3743_);
lean_del_object(v___x_3740_);
lean_dec(v_val_3738_);
lean_dec(v_namedPrio_x3f_3727_);
lean_dec(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec(v___y_3722_);
lean_dec(v___y_3720_);
lean_dec(v___y_3717_);
v___x_3757_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3758_, 0, v___x_3757_);
lean_ctor_set(v___x_3758_, 1, v___y_3729_);
return v___x_3758_;
}
else
{
lean_object* v_expectedType_x3f_3759_; uint8_t v___x_3760_; 
v_expectedType_x3f_3759_ = l_Lean_Syntax_getArg(v___x_3754_, v___y_3723_);
lean_inc(v_expectedType_x3f_3759_);
v___x_3760_ = l_Lean_Syntax_isOfKind(v_expectedType_x3f_3759_, v___x_3749_);
if (v___x_3760_ == 0)
{
lean_object* v___x_3761_; lean_object* v___x_3762_; 
lean_dec(v_expectedType_x3f_3759_);
lean_dec(v___x_3754_);
lean_dec(v_colonTk_3753_);
lean_dec(v___x_3748_);
lean_dec(v___x_3743_);
lean_del_object(v___x_3740_);
lean_dec(v_val_3738_);
lean_dec(v_namedPrio_x3f_3727_);
lean_dec(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec(v___y_3722_);
lean_dec(v___y_3720_);
lean_dec(v___y_3717_);
v___x_3761_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
lean_ctor_set(v___x_3762_, 1, v___y_3729_);
return v___x_3762_;
}
else
{
lean_object* v_leTk_x3f_3763_; lean_object* v___x_3765_; 
v_leTk_x3f_3763_ = l_Lean_Syntax_getArg(v___x_3754_, v___x_3715_);
lean_dec(v___x_3754_);
if (v_isShared_3741_ == 0)
{
lean_ctor_set(v___x_3740_, 0, v_leTk_x3f_3763_);
v___x_3765_ = v___x_3740_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v_leTk_x3f_3763_);
v___x_3765_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3766_, 0, v_expectedType_x3f_3759_);
v___y_3681_ = v_val_3738_;
v___y_3682_ = v_namedPrio_x3f_3727_;
v___y_3683_ = v___x_3748_;
v___y_3684_ = v_colonTk_3753_;
v___y_3685_ = v___y_3720_;
v___y_3686_ = v___y_3722_;
v___y_3687_ = v___y_3721_;
v___y_3688_ = v___y_3723_;
v___y_3689_ = v___y_3726_;
v___y_3690_ = v___y_3717_;
v___y_3691_ = v___y_3718_;
v___y_3692_ = v___y_3719_;
v___y_3693_ = v___x_3743_;
v___y_3694_ = v___y_3725_;
v___y_3695_ = v___y_3724_;
v_leTk_x3f_3696_ = v___x_3765_;
v_expectedType_x3f_3697_ = v___x_3766_;
v___y_3698_ = v___y_3728_;
v___y_3699_ = v___y_3729_;
goto v___jp_3680_;
}
}
}
}
else
{
lean_object* v___x_3768_; 
lean_dec(v___x_3754_);
lean_del_object(v___x_3740_);
v___x_3768_ = lean_box(0);
v___y_3681_ = v_val_3738_;
v___y_3682_ = v_namedPrio_x3f_3727_;
v___y_3683_ = v___x_3748_;
v___y_3684_ = v_colonTk_3753_;
v___y_3685_ = v___y_3720_;
v___y_3686_ = v___y_3722_;
v___y_3687_ = v___y_3721_;
v___y_3688_ = v___y_3723_;
v___y_3689_ = v___y_3726_;
v___y_3690_ = v___y_3717_;
v___y_3691_ = v___y_3718_;
v___y_3692_ = v___y_3719_;
v___y_3693_ = v___x_3743_;
v___y_3694_ = v___y_3725_;
v___y_3695_ = v___y_3724_;
v_leTk_x3f_3696_ = v___x_3768_;
v_expectedType_x3f_3697_ = v___x_3768_;
v___y_3698_ = v___y_3728_;
v___y_3699_ = v___y_3729_;
goto v___jp_3680_;
}
}
}
}
}
else
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
lean_dec(v_namedPrio_x3f_3727_);
lean_dec(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec(v___y_3722_);
lean_dec(v___y_3720_);
lean_dec(v___y_3717_);
lean_dec(v_x_3535_);
v___x_3736_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3737_, 0, v___x_3736_);
lean_ctor_set(v___x_3737_, 1, v___y_3729_);
return v___x_3737_;
}
}
v___jp_3770_:
{
lean_object* v___x_3783_; lean_object* v___x_3784_; uint8_t v___x_3785_; 
v___x_3783_ = lean_unsigned_to_nat(6u);
v___x_3784_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3783_);
v___x_3785_ = l_Lean_Syntax_isNone(v___x_3784_);
if (v___x_3785_ == 0)
{
uint8_t v___x_3786_; 
lean_inc(v___x_3784_);
v___x_3786_ = l_Lean_Syntax_matchesNull(v___x_3784_, v___y_3776_);
if (v___x_3786_ == 0)
{
lean_object* v___x_3787_; lean_object* v___x_3788_; 
lean_dec(v___x_3784_);
lean_dec(v_namedName_x3f_3780_);
lean_dec(v___y_3779_);
lean_dec(v___y_3778_);
lean_dec(v___y_3777_);
lean_dec(v___y_3773_);
lean_dec(v___y_3771_);
lean_dec(v_x_3535_);
v___x_3787_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3787_);
lean_ctor_set(v___x_3788_, 1, v___y_3782_);
return v___x_3788_;
}
else
{
lean_object* v_namedPrio_x3f_3789_; lean_object* v___x_3790_; uint8_t v___x_3791_; 
v_namedPrio_x3f_3789_ = l_Lean_Syntax_getArg(v___x_3784_, v___x_3715_);
lean_dec(v___x_3784_);
v___x_3790_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_3789_);
v___x_3791_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_3789_, v___x_3790_);
if (v___x_3791_ == 0)
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
lean_dec(v_namedPrio_x3f_3789_);
lean_dec(v_namedName_x3f_3780_);
lean_dec(v___y_3779_);
lean_dec(v___y_3778_);
lean_dec(v___y_3777_);
lean_dec(v___y_3773_);
lean_dec(v___y_3771_);
lean_dec(v_x_3535_);
v___x_3792_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
lean_ctor_set(v___x_3793_, 1, v___y_3782_);
return v___x_3793_;
}
else
{
lean_object* v___x_3794_; 
v___x_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3794_, 0, v_namedPrio_x3f_3789_);
v___y_3717_ = v___y_3771_;
v___y_3718_ = v___y_3772_;
v___y_3719_ = v___y_3774_;
v___y_3720_ = v___y_3773_;
v___y_3721_ = v___y_3775_;
v___y_3722_ = v_namedName_x3f_3780_;
v___y_3723_ = v___y_3776_;
v___y_3724_ = v___y_3779_;
v___y_3725_ = v___y_3778_;
v___y_3726_ = v___y_3777_;
v_namedPrio_x3f_3727_ = v___x_3794_;
v___y_3728_ = v___y_3781_;
v___y_3729_ = v___y_3782_;
goto v___jp_3716_;
}
}
}
else
{
lean_object* v___x_3795_; 
lean_dec(v___x_3784_);
v___x_3795_ = lean_box(0);
v___y_3717_ = v___y_3771_;
v___y_3718_ = v___y_3772_;
v___y_3719_ = v___y_3774_;
v___y_3720_ = v___y_3773_;
v___y_3721_ = v___y_3775_;
v___y_3722_ = v_namedName_x3f_3780_;
v___y_3723_ = v___y_3776_;
v___y_3724_ = v___y_3779_;
v___y_3725_ = v___y_3778_;
v___y_3726_ = v___y_3777_;
v_namedPrio_x3f_3727_ = v___x_3795_;
v___y_3728_ = v___y_3781_;
v___y_3729_ = v___y_3782_;
goto v___jp_3716_;
}
}
v___jp_3796_:
{
lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
v___x_3808_ = lean_unsigned_to_nat(5u);
v___x_3809_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3808_);
v___x_3810_ = l_Lean_Syntax_isNone(v___x_3809_);
if (v___x_3810_ == 0)
{
uint8_t v___x_3811_; 
lean_inc(v___x_3809_);
v___x_3811_ = l_Lean_Syntax_matchesNull(v___x_3809_, v___y_3802_);
if (v___x_3811_ == 0)
{
lean_object* v___x_3812_; lean_object* v___x_3813_; 
lean_dec(v___x_3809_);
lean_dec(v_prec_x3f_3805_);
lean_dec(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec(v___y_3800_);
lean_dec(v___y_3797_);
lean_dec(v_x_3535_);
v___x_3812_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
lean_ctor_set(v___x_3813_, 1, v___y_3807_);
return v___x_3813_;
}
else
{
lean_object* v_namedName_x3f_3814_; lean_object* v___x_3815_; uint8_t v___x_3816_; 
v_namedName_x3f_3814_ = l_Lean_Syntax_getArg(v___x_3809_, v___x_3715_);
lean_dec(v___x_3809_);
v___x_3815_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_3814_);
v___x_3816_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_3814_, v___x_3815_);
if (v___x_3816_ == 0)
{
lean_object* v___x_3817_; lean_object* v___x_3818_; 
lean_dec(v_namedName_x3f_3814_);
lean_dec(v_prec_x3f_3805_);
lean_dec(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec(v___y_3800_);
lean_dec(v___y_3797_);
lean_dec(v_x_3535_);
v___x_3817_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3817_);
lean_ctor_set(v___x_3818_, 1, v___y_3807_);
return v___x_3818_;
}
else
{
lean_object* v___x_3819_; 
v___x_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3819_, 0, v_namedName_x3f_3814_);
v___y_3771_ = v___y_3797_;
v___y_3772_ = v___y_3798_;
v___y_3773_ = v___y_3800_;
v___y_3774_ = v___y_3799_;
v___y_3775_ = v___y_3801_;
v___y_3776_ = v___y_3802_;
v___y_3777_ = v___y_3804_;
v___y_3778_ = v_prec_x3f_3805_;
v___y_3779_ = v___y_3803_;
v_namedName_x3f_3780_ = v___x_3819_;
v___y_3781_ = v___y_3806_;
v___y_3782_ = v___y_3807_;
goto v___jp_3770_;
}
}
}
else
{
lean_object* v___x_3820_; 
lean_dec(v___x_3809_);
v___x_3820_ = lean_box(0);
v___y_3771_ = v___y_3797_;
v___y_3772_ = v___y_3798_;
v___y_3773_ = v___y_3800_;
v___y_3774_ = v___y_3799_;
v___y_3775_ = v___y_3801_;
v___y_3776_ = v___y_3802_;
v___y_3777_ = v___y_3804_;
v___y_3778_ = v_prec_x3f_3805_;
v___y_3779_ = v___y_3803_;
v_namedName_x3f_3780_ = v___x_3820_;
v___y_3781_ = v___y_3806_;
v___y_3782_ = v___y_3807_;
goto v___jp_3770_;
}
}
v___jp_3821_:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; uint8_t v___x_3830_; 
v___x_3827_ = lean_unsigned_to_nat(2u);
v___x_3828_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3827_);
v___x_3829_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v___x_3828_);
v___x_3830_ = l_Lean_Syntax_isOfKind(v___x_3828_, v___x_3829_);
if (v___x_3830_ == 0)
{
lean_object* v___x_3831_; lean_object* v___x_3832_; 
lean_dec(v___x_3828_);
lean_dec(v_attributes_x3f_3824_);
lean_dec(v___y_3822_);
lean_dec(v_x_3535_);
v___x_3831_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
lean_ctor_set(v___x_3832_, 1, v___y_3826_);
return v___x_3832_;
}
else
{
lean_object* v___x_3833_; lean_object* v_elabTk_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; uint8_t v___x_3837_; 
v___x_3833_ = lean_unsigned_to_nat(3u);
v_elabTk_3834_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3833_);
v___x_3835_ = lean_unsigned_to_nat(4u);
v___x_3836_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3835_);
v___x_3837_ = l_Lean_Syntax_isNone(v___x_3836_);
if (v___x_3837_ == 0)
{
uint8_t v___x_3838_; 
lean_inc(v___x_3836_);
v___x_3838_ = l_Lean_Syntax_matchesNull(v___x_3836_, v___y_3823_);
if (v___x_3838_ == 0)
{
lean_object* v___x_3839_; lean_object* v___x_3840_; 
lean_dec(v___x_3836_);
lean_dec(v_elabTk_3834_);
lean_dec(v___x_3828_);
lean_dec(v_attributes_x3f_3824_);
lean_dec(v___y_3822_);
lean_dec(v_x_3535_);
v___x_3839_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3839_);
lean_ctor_set(v___x_3840_, 1, v___y_3826_);
return v___x_3840_;
}
else
{
lean_object* v_prec_x3f_3841_; lean_object* v___x_3842_; uint8_t v___x_3843_; 
v_prec_x3f_3841_ = l_Lean_Syntax_getArg(v___x_3836_, v___x_3715_);
lean_dec(v___x_3836_);
v___x_3842_ = ((lean_object*)(l_Lean_Fmt_fmtPrecedence___closed__3));
lean_inc(v_prec_x3f_3841_);
v___x_3843_ = l_Lean_Syntax_isOfKind(v_prec_x3f_3841_, v___x_3842_);
if (v___x_3843_ == 0)
{
lean_object* v___x_3844_; lean_object* v___x_3845_; 
lean_dec(v_prec_x3f_3841_);
lean_dec(v_elabTk_3834_);
lean_dec(v___x_3828_);
lean_dec(v_attributes_x3f_3824_);
lean_dec(v___y_3822_);
lean_dec(v_x_3535_);
v___x_3844_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3845_, 0, v___x_3844_);
lean_ctor_set(v___x_3845_, 1, v___y_3826_);
return v___x_3845_;
}
else
{
lean_object* v___x_3846_; 
v___x_3846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3846_, 0, v_prec_x3f_3841_);
v___y_3797_ = v___x_3828_;
v___y_3798_ = v___x_3833_;
v___y_3799_ = v___x_3827_;
v___y_3800_ = v___y_3822_;
v___y_3801_ = v___x_3835_;
v___y_3802_ = v___y_3823_;
v___y_3803_ = v_elabTk_3834_;
v___y_3804_ = v_attributes_x3f_3824_;
v_prec_x3f_3805_ = v___x_3846_;
v___y_3806_ = v___y_3825_;
v___y_3807_ = v___y_3826_;
goto v___jp_3796_;
}
}
}
else
{
lean_object* v___x_3847_; 
lean_dec(v___x_3836_);
v___x_3847_ = lean_box(0);
v___y_3797_ = v___x_3828_;
v___y_3798_ = v___x_3833_;
v___y_3799_ = v___x_3827_;
v___y_3800_ = v___y_3822_;
v___y_3801_ = v___x_3835_;
v___y_3802_ = v___y_3823_;
v___y_3803_ = v_elabTk_3834_;
v___y_3804_ = v_attributes_x3f_3824_;
v_prec_x3f_3805_ = v___x_3847_;
v___y_3806_ = v___y_3825_;
v___y_3807_ = v___y_3826_;
goto v___jp_3796_;
}
}
}
v___jp_3848_:
{
lean_object* v___x_3852_; lean_object* v___x_3853_; uint8_t v___x_3854_; 
v___x_3852_ = lean_unsigned_to_nat(1u);
v___x_3853_ = l_Lean_Syntax_getArg(v_x_3535_, v___x_3852_);
v___x_3854_ = l_Lean_Syntax_isNone(v___x_3853_);
if (v___x_3854_ == 0)
{
uint8_t v___x_3855_; 
lean_inc(v___x_3853_);
v___x_3855_ = l_Lean_Syntax_matchesNull(v___x_3853_, v___x_3852_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; lean_object* v___x_3857_; 
lean_dec(v___x_3853_);
lean_dec(v_docComment_x3f_3849_);
lean_dec(v_x_3535_);
v___x_3856_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3857_, 0, v___x_3856_);
lean_ctor_set(v___x_3857_, 1, v___y_3851_);
return v___x_3857_;
}
else
{
lean_object* v_attributes_x3f_3858_; lean_object* v___x_3859_; uint8_t v___x_3860_; 
v_attributes_x3f_3858_ = l_Lean_Syntax_getArg(v___x_3853_, v___x_3715_);
lean_dec(v___x_3853_);
v___x_3859_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_3858_);
v___x_3860_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_3858_, v___x_3859_);
if (v___x_3860_ == 0)
{
lean_object* v___x_3861_; lean_object* v___x_3862_; 
lean_dec(v_attributes_x3f_3858_);
lean_dec(v_docComment_x3f_3849_);
lean_dec(v_x_3535_);
v___x_3861_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3862_, 0, v___x_3861_);
lean_ctor_set(v___x_3862_, 1, v___y_3851_);
return v___x_3862_;
}
else
{
lean_object* v___x_3863_; 
v___x_3863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3863_, 0, v_attributes_x3f_3858_);
v___y_3822_ = v_docComment_x3f_3849_;
v___y_3823_ = v___x_3852_;
v_attributes_x3f_3824_ = v___x_3863_;
v___y_3825_ = v___y_3850_;
v___y_3826_ = v___y_3851_;
goto v___jp_3821_;
}
}
}
else
{
lean_object* v___x_3864_; 
lean_dec(v___x_3853_);
v___x_3864_ = lean_box(0);
v___y_3822_ = v_docComment_x3f_3849_;
v___y_3823_ = v___x_3852_;
v_attributes_x3f_3824_ = v___x_3864_;
v___y_3825_ = v___y_3850_;
v___y_3826_ = v___y_3851_;
goto v___jp_3821_;
}
}
}
v___jp_3538_:
{
lean_object* v___x_3555_; 
v___x_3555_ = l_Lean_Fmt_fmtElabDeclarationSignature(v___y_3552_, v___y_3542_, v___y_3539_, v___y_3547_, v___y_3550_, v___y_3551_, v___y_3553_, v___y_3554_, v___y_3549_, v___y_3543_);
lean_dec_ref(v___y_3539_);
if (lean_ptr_tag(v___x_3555_) == 0)
{
lean_object* v_a_3556_; lean_object* v_a_3557_; uint8_t v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; 
v_a_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc(v_a_3556_);
v_a_3557_ = lean_ctor_get(v___x_3555_, 1);
lean_inc(v_a_3557_);
lean_dec_ref_known(v___x_3555_, 2);
v___x_3558_ = 0;
v___x_3559_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_3556_, v___y_3540_, v___y_3546_, v___x_3558_);
v___x_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3560_, 0, v___y_3548_);
v___x_3561_ = lean_mk_empty_array_with_capacity(v___y_3544_);
v___x_3562_ = lean_array_push(v___x_3561_, v___x_3560_);
v___x_3563_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_3541_, v___y_3545_, v___x_3562_, v___x_3559_, v___y_3549_, v_a_3557_);
lean_dec_ref(v___x_3562_);
return v___x_3563_;
}
else
{
lean_dec(v___y_3548_);
lean_dec_ref(v___y_3546_);
lean_dec(v___y_3545_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
return v___x_3555_;
}
}
v___jp_3564_:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3583_ = lean_mk_empty_array_with_capacity(v___y_3577_);
v___x_3584_ = lean_array_push(v___x_3583_, v___y_3581_);
v___x_3585_ = lean_array_push(v___x_3584_, v___y_3578_);
v___x_3586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3586_, 0, v___y_3567_);
v___x_3587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3587_, 0, v___y_3566_);
if (!lean_is_scalar(v___y_3576_))
{
lean_object* v_val_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3596_; 
v_val_3589_ = lean_ctor_get(v___y_3576_, 0);
v_isSharedCheck_3596_ = !lean_is_exclusive(v___y_3576_);
if (v_isSharedCheck_3596_ == 0)
{
v___x_3591_ = v___y_3576_;
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_val_3589_);
lean_dec(v___y_3576_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3594_; 
if (v_isShared_3592_ == 0)
{
v___x_3594_ = v___x_3591_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_val_3589_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
v___y_3539_ = v___x_3585_;
v___y_3540_ = v___y_3565_;
v___y_3541_ = v___y_3568_;
v___y_3542_ = v___y_3582_;
v___y_3543_ = v___y_3569_;
v___y_3544_ = v___y_3570_;
v___y_3545_ = v___y_3571_;
v___y_3546_ = v___y_3572_;
v___y_3547_ = v___y_3573_;
v___y_3548_ = v___y_3574_;
v___y_3549_ = v___y_3575_;
v___y_3550_ = v___x_3586_;
v___y_3551_ = v___x_3587_;
v___y_3552_ = v___y_3579_;
v___y_3553_ = v___y_3580_;
v___y_3554_ = v___x_3594_;
goto v___jp_3538_;
}
}
}
else
{
lean_object* v___x_3588_; 
v___x_3588_ = lean_box(0);
v___y_3539_ = v___x_3585_;
v___y_3540_ = v___y_3565_;
v___y_3541_ = v___y_3568_;
v___y_3542_ = v___y_3582_;
v___y_3543_ = v___y_3569_;
v___y_3544_ = v___y_3570_;
v___y_3545_ = v___y_3571_;
v___y_3546_ = v___y_3572_;
v___y_3547_ = v___y_3573_;
v___y_3548_ = v___y_3574_;
v___y_3549_ = v___y_3575_;
v___y_3550_ = v___x_3586_;
v___y_3551_ = v___x_3587_;
v___y_3552_ = v___y_3579_;
v___y_3553_ = v___y_3580_;
v___y_3554_ = v___x_3588_;
goto v___jp_3538_;
}
}
v___jp_3597_:
{
lean_object* v___x_3616_; 
v___x_3616_ = l_Lean_Fmt_fmt_x3f(v___y_3615_, v___y_3608_, v___y_3603_);
if (lean_ptr_tag(v___x_3616_) == 0)
{
lean_object* v_a_3617_; lean_object* v_a_3618_; lean_object* v___x_3619_; 
v_a_3617_ = lean_ctor_get(v___x_3616_, 0);
lean_inc(v_a_3617_);
v_a_3618_ = lean_ctor_get(v___x_3616_, 1);
lean_inc(v_a_3618_);
lean_dec_ref_known(v___x_3616_, 2);
v___x_3619_ = l_Lean_Fmt_fmtArray___redArg(v___y_3598_, v___y_3608_, v_a_3618_);
if (lean_ptr_tag(v___x_3619_) == 0)
{
lean_object* v_a_3620_; lean_object* v_a_3621_; lean_object* v___x_3622_; 
v_a_3620_ = lean_ctor_get(v___x_3619_, 0);
lean_inc(v_a_3620_);
v_a_3621_ = lean_ctor_get(v___x_3619_, 1);
lean_inc(v_a_3621_);
lean_dec_ref_known(v___x_3619_, 2);
v___x_3622_ = l_Lean_Fmt_fmt(v___y_3601_, v___y_3608_, v_a_3621_);
if (lean_ptr_tag(v___x_3622_) == 0)
{
lean_object* v_a_3623_; lean_object* v_a_3624_; lean_object* v___x_3625_; 
v_a_3623_ = lean_ctor_get(v___x_3622_, 0);
lean_inc(v_a_3623_);
v_a_3624_ = lean_ctor_get(v___x_3622_, 1);
lean_inc(v_a_3624_);
lean_dec_ref_known(v___x_3622_, 2);
v___x_3625_ = l_Lean_Fmt_fmt(v___y_3606_, v___y_3608_, v_a_3624_);
if (lean_ptr_tag(v___x_3625_) == 0)
{
lean_object* v_a_3626_; lean_object* v_a_3627_; lean_object* v___x_3628_; 
v_a_3626_ = lean_ctor_get(v___x_3625_, 0);
lean_inc(v_a_3626_);
v_a_3627_ = lean_ctor_get(v___x_3625_, 1);
lean_inc(v_a_3627_);
lean_dec_ref_known(v___x_3625_, 2);
v___x_3628_ = l_Lean_Fmt_Layouts_fill(v_a_3620_);
lean_dec(v_a_3620_);
if (!lean_is_scalar(v___y_3611_))
{
lean_object* v_val_3630_; lean_object* v___x_3632_; uint8_t v_isShared_3633_; uint8_t v_isSharedCheck_3637_; 
v_val_3630_ = lean_ctor_get(v___y_3611_, 0);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___y_3611_);
if (v_isSharedCheck_3637_ == 0)
{
v___x_3632_ = v___y_3611_;
v_isShared_3633_ = v_isSharedCheck_3637_;
goto v_resetjp_3631_;
}
else
{
lean_inc(v_val_3630_);
lean_dec(v___y_3611_);
v___x_3632_ = lean_box(0);
v_isShared_3633_ = v_isSharedCheck_3637_;
goto v_resetjp_3631_;
}
v_resetjp_3631_:
{
lean_object* v___x_3635_; 
if (v_isShared_3633_ == 0)
{
v___x_3635_ = v___x_3632_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v_val_3630_);
v___x_3635_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
v___y_3565_ = v_a_3623_;
v___y_3566_ = v___y_3599_;
v___y_3567_ = v___y_3600_;
v___y_3568_ = v___y_3602_;
v___y_3569_ = v_a_3627_;
v___y_3570_ = v___y_3604_;
v___y_3571_ = v___y_3605_;
v___y_3572_ = v_a_3626_;
v___y_3573_ = v___x_3628_;
v___y_3574_ = v___y_3607_;
v___y_3575_ = v___y_3608_;
v___y_3576_ = v___y_3609_;
v___y_3577_ = v___y_3610_;
v___y_3578_ = v_a_3617_;
v___y_3579_ = v___y_3612_;
v___y_3580_ = v___y_3613_;
v___y_3581_ = v___y_3614_;
v___y_3582_ = v___x_3635_;
goto v___jp_3564_;
}
}
}
else
{
lean_object* v___x_3629_; 
v___x_3629_ = lean_box(0);
v___y_3565_ = v_a_3623_;
v___y_3566_ = v___y_3599_;
v___y_3567_ = v___y_3600_;
v___y_3568_ = v___y_3602_;
v___y_3569_ = v_a_3627_;
v___y_3570_ = v___y_3604_;
v___y_3571_ = v___y_3605_;
v___y_3572_ = v_a_3626_;
v___y_3573_ = v___x_3628_;
v___y_3574_ = v___y_3607_;
v___y_3575_ = v___y_3608_;
v___y_3576_ = v___y_3609_;
v___y_3577_ = v___y_3610_;
v___y_3578_ = v_a_3617_;
v___y_3579_ = v___y_3612_;
v___y_3580_ = v___y_3613_;
v___y_3581_ = v___y_3614_;
v___y_3582_ = v___x_3629_;
goto v___jp_3564_;
}
}
else
{
lean_dec(v_a_3623_);
lean_dec(v_a_3620_);
lean_dec(v_a_3617_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3609_);
lean_dec(v___y_3607_);
lean_dec(v___y_3605_);
lean_dec(v___y_3602_);
lean_dec(v___y_3600_);
lean_dec(v___y_3599_);
return v___x_3625_;
}
}
else
{
lean_dec(v_a_3620_);
lean_dec(v_a_3617_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3609_);
lean_dec(v___y_3607_);
lean_dec(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec(v___y_3602_);
lean_dec(v___y_3600_);
lean_dec(v___y_3599_);
return v___x_3622_;
}
}
else
{
lean_object* v_a_3638_; lean_object* v_a_3639_; lean_object* v___x_3641_; uint8_t v_isShared_3642_; uint8_t v_isSharedCheck_3646_; 
lean_dec(v_a_3617_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3609_);
lean_dec(v___y_3607_);
lean_dec(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec(v___y_3602_);
lean_dec(v___y_3601_);
lean_dec(v___y_3600_);
lean_dec(v___y_3599_);
v_a_3638_ = lean_ctor_get(v___x_3619_, 0);
v_a_3639_ = lean_ctor_get(v___x_3619_, 1);
v_isSharedCheck_3646_ = !lean_is_exclusive(v___x_3619_);
if (v_isSharedCheck_3646_ == 0)
{
v___x_3641_ = v___x_3619_;
v_isShared_3642_ = v_isSharedCheck_3646_;
goto v_resetjp_3640_;
}
else
{
lean_inc(v_a_3639_);
lean_inc(v_a_3638_);
lean_dec(v___x_3619_);
v___x_3641_ = lean_box(0);
v_isShared_3642_ = v_isSharedCheck_3646_;
goto v_resetjp_3640_;
}
v_resetjp_3640_:
{
lean_object* v___x_3644_; 
if (v_isShared_3642_ == 0)
{
v___x_3644_ = v___x_3641_;
goto v_reusejp_3643_;
}
else
{
lean_object* v_reuseFailAlloc_3645_; 
v_reuseFailAlloc_3645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3645_, 0, v_a_3638_);
lean_ctor_set(v_reuseFailAlloc_3645_, 1, v_a_3639_);
v___x_3644_ = v_reuseFailAlloc_3645_;
goto v_reusejp_3643_;
}
v_reusejp_3643_:
{
return v___x_3644_;
}
}
}
}
else
{
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3609_);
lean_dec(v___y_3607_);
lean_dec(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec(v___y_3602_);
lean_dec(v___y_3601_);
lean_dec(v___y_3600_);
lean_dec(v___y_3599_);
lean_dec_ref(v___y_3598_);
return v___x_3616_;
}
}
v___jp_3647_:
{
lean_object* v___x_3666_; 
v___x_3666_ = l_Lean_Fmt_fmt_x3f(v___y_3665_, v___y_3658_, v___y_3663_);
if (lean_ptr_tag(v___x_3666_) == 0)
{
if (!lean_is_scalar(v___y_3649_))
{
lean_object* v_a_3670_; lean_object* v_a_3671_; lean_object* v_val_3672_; lean_object* v___x_3674_; uint8_t v_isShared_3675_; uint8_t v_isSharedCheck_3679_; 
v_a_3670_ = lean_ctor_get(v___x_3666_, 0);
lean_inc(v_a_3670_);
v_a_3671_ = lean_ctor_get(v___x_3666_, 1);
lean_inc(v_a_3671_);
lean_dec_ref_known(v___x_3666_, 2);
v_val_3672_ = lean_ctor_get(v___y_3649_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v___y_3649_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3674_ = v___y_3649_;
v_isShared_3675_ = v_isSharedCheck_3679_;
goto v_resetjp_3673_;
}
else
{
lean_inc(v_val_3672_);
lean_dec(v___y_3649_);
v___x_3674_ = lean_box(0);
v_isShared_3675_ = v_isSharedCheck_3679_;
goto v_resetjp_3673_;
}
v_resetjp_3673_:
{
lean_object* v___x_3677_; 
if (v_isShared_3675_ == 0)
{
v___x_3677_ = v___x_3674_;
goto v_reusejp_3676_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v_val_3672_);
v___x_3677_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3676_;
}
v_reusejp_3676_:
{
v___y_3598_ = v___y_3648_;
v___y_3599_ = v___y_3650_;
v___y_3600_ = v___y_3651_;
v___y_3601_ = v___y_3652_;
v___y_3602_ = v___y_3653_;
v___y_3603_ = v_a_3671_;
v___y_3604_ = v___y_3654_;
v___y_3605_ = v___y_3655_;
v___y_3606_ = v___y_3656_;
v___y_3607_ = v___y_3657_;
v___y_3608_ = v___y_3658_;
v___y_3609_ = v___y_3659_;
v___y_3610_ = v___y_3660_;
v___y_3611_ = v___y_3662_;
v___y_3612_ = v___y_3661_;
v___y_3613_ = v___y_3664_;
v___y_3614_ = v_a_3670_;
v___y_3615_ = v___x_3677_;
goto v___jp_3597_;
}
}
}
else
{
lean_object* v_a_3667_; lean_object* v_a_3668_; lean_object* v___x_3669_; 
v_a_3667_ = lean_ctor_get(v___x_3666_, 0);
lean_inc(v_a_3667_);
v_a_3668_ = lean_ctor_get(v___x_3666_, 1);
lean_inc(v_a_3668_);
lean_dec_ref_known(v___x_3666_, 2);
v___x_3669_ = lean_box(0);
v___y_3598_ = v___y_3648_;
v___y_3599_ = v___y_3650_;
v___y_3600_ = v___y_3651_;
v___y_3601_ = v___y_3652_;
v___y_3602_ = v___y_3653_;
v___y_3603_ = v_a_3668_;
v___y_3604_ = v___y_3654_;
v___y_3605_ = v___y_3655_;
v___y_3606_ = v___y_3656_;
v___y_3607_ = v___y_3657_;
v___y_3608_ = v___y_3658_;
v___y_3609_ = v___y_3659_;
v___y_3610_ = v___y_3660_;
v___y_3611_ = v___y_3662_;
v___y_3612_ = v___y_3661_;
v___y_3613_ = v___y_3664_;
v___y_3614_ = v_a_3667_;
v___y_3615_ = v___x_3669_;
goto v___jp_3597_;
}
}
else
{
lean_dec(v___y_3664_);
lean_dec(v___y_3662_);
lean_dec(v___y_3661_);
lean_dec(v___y_3659_);
lean_dec(v___y_3657_);
lean_dec(v___y_3656_);
lean_dec(v___y_3655_);
lean_dec(v___y_3653_);
lean_dec(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
return v___x_3666_;
}
}
v___jp_3680_:
{
lean_object* v_darrowTk_3700_; lean_object* v___x_3701_; 
v_darrowTk_3700_ = l_Lean_Syntax_getArg(v___y_3693_, v___y_3691_);
v___x_3701_ = l_Lean_Syntax_getArg(v___y_3693_, v___y_3687_);
lean_dec(v___y_3693_);
if (!lean_is_scalar(v___y_3686_))
{
lean_object* v_val_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3710_; 
v_val_3703_ = lean_ctor_get(v___y_3686_, 0);
v_isSharedCheck_3710_ = !lean_is_exclusive(v___y_3686_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3705_ = v___y_3686_;
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_val_3703_);
lean_dec(v___y_3686_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v___x_3708_; 
if (v_isShared_3706_ == 0)
{
v___x_3708_ = v___x_3705_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_val_3703_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
v___y_3648_ = v___y_3681_;
v___y_3649_ = v___y_3682_;
v___y_3650_ = v___y_3683_;
v___y_3651_ = v___y_3684_;
v___y_3652_ = v_darrowTk_3700_;
v___y_3653_ = v___y_3685_;
v___y_3654_ = v___y_3688_;
v___y_3655_ = v___y_3689_;
v___y_3656_ = v___x_3701_;
v___y_3657_ = v___y_3690_;
v___y_3658_ = v___y_3698_;
v___y_3659_ = v_expectedType_x3f_3697_;
v___y_3660_ = v___y_3692_;
v___y_3661_ = v___y_3695_;
v___y_3662_ = v___y_3694_;
v___y_3663_ = v___y_3699_;
v___y_3664_ = v_leTk_x3f_3696_;
v___y_3665_ = v___x_3708_;
goto v___jp_3647_;
}
}
}
else
{
lean_object* v___x_3702_; 
v___x_3702_ = lean_box(0);
v___y_3648_ = v___y_3681_;
v___y_3649_ = v___y_3682_;
v___y_3650_ = v___y_3683_;
v___y_3651_ = v___y_3684_;
v___y_3652_ = v_darrowTk_3700_;
v___y_3653_ = v___y_3685_;
v___y_3654_ = v___y_3688_;
v___y_3655_ = v___y_3689_;
v___y_3656_ = v___x_3701_;
v___y_3657_ = v___y_3690_;
v___y_3658_ = v___y_3698_;
v___y_3659_ = v_expectedType_x3f_3697_;
v___y_3660_ = v___y_3692_;
v___y_3661_ = v___y_3695_;
v___y_3662_ = v___y_3694_;
v___y_3663_ = v___y_3699_;
v___y_3664_ = v_leTk_x3f_3696_;
v___y_3665_ = v___x_3702_;
goto v___jp_3647_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtElab___boxed(lean_object* v_x_3878_, lean_object* v_a_3879_, lean_object* v_a_3880_){
_start:
{
lean_object* v_res_3881_; 
v_res_3881_ = l_Lean_Fmt_fmtElab(v_x_3878_, v_a_3879_, v_a_3880_);
lean_dec_ref(v_a_3879_);
return v_res_3881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1(){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3888_ = l_Lean_Fmt_fmtAttribute;
v___x_3889_ = ((lean_object*)(l_Lean_Fmt_fmtElab___closed__1));
v___x_3890_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___closed__1));
v___x_3891_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtElab___boxed), 3, 0);
v___x_3892_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3888_, v___x_3889_, v___x_3890_, v___x_3891_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1___boxed(lean_object* v_a_3893_){
_start:
{
lean_object* v_res_3894_; 
v_res_3894_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1();
return v_res_3894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate(lean_object* v_x_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_){
_start:
{
lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v___y_3908_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3915_; lean_object* v___y_3916_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v___y_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3972_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___y_3975_; lean_object* v___y_3976_; lean_object* v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v___y_3982_; lean_object* v___y_3983_; lean_object* v___y_3984_; lean_object* v___y_4000_; lean_object* v___y_4001_; lean_object* v___y_4002_; lean_object* v___y_4003_; lean_object* v___y_4004_; lean_object* v___y_4005_; lean_object* v_namedPrio_x3f_4006_; lean_object* v___y_4007_; lean_object* v___y_4008_; lean_object* v___x_4037_; uint8_t v___x_4038_; 
v___x_4037_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredicate___closed__1));
lean_inc(v_x_3901_);
v___x_4038_ = l_Lean_Syntax_isOfKind(v_x_3901_, v___x_4037_);
if (v___x_4038_ == 0)
{
lean_object* v___x_4039_; lean_object* v___x_4040_; 
lean_dec(v_x_3901_);
v___x_4039_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
lean_ctor_set(v___x_4040_, 1, v_a_3903_);
return v___x_4040_;
}
else
{
lean_object* v___x_4041_; lean_object* v___y_4043_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v_namedName_x3f_4048_; lean_object* v___y_4049_; lean_object* v___y_4050_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v_attrKind_x3f_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v_attributes_x3f_4089_; lean_object* v___y_4090_; lean_object* v___y_4091_; lean_object* v_docComment_x3f_4106_; lean_object* v___y_4107_; lean_object* v___y_4108_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4041_ = lean_unsigned_to_nat(0u);
v___x_4122_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4041_);
v___x_4123_ = l_Lean_Syntax_isNone(v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4124_; uint8_t v___x_4125_; 
v___x_4124_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4122_);
v___x_4125_ = l_Lean_Syntax_matchesNull(v___x_4122_, v___x_4124_);
if (v___x_4125_ == 0)
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_dec(v___x_4122_);
lean_dec(v_x_3901_);
v___x_4126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4126_);
lean_ctor_set(v___x_4127_, 1, v_a_3903_);
return v___x_4127_;
}
else
{
lean_object* v_docComment_x3f_4128_; lean_object* v___x_4129_; uint8_t v___x_4130_; 
v_docComment_x3f_4128_ = l_Lean_Syntax_getArg(v___x_4122_, v___x_4041_);
lean_dec(v___x_4122_);
v___x_4129_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__10));
lean_inc(v_docComment_x3f_4128_);
v___x_4130_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_4128_, v___x_4129_);
if (v___x_4130_ == 0)
{
lean_object* v___x_4131_; lean_object* v___x_4132_; 
lean_dec(v_docComment_x3f_4128_);
lean_dec(v_x_3901_);
v___x_4131_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4132_, 0, v___x_4131_);
lean_ctor_set(v___x_4132_, 1, v_a_3903_);
return v___x_4132_;
}
else
{
lean_object* v___x_4133_; 
v___x_4133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4133_, 0, v_docComment_x3f_4128_);
v_docComment_x3f_4106_ = v___x_4133_;
v___y_4107_ = v_a_3902_;
v___y_4108_ = v_a_3903_;
goto v___jp_4105_;
}
}
}
else
{
lean_object* v___x_4134_; 
lean_dec(v___x_4122_);
v___x_4134_ = lean_box(0);
v_docComment_x3f_4106_ = v___x_4134_;
v___y_4107_ = v_a_3902_;
v___y_4108_ = v_a_3903_;
goto v___jp_4105_;
}
v___jp_4042_:
{
lean_object* v___x_4051_; lean_object* v___x_4052_; uint8_t v___x_4053_; 
v___x_4051_ = lean_unsigned_to_nat(5u);
v___x_4052_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4051_);
v___x_4053_ = l_Lean_Syntax_isNone(v___x_4052_);
if (v___x_4053_ == 0)
{
uint8_t v___x_4054_; 
lean_inc(v___x_4052_);
v___x_4054_ = l_Lean_Syntax_matchesNull(v___x_4052_, v___y_4043_);
if (v___x_4054_ == 0)
{
lean_object* v___x_4055_; lean_object* v___x_4056_; 
lean_dec(v___x_4052_);
lean_dec(v_namedName_x3f_4048_);
lean_dec(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec(v___y_4045_);
lean_dec(v___y_4044_);
lean_dec(v_x_3901_);
v___x_4055_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4056_, 0, v___x_4055_);
lean_ctor_set(v___x_4056_, 1, v___y_4050_);
return v___x_4056_;
}
else
{
lean_object* v_namedPrio_x3f_4057_; lean_object* v___x_4058_; uint8_t v___x_4059_; 
v_namedPrio_x3f_4057_ = l_Lean_Syntax_getArg(v___x_4052_, v___x_4041_);
lean_dec(v___x_4052_);
v___x_4058_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__3));
lean_inc(v_namedPrio_x3f_4057_);
v___x_4059_ = l_Lean_Syntax_isOfKind(v_namedPrio_x3f_4057_, v___x_4058_);
if (v___x_4059_ == 0)
{
lean_object* v___x_4060_; lean_object* v___x_4061_; 
lean_dec(v_namedPrio_x3f_4057_);
lean_dec(v_namedName_x3f_4048_);
lean_dec(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec(v___y_4045_);
lean_dec(v___y_4044_);
lean_dec(v_x_3901_);
v___x_4060_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4061_, 0, v___x_4060_);
lean_ctor_set(v___x_4061_, 1, v___y_4050_);
return v___x_4061_;
}
else
{
lean_object* v___x_4062_; 
v___x_4062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4062_, 0, v_namedPrio_x3f_4057_);
v___y_4000_ = v___y_4043_;
v___y_4001_ = v_namedName_x3f_4048_;
v___y_4002_ = v___y_4044_;
v___y_4003_ = v___y_4045_;
v___y_4004_ = v___y_4046_;
v___y_4005_ = v___y_4047_;
v_namedPrio_x3f_4006_ = v___x_4062_;
v___y_4007_ = v___y_4049_;
v___y_4008_ = v___y_4050_;
goto v___jp_3999_;
}
}
}
else
{
lean_object* v___x_4063_; 
lean_dec(v___x_4052_);
v___x_4063_ = lean_box(0);
v___y_4000_ = v___y_4043_;
v___y_4001_ = v_namedName_x3f_4048_;
v___y_4002_ = v___y_4044_;
v___y_4003_ = v___y_4045_;
v___y_4004_ = v___y_4046_;
v___y_4005_ = v___y_4047_;
v_namedPrio_x3f_4006_ = v___x_4063_;
v___y_4007_ = v___y_4049_;
v___y_4008_ = v___y_4050_;
goto v___jp_3999_;
}
}
v___jp_4064_:
{
lean_object* v___x_4071_; lean_object* v_binderPredicateTk_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; uint8_t v___x_4075_; 
v___x_4071_ = lean_unsigned_to_nat(3u);
v_binderPredicateTk_4072_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4071_);
v___x_4073_ = lean_unsigned_to_nat(4u);
v___x_4074_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4073_);
v___x_4075_ = l_Lean_Syntax_isNone(v___x_4074_);
if (v___x_4075_ == 0)
{
uint8_t v___x_4076_; 
lean_inc(v___x_4074_);
v___x_4076_ = l_Lean_Syntax_matchesNull(v___x_4074_, v___y_4065_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4077_; lean_object* v___x_4078_; 
lean_dec(v___x_4074_);
lean_dec(v_binderPredicateTk_4072_);
lean_dec(v_attrKind_x3f_4068_);
lean_dec(v___y_4067_);
lean_dec(v___y_4066_);
lean_dec(v_x_3901_);
v___x_4077_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4078_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4078_, 0, v___x_4077_);
lean_ctor_set(v___x_4078_, 1, v___y_4070_);
return v___x_4078_;
}
else
{
lean_object* v_namedName_x3f_4079_; lean_object* v___x_4080_; uint8_t v___x_4081_; 
v_namedName_x3f_4079_ = l_Lean_Syntax_getArg(v___x_4074_, v___x_4041_);
lean_dec(v___x_4074_);
v___x_4080_ = ((lean_object*)(l_Lean_Fmt_fmtNamedName___closed__2));
lean_inc(v_namedName_x3f_4079_);
v___x_4081_ = l_Lean_Syntax_isOfKind(v_namedName_x3f_4079_, v___x_4080_);
if (v___x_4081_ == 0)
{
lean_object* v___x_4082_; lean_object* v___x_4083_; 
lean_dec(v_namedName_x3f_4079_);
lean_dec(v_binderPredicateTk_4072_);
lean_dec(v_attrKind_x3f_4068_);
lean_dec(v___y_4067_);
lean_dec(v___y_4066_);
lean_dec(v_x_3901_);
v___x_4082_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4082_);
lean_ctor_set(v___x_4083_, 1, v___y_4070_);
return v___x_4083_;
}
else
{
lean_object* v___x_4084_; 
v___x_4084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4084_, 0, v_namedName_x3f_4079_);
v___y_4043_ = v___y_4065_;
v___y_4044_ = v_binderPredicateTk_4072_;
v___y_4045_ = v___y_4066_;
v___y_4046_ = v_attrKind_x3f_4068_;
v___y_4047_ = v___y_4067_;
v_namedName_x3f_4048_ = v___x_4084_;
v___y_4049_ = v___y_4069_;
v___y_4050_ = v___y_4070_;
goto v___jp_4042_;
}
}
}
else
{
lean_object* v___x_4085_; 
lean_dec(v___x_4074_);
v___x_4085_ = lean_box(0);
v___y_4043_ = v___y_4065_;
v___y_4044_ = v_binderPredicateTk_4072_;
v___y_4045_ = v___y_4066_;
v___y_4046_ = v_attrKind_x3f_4068_;
v___y_4047_ = v___y_4067_;
v_namedName_x3f_4048_ = v___x_4085_;
v___y_4049_ = v___y_4069_;
v___y_4050_ = v___y_4070_;
goto v___jp_4042_;
}
}
v___jp_4086_:
{
lean_object* v___x_4092_; lean_object* v___x_4093_; uint8_t v___x_4094_; 
v___x_4092_ = lean_unsigned_to_nat(2u);
v___x_4093_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4092_);
v___x_4094_ = l_Lean_Syntax_isNone(v___x_4093_);
if (v___x_4094_ == 0)
{
uint8_t v___x_4095_; 
lean_inc(v___x_4093_);
v___x_4095_ = l_Lean_Syntax_matchesNull(v___x_4093_, v___y_4087_);
if (v___x_4095_ == 0)
{
lean_object* v___x_4096_; lean_object* v___x_4097_; 
lean_dec(v___x_4093_);
lean_dec(v_attributes_x3f_4089_);
lean_dec(v___y_4088_);
lean_dec(v_x_3901_);
v___x_4096_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4097_, 0, v___x_4096_);
lean_ctor_set(v___x_4097_, 1, v___y_4091_);
return v___x_4097_;
}
else
{
lean_object* v_attrKind_x3f_4098_; lean_object* v___x_4099_; uint8_t v___x_4100_; 
v_attrKind_x3f_4098_ = l_Lean_Syntax_getArg(v___x_4093_, v___x_4041_);
lean_dec(v___x_4093_);
v___x_4099_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__6));
lean_inc(v_attrKind_x3f_4098_);
v___x_4100_ = l_Lean_Syntax_isOfKind(v_attrKind_x3f_4098_, v___x_4099_);
if (v___x_4100_ == 0)
{
lean_object* v___x_4101_; lean_object* v___x_4102_; 
lean_dec(v_attrKind_x3f_4098_);
lean_dec(v_attributes_x3f_4089_);
lean_dec(v___y_4088_);
lean_dec(v_x_3901_);
v___x_4101_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4102_, 0, v___x_4101_);
lean_ctor_set(v___x_4102_, 1, v___y_4091_);
return v___x_4102_;
}
else
{
lean_object* v___x_4103_; 
v___x_4103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4103_, 0, v_attrKind_x3f_4098_);
v___y_4065_ = v___y_4087_;
v___y_4066_ = v_attributes_x3f_4089_;
v___y_4067_ = v___y_4088_;
v_attrKind_x3f_4068_ = v___x_4103_;
v___y_4069_ = v___y_4090_;
v___y_4070_ = v___y_4091_;
goto v___jp_4064_;
}
}
}
else
{
lean_object* v___x_4104_; 
lean_dec(v___x_4093_);
v___x_4104_ = lean_box(0);
v___y_4065_ = v___y_4087_;
v___y_4066_ = v_attributes_x3f_4089_;
v___y_4067_ = v___y_4088_;
v_attrKind_x3f_4068_ = v___x_4104_;
v___y_4069_ = v___y_4090_;
v___y_4070_ = v___y_4091_;
goto v___jp_4064_;
}
}
v___jp_4105_:
{
lean_object* v___x_4109_; lean_object* v___x_4110_; uint8_t v___x_4111_; 
v___x_4109_ = lean_unsigned_to_nat(1u);
v___x_4110_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4109_);
v___x_4111_ = l_Lean_Syntax_isNone(v___x_4110_);
if (v___x_4111_ == 0)
{
uint8_t v___x_4112_; 
lean_inc(v___x_4110_);
v___x_4112_ = l_Lean_Syntax_matchesNull(v___x_4110_, v___x_4109_);
if (v___x_4112_ == 0)
{
lean_object* v___x_4113_; lean_object* v___x_4114_; 
lean_dec(v___x_4110_);
lean_dec(v_docComment_x3f_4106_);
lean_dec(v_x_3901_);
v___x_4113_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4114_, 0, v___x_4113_);
lean_ctor_set(v___x_4114_, 1, v___y_4108_);
return v___x_4114_;
}
else
{
lean_object* v_attributes_x3f_4115_; lean_object* v___x_4116_; uint8_t v___x_4117_; 
v_attributes_x3f_4115_ = l_Lean_Syntax_getArg(v___x_4110_, v___x_4041_);
lean_dec(v___x_4110_);
v___x_4116_ = ((lean_object*)(l_Lean_Fmt_fmtMixfix___closed__8));
lean_inc(v_attributes_x3f_4115_);
v___x_4117_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_4115_, v___x_4116_);
if (v___x_4117_ == 0)
{
lean_object* v___x_4118_; lean_object* v___x_4119_; 
lean_dec(v_attributes_x3f_4115_);
lean_dec(v_docComment_x3f_4106_);
lean_dec(v_x_3901_);
v___x_4118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4119_, 0, v___x_4118_);
lean_ctor_set(v___x_4119_, 1, v___y_4108_);
return v___x_4119_;
}
else
{
lean_object* v___x_4120_; 
v___x_4120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4120_, 0, v_attributes_x3f_4115_);
v___y_4087_ = v___x_4109_;
v___y_4088_ = v_docComment_x3f_4106_;
v_attributes_x3f_4089_ = v___x_4120_;
v___y_4090_ = v___y_4107_;
v___y_4091_ = v___y_4108_;
goto v___jp_4086_;
}
}
}
else
{
lean_object* v___x_4121_; 
lean_dec(v___x_4110_);
v___x_4121_ = lean_box(0);
v___y_4087_ = v___x_4109_;
v___y_4088_ = v_docComment_x3f_4106_;
v_attributes_x3f_4089_ = v___x_4121_;
v___y_4090_ = v___y_4107_;
v___y_4091_ = v___y_4108_;
goto v___jp_4086_;
}
}
}
v___jp_3904_:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; uint8_t v___x_3924_; lean_object* v___x_3925_; 
v___x_3917_ = lean_mk_empty_array_with_capacity(v___y_3906_);
v___x_3918_ = lean_array_push(v___x_3917_, v___y_3916_);
v___x_3919_ = lean_box(0);
v___x_3920_ = lean_unsigned_to_nat(2u);
v___x_3921_ = lean_mk_empty_array_with_capacity(v___x_3920_);
v___x_3922_ = lean_array_push(v___x_3921_, v___y_3911_);
v___x_3923_ = lean_array_push(v___x_3922_, v___y_3905_);
v___x_3924_ = 0;
v___x_3925_ = l_Lean_Fmt_fmtMetaAssignmentDeclaration(v___y_3913_, v___y_3910_, v___x_3918_, v___y_3909_, v___x_3919_, v___x_3923_, v___y_3908_, v___x_3919_, v___x_3919_, v___y_3912_, v___y_3915_, v___x_3924_, v___y_3914_, v___y_3907_);
lean_dec_ref(v___x_3923_);
lean_dec_ref(v___x_3918_);
return v___x_3925_;
}
v___jp_3926_:
{
lean_object* v___x_3940_; 
v___x_3940_ = l_Lean_Fmt_fmt_x3f(v___y_3939_, v___y_3938_, v___y_3937_);
if (lean_ptr_tag(v___x_3940_) == 0)
{
lean_object* v_a_3941_; lean_object* v_a_3942_; lean_object* v___x_3943_; 
v_a_3941_ = lean_ctor_get(v___x_3940_, 0);
lean_inc(v_a_3941_);
v_a_3942_ = lean_ctor_get(v___x_3940_, 1);
lean_inc(v_a_3942_);
lean_dec_ref_known(v___x_3940_, 2);
v___x_3943_ = l_Lean_Fmt_fmt(v___y_3935_, v___y_3938_, v_a_3942_);
if (lean_ptr_tag(v___x_3943_) == 0)
{
lean_object* v_a_3944_; lean_object* v_a_3945_; lean_object* v___x_3946_; 
v_a_3944_ = lean_ctor_get(v___x_3943_, 0);
lean_inc(v_a_3944_);
v_a_3945_ = lean_ctor_get(v___x_3943_, 1);
lean_inc(v_a_3945_);
lean_dec_ref_known(v___x_3943_, 2);
v___x_3946_ = l_Lean_Fmt_fmtArray___redArg(v___y_3930_, v___y_3938_, v_a_3945_);
if (lean_ptr_tag(v___x_3946_) == 0)
{
lean_object* v_a_3947_; lean_object* v_a_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v_a_3947_ = lean_ctor_get(v___x_3946_, 0);
lean_inc(v_a_3947_);
v_a_3948_ = lean_ctor_get(v___x_3946_, 1);
lean_inc(v_a_3948_);
lean_dec_ref_known(v___x_3946_, 2);
v___x_3949_ = lean_mk_empty_array_with_capacity(v___y_3927_);
v___x_3950_ = lean_array_push(v___x_3949_, v_a_3944_);
v___x_3951_ = l_Array_append___redArg(v___x_3950_, v_a_3947_);
lean_dec(v_a_3947_);
v___x_3952_ = l_Lean_Fmt_Layouts_fill(v___x_3951_);
lean_dec_ref(v___x_3951_);
if (!lean_is_scalar(v___y_3933_))
{
lean_object* v_val_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3961_; 
v_val_3954_ = lean_ctor_get(v___y_3933_, 0);
v_isSharedCheck_3961_ = !lean_is_exclusive(v___y_3933_);
if (v_isSharedCheck_3961_ == 0)
{
v___x_3956_ = v___y_3933_;
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_val_3954_);
lean_dec(v___y_3933_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3959_; 
if (v_isShared_3957_ == 0)
{
v___x_3959_ = v___x_3956_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v_val_3954_);
v___x_3959_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
v___y_3905_ = v_a_3941_;
v___y_3906_ = v___y_3927_;
v___y_3907_ = v_a_3948_;
v___y_3908_ = v___x_3952_;
v___y_3909_ = v___y_3928_;
v___y_3910_ = v___y_3929_;
v___y_3911_ = v___y_3931_;
v___y_3912_ = v___y_3932_;
v___y_3913_ = v___y_3934_;
v___y_3914_ = v___y_3938_;
v___y_3915_ = v___y_3936_;
v___y_3916_ = v___x_3959_;
goto v___jp_3904_;
}
}
}
else
{
lean_object* v___x_3953_; 
v___x_3953_ = lean_box(0);
v___y_3905_ = v_a_3941_;
v___y_3906_ = v___y_3927_;
v___y_3907_ = v_a_3948_;
v___y_3908_ = v___x_3952_;
v___y_3909_ = v___y_3928_;
v___y_3910_ = v___y_3929_;
v___y_3911_ = v___y_3931_;
v___y_3912_ = v___y_3932_;
v___y_3913_ = v___y_3934_;
v___y_3914_ = v___y_3938_;
v___y_3915_ = v___y_3936_;
v___y_3916_ = v___x_3953_;
goto v___jp_3904_;
}
}
else
{
lean_object* v_a_3962_; lean_object* v_a_3963_; lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_3970_; 
lean_dec(v_a_3944_);
lean_dec(v_a_3941_);
lean_dec(v___y_3936_);
lean_dec(v___y_3934_);
lean_dec(v___y_3933_);
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
lean_dec(v___y_3929_);
lean_dec(v___y_3928_);
v_a_3962_ = lean_ctor_get(v___x_3946_, 0);
v_a_3963_ = lean_ctor_get(v___x_3946_, 1);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___x_3946_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3965_ = v___x_3946_;
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
else
{
lean_inc(v_a_3963_);
lean_inc(v_a_3962_);
lean_dec(v___x_3946_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v___x_3968_; 
if (v_isShared_3966_ == 0)
{
v___x_3968_ = v___x_3965_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v_a_3962_);
lean_ctor_set(v_reuseFailAlloc_3969_, 1, v_a_3963_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
}
else
{
lean_dec(v_a_3941_);
lean_dec(v___y_3936_);
lean_dec(v___y_3934_);
lean_dec(v___y_3933_);
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
lean_dec_ref(v___y_3930_);
lean_dec(v___y_3929_);
lean_dec(v___y_3928_);
return v___x_3943_;
}
}
else
{
lean_dec(v___y_3936_);
lean_dec(v___y_3935_);
lean_dec(v___y_3934_);
lean_dec(v___y_3933_);
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
lean_dec_ref(v___y_3930_);
lean_dec(v___y_3929_);
lean_dec(v___y_3928_);
return v___x_3940_;
}
}
v___jp_3971_:
{
lean_object* v___x_3985_; 
v___x_3985_ = l_Lean_Fmt_fmt_x3f(v___y_3984_, v___y_3983_, v___y_3973_);
if (lean_ptr_tag(v___x_3985_) == 0)
{
if (!lean_is_scalar(v___y_3978_))
{
lean_object* v_a_3989_; lean_object* v_a_3990_; lean_object* v_val_3991_; lean_object* v___x_3993_; uint8_t v_isShared_3994_; uint8_t v_isSharedCheck_3998_; 
v_a_3989_ = lean_ctor_get(v___x_3985_, 0);
lean_inc(v_a_3989_);
v_a_3990_ = lean_ctor_get(v___x_3985_, 1);
lean_inc(v_a_3990_);
lean_dec_ref_known(v___x_3985_, 2);
v_val_3991_ = lean_ctor_get(v___y_3978_, 0);
v_isSharedCheck_3998_ = !lean_is_exclusive(v___y_3978_);
if (v_isSharedCheck_3998_ == 0)
{
v___x_3993_ = v___y_3978_;
v_isShared_3994_ = v_isSharedCheck_3998_;
goto v_resetjp_3992_;
}
else
{
lean_inc(v_val_3991_);
lean_dec(v___y_3978_);
v___x_3993_ = lean_box(0);
v_isShared_3994_ = v_isSharedCheck_3998_;
goto v_resetjp_3992_;
}
v_resetjp_3992_:
{
lean_object* v___x_3996_; 
if (v_isShared_3994_ == 0)
{
v___x_3996_ = v___x_3993_;
goto v_reusejp_3995_;
}
else
{
lean_object* v_reuseFailAlloc_3997_; 
v_reuseFailAlloc_3997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3997_, 0, v_val_3991_);
v___x_3996_ = v_reuseFailAlloc_3997_;
goto v_reusejp_3995_;
}
v_reusejp_3995_:
{
v___y_3927_ = v___y_3972_;
v___y_3928_ = v___y_3974_;
v___y_3929_ = v___y_3976_;
v___y_3930_ = v___y_3975_;
v___y_3931_ = v_a_3989_;
v___y_3932_ = v___y_3977_;
v___y_3933_ = v___y_3979_;
v___y_3934_ = v___y_3980_;
v___y_3935_ = v___y_3981_;
v___y_3936_ = v___y_3982_;
v___y_3937_ = v_a_3990_;
v___y_3938_ = v___y_3983_;
v___y_3939_ = v___x_3996_;
goto v___jp_3926_;
}
}
}
else
{
lean_object* v_a_3986_; lean_object* v_a_3987_; lean_object* v___x_3988_; 
v_a_3986_ = lean_ctor_get(v___x_3985_, 0);
lean_inc(v_a_3986_);
v_a_3987_ = lean_ctor_get(v___x_3985_, 1);
lean_inc(v_a_3987_);
lean_dec_ref_known(v___x_3985_, 2);
v___x_3988_ = lean_box(0);
v___y_3927_ = v___y_3972_;
v___y_3928_ = v___y_3974_;
v___y_3929_ = v___y_3976_;
v___y_3930_ = v___y_3975_;
v___y_3931_ = v_a_3986_;
v___y_3932_ = v___y_3977_;
v___y_3933_ = v___y_3979_;
v___y_3934_ = v___y_3980_;
v___y_3935_ = v___y_3981_;
v___y_3936_ = v___y_3982_;
v___y_3937_ = v_a_3987_;
v___y_3938_ = v___y_3983_;
v___y_3939_ = v___x_3988_;
goto v___jp_3926_;
}
}
else
{
lean_dec(v___y_3982_);
lean_dec(v___y_3981_);
lean_dec(v___y_3980_);
lean_dec(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec(v___y_3977_);
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec(v___y_3974_);
return v___x_3985_;
}
}
v___jp_3999_:
{
lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; uint8_t v___x_4012_; 
v___x_4009_ = lean_unsigned_to_nat(6u);
v___x_4010_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4009_);
v___x_4011_ = ((lean_object*)(l_Lean_Fmt_fmtSyntaxCat___closed__3));
lean_inc(v___x_4010_);
v___x_4012_ = l_Lean_Syntax_isOfKind(v___x_4010_, v___x_4011_);
if (v___x_4012_ == 0)
{
lean_object* v___x_4013_; lean_object* v___x_4014_; 
lean_dec(v___x_4010_);
lean_dec(v_namedPrio_x3f_4006_);
lean_dec(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec(v___y_4003_);
lean_dec(v___y_4002_);
lean_dec(v___y_4001_);
lean_dec(v_x_3901_);
v___x_4013_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4013_);
lean_ctor_set(v___x_4014_, 1, v___y_4008_);
return v___x_4014_;
}
else
{
lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; size_t v_sz_4018_; size_t v___x_4019_; lean_object* v___x_4020_; 
v___x_4015_ = lean_unsigned_to_nat(7u);
v___x_4016_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4015_);
v___x_4017_ = l_Lean_Syntax_getArgs(v___x_4016_);
lean_dec(v___x_4016_);
v_sz_4018_ = lean_array_size(v___x_4017_);
v___x_4019_ = ((size_t)0ULL);
v___x_4020_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtMacro_spec__0(v_sz_4018_, v___x_4019_, v___x_4017_);
if (!lean_is_scalar(v___x_4020_))
{
lean_object* v_val_4023_; lean_object* v___x_4024_; lean_object* v_darrowTk_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; 
v_val_4023_ = lean_ctor_get(v___x_4020_, 0);
lean_inc(v_val_4023_);
lean_dec_ref_known(v___x_4020_, 1);
v___x_4024_ = lean_unsigned_to_nat(8u);
v_darrowTk_4025_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4024_);
v___x_4026_ = lean_unsigned_to_nat(9u);
v___x_4027_ = l_Lean_Syntax_getArg(v_x_3901_, v___x_4026_);
lean_dec(v_x_3901_);
if (!lean_is_scalar(v___y_4001_))
{
lean_object* v_val_4029_; lean_object* v___x_4031_; uint8_t v_isShared_4032_; uint8_t v_isSharedCheck_4036_; 
v_val_4029_ = lean_ctor_get(v___y_4001_, 0);
v_isSharedCheck_4036_ = !lean_is_exclusive(v___y_4001_);
if (v_isSharedCheck_4036_ == 0)
{
v___x_4031_ = v___y_4001_;
v_isShared_4032_ = v_isSharedCheck_4036_;
goto v_resetjp_4030_;
}
else
{
lean_inc(v_val_4029_);
lean_dec(v___y_4001_);
v___x_4031_ = lean_box(0);
v_isShared_4032_ = v_isSharedCheck_4036_;
goto v_resetjp_4030_;
}
v_resetjp_4030_:
{
lean_object* v___x_4034_; 
if (v_isShared_4032_ == 0)
{
v___x_4034_ = v___x_4031_;
goto v_reusejp_4033_;
}
else
{
lean_object* v_reuseFailAlloc_4035_; 
v_reuseFailAlloc_4035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4035_, 0, v_val_4029_);
v___x_4034_ = v_reuseFailAlloc_4035_;
goto v_reusejp_4033_;
}
v_reusejp_4033_:
{
v___y_3972_ = v___y_4000_;
v___y_3973_ = v___y_4008_;
v___y_3974_ = v___y_4002_;
v___y_3975_ = v_val_4023_;
v___y_3976_ = v___y_4003_;
v___y_3977_ = v_darrowTk_4025_;
v___y_3978_ = v_namedPrio_x3f_4006_;
v___y_3979_ = v___y_4004_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___x_4010_;
v___y_3982_ = v___x_4027_;
v___y_3983_ = v___y_4007_;
v___y_3984_ = v___x_4034_;
goto v___jp_3971_;
}
}
}
else
{
lean_object* v___x_4028_; 
v___x_4028_ = lean_box(0);
v___y_3972_ = v___y_4000_;
v___y_3973_ = v___y_4008_;
v___y_3974_ = v___y_4002_;
v___y_3975_ = v_val_4023_;
v___y_3976_ = v___y_4003_;
v___y_3977_ = v_darrowTk_4025_;
v___y_3978_ = v_namedPrio_x3f_4006_;
v___y_3979_ = v___y_4004_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___x_4010_;
v___y_3982_ = v___x_4027_;
v___y_3983_ = v___y_4007_;
v___y_3984_ = v___x_4028_;
goto v___jp_3971_;
}
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; 
lean_dec(v___x_4010_);
lean_dec(v_namedPrio_x3f_4006_);
lean_dec(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec(v___y_4003_);
lean_dec(v___y_4002_);
lean_dec(v___y_4001_);
lean_dec(v_x_3901_);
v___x_4021_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4022_, 0, v___x_4021_);
lean_ctor_set(v___x_4022_, 1, v___y_4008_);
return v___x_4022_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderPredicate___boxed(lean_object* v_x_4135_, lean_object* v_a_4136_, lean_object* v_a_4137_){
_start:
{
lean_object* v_res_4138_; 
v_res_4138_ = l_Lean_Fmt_fmtBinderPredicate(v_x_4135_, v_a_4136_, v_a_4137_);
lean_dec_ref(v_a_4136_);
return v_res_4138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1(){
_start:
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; 
v___x_4145_ = l_Lean_Fmt_fmtAttribute;
v___x_4146_ = ((lean_object*)(l_Lean_Fmt_fmtBinderPredicate___closed__1));
v___x_4147_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___closed__1));
v___x_4148_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBinderPredicate___boxed), 3, 0);
v___x_4149_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4145_, v___x_4146_, v___x_4147_, v___x_4148_);
return v___x_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1___boxed(lean_object* v_a_4150_){
_start:
{
lean_object* v_res_4151_; 
v_res_4151_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1();
return v_res_4151_;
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrecedence___regBuiltin_Lean_Fmt_fmtPrecedence__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxParen___regBuiltin_Lean_Fmt_fmtSyntaxParen__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCat___regBuiltin_Lean_Fmt_fmtSyntaxCat__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnary___regBuiltin_Lean_Fmt_fmtSyntaxUnary__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxBinary___regBuiltin_Lean_Fmt_fmtSyntaxBinary__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy___regBuiltin_Lean_Fmt_fmtSyntaxSepBy__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxSepBy1___regBuiltin_Lean_Fmt_fmtSyntaxSepBy1__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAtom___regBuiltin_Lean_Fmt_fmtSyntaxAtom__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxNonReserved___regBuiltin_Lean_Fmt_fmtSyntaxNonReserved__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxUnicodeAtom___regBuiltin_Lean_Fmt_fmtSyntaxUnicodeAtom__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNamedName___regBuiltin_Lean_Fmt_fmtNamedName__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtIdentPrec___regBuiltin_Lean_Fmt_fmtIdentPrec__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPrefix___regBuiltin_Lean_Fmt_fmtPrefix__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfix___regBuiltin_Lean_Fmt_fmtInfix__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixl___regBuiltin_Lean_Fmt_fmtInfixl__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtInfixr___regBuiltin_Lean_Fmt_fmtInfixr__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtPostfix___regBuiltin_Lean_Fmt_fmtPostfix__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMixfix___regBuiltin_Lean_Fmt_fmtMixfix__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtNotation___regBuiltin_Lean_Fmt_fmtNotation__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRules___regBuiltin_Lean_Fmt_fmtMacroRules__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxCmd___regBuiltin_Lean_Fmt_fmtSyntaxCmd__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtSyntaxAbbrev___regBuiltin_Lean_Fmt_fmtSyntaxAbbrev__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorBoth___regBuiltin_Lean_Fmt_fmtCatBehaviorBoth__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtCatBehaviorSymbol___regBuiltin_Lean_Fmt_fmtCatBehaviorSymbol__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtDeclareSyntaxCat___regBuiltin_Lean_Fmt_fmtDeclareSyntaxCat__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroArg___regBuiltin_Lean_Fmt_fmtMacroArg__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacroRhs___regBuiltin_Lean_Fmt_fmtMacroRhs__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtMacro___regBuiltin_Lean_Fmt_fmtMacro__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElabRules___regBuiltin_Lean_Fmt_fmtElabRules__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtElab___regBuiltin_Lean_Fmt_fmtElab__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Syntax_0__Lean_Fmt_fmtBinderPredicate___regBuiltin_Lean_Fmt_fmtBinderPredicate__1();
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
