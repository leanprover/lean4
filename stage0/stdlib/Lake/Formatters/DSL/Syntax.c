// Lean compiler output
// Module: Lake.Formatters.DSL.Syntax
// Imports: public import Lean.Fmt.FmtM.Basic public import Lake.Formatters.DSL.DeclUtil public import Lake.DSL.Syntax import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAppLike(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lake_Formatters_fmtWithOptConfig(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Fmt_fmtAssignmentDeclaration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_retainedWhitespace(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtWhereDeclaration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtMatchDeclaration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_strLit(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
static const lean_string_object l_Lake_Formatters_fmtGetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value;
static const lean_string_object l_Lake_Formatters_fmtGetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "DSL"};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtGetConfig___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "getConfig"};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtGetConfig___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtGetConfig___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtGetConfig___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 0, 210, 145, 234, 91, 2, 92)}};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtGetConfig___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtGetConfig___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__4_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lake_Formatters_fmtGetConfig___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtGetConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtGetConfig___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Formatters"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGetConfig"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__1_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 51, 146, 198, 186, 125, 168, 168)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "packageCommand"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 54, 253, 85, 92, 174, 10, 50)}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(175, 253, 70, 178, 90, 186, 195, 40)}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__3_value;
static const lean_array_object l_Lake_Formatters_fmtPackageCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__4_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "identOrStr"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__5_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__6_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__6_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__5_value),LEAN_SCALAR_PTR_LITERAL(197, 188, 128, 7, 103, 245, 245, 49)}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__6_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__8 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__9 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__10 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__10_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__11_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__10_value),LEAN_SCALAR_PTR_LITERAL(66, 184, 196, 169, 25, 125, 40, 35)}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__11 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__11_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__12 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__12_value;
static const lean_string_object l_Lake_Formatters_fmtPackageCommand___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__13 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__13_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageCommand___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__14_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__13_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lake_Formatters_fmtPackageCommand___closed__14 = (const lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__14_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtPackageCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 245, 111, 133, 248, 53, 26, 81)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtLeanLibCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "leanLibCommand"};
static const lean_object* l_Lake_Formatters_fmtLeanLibCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtLeanLibCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtLeanLibCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtLeanLibCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLeanLibCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtLeanLibCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLeanLibCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtLeanLibCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 85, 99, 177, 237, 29, 129, 161)}};
static const lean_object* l_Lake_Formatters_fmtLeanLibCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtLeanLibCommand___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanLibCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanLibCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtLeanLibCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 78, 207, 114, 179, 168, 55, 167)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtLeanExeCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "leanExeCommand"};
static const lean_object* l_Lake_Formatters_fmtLeanExeCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtLeanExeCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtLeanExeCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtLeanExeCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLeanExeCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtLeanExeCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLeanExeCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtLeanExeCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 225, 151, 142, 11, 47, 160, 28)}};
static const lean_object* l_Lake_Formatters_fmtLeanExeCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtLeanExeCommand___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanExeCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanExeCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtLeanExeCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 29, 214, 81, 122, 70, 201, 14)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtInputFileCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "inputFileCommand"};
static const lean_object* l_Lake_Formatters_fmtInputFileCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtInputFileCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtInputFileCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtInputFileCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtInputFileCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtInputFileCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtInputFileCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtInputFileCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 35, 118, 98, 33, 135, 119, 140)}};
static const lean_object* l_Lake_Formatters_fmtInputFileCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtInputFileCommand___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputFileCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputFileCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtInputFileCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 12, 164, 113, 90, 233, 127, 159)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtInputDirCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "inputDirCommand"};
static const lean_object* l_Lake_Formatters_fmtInputDirCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtInputDirCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtInputDirCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtInputDirCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtInputDirCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtInputDirCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtInputDirCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtInputDirCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 99, 104, 48, 39, 151, 172, 112)}};
static const lean_object* l_Lake_Formatters_fmtInputDirCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtInputDirCommand___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputDirCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputDirCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtInputDirCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 68, 185, 25, 247, 39, 157, 35)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___boxed(lean_object*);
static lean_once_cell_t l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__1_value;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__2 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__2_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__1_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value_aux_2),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__2_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3_value;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__4 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__4_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__4_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5_value;
static lean_once_cell_t l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6;
static lean_once_cell_t l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7;
static lean_once_cell_t l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8;
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "postUpdateDecl"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 217, 106, 51, 176, 161, 152, 100)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__1_value;
static const lean_array_object l_Lake_Formatters_fmtPostUpdateDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__2_value;
static lean_once_cell_t l_Lake_Formatters_fmtPostUpdateDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__3;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 47, 248, 145, 185, 135, 188)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__5_value;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "declValDo"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__6_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__6_value),LEAN_SCALAR_PTR_LITERAL(253, 210, 120, 194, 116, 135, 247, 152)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__7_value;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__8 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__8_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__8_value),LEAN_SCALAR_PTR_LITERAL(181, 206, 135, 90, 45, 65, 187, 80)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__9 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__9_value;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "whereDecls"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__10 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__10_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__10_value),LEAN_SCALAR_PTR_LITERAL(51, 156, 180, 247, 37, 30, 126, 62)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__11 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__11_value;
static const lean_string_object l_Lake_Formatters_fmtPostUpdateDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "simpleBinder"};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__12 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__12_value;
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__12_value),LEAN_SCALAR_PTR_LITERAL(58, 16, 244, 231, 102, 138, 237, 36)}};
static const lean_object* l_Lake_Formatters_fmtPostUpdateDecl___closed__13 = (const lean_object*)&l_Lake_Formatters_fmtPostUpdateDecl___closed__13_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPostUpdateDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPostUpdateDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtPostUpdateDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 127, 255, 66, 141, 156, 205, 197)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtFromPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fromPath"};
static const lean_object* l_Lake_Formatters_fmtFromPath___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFromPath___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtFromPath___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromPath___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromPath___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromPath___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtFromPath___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 231, 238, 12, 211, 124, 7, 152)}};
static const lean_object* l_Lake_Formatters_fmtFromPath___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFromPath___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromPath(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromPath___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtFromPath"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 163, 219, 103, 191, 103, 70, 136)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtFromGit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fromGit"};
static const lean_object* l_Lake_Formatters_fmtFromGit___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFromGit___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtFromGit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromGit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromGit___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromGit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromGit___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtFromGit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 198, 35, 138, 239, 183, 90, 121)}};
static const lean_object* l_Lake_Formatters_fmtFromGit___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFromGit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromGit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromGit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtFromGit"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 219, 42, 104, 179, 106, 138, 22)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtFromSource___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fromSource"};
static const lean_object* l_Lake_Formatters_fmtFromSource___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFromSource___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtFromSource___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromSource___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromSource___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromSource___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromSource___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtFromSource___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 238, 246, 101, 8, 76, 68, 147)}};
static const lean_object* l_Lake_Formatters_fmtFromSource___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFromSource___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromSource(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromSource___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtFromSource"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 94, 165, 34, 167, 45, 185, 79)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtFromClause___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fromClause"};
static const lean_object* l_Lake_Formatters_fmtFromClause___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFromClause___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtFromClause___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromClause___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromClause___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtFromClause___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFromClause___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtFromClause___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 123, 128, 15, 141, 170, 246, 11)}};
static const lean_object* l_Lake_Formatters_fmtFromClause___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFromClause___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromClause(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromClause___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtFromClause"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 251, 158, 96, 43, 3, 198, 82)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtWithClause___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "withClause"};
static const lean_object* l_Lake_Formatters_fmtWithClause___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtWithClause___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithClause___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithClause___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithClause___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithClause___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithClause___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithClause___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 242, 50, 31, 135, 230, 200, 221)}};
static const lean_object* l_Lake_Formatters_fmtWithClause___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtWithClause___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithClause(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithClause___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtWithClause"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 46, 131, 66, 33, 248, 190, 12)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtDepName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "depName"};
static const lean_object* l_Lake_Formatters_fmtDepName___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtDepName___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtDepName___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtDepName___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDepName___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtDepName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDepName___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtDepName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 76, 0, 7, 47, 106, 167, 185)}};
static const lean_object* l_Lake_Formatters_fmtDepName___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtDepName___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtDepName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lake_Formatters_fmtDepName___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtDepName___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtDepName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDepName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lake_Formatters_fmtDepName___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtDepName___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDepName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDepName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtDepName"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 160, 86, 120, 238, 183, 250, 185)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtVerSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "verSpec"};
static const lean_object* l_Lake_Formatters_fmtVerSpec___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtVerSpec___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtVerSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtVerSpec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtVerSpec___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtVerSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtVerSpec___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtVerSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 204, 227, 250, 63, 151, 124, 47)}};
static const lean_object* l_Lake_Formatters_fmtVerSpec___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtVerSpec___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerSpec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerSpec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtVerSpec"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 113, 145, 125, 196, 250, 59, 198)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtRequireDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "requireDecl"};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 86, 225, 163, 119, 172, 216, 31)}};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtRequireDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "depSpec"};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__2_value),LEAN_SCALAR_PTR_LITERAL(55, 11, 239, 15, 0, 67, 249, 1)}};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtRequireDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "verClause"};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__5_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtRequireDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__5_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(123, 114, 66, 152, 98, 148, 165, 231)}};
static const lean_object* l_Lake_Formatters_fmtRequireDecl___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtRequireDecl___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRequireDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRequireDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtRequireDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 214, 164, 168, 99, 158, 105, 173)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___boxed(lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "bracketedSimpleBinder"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 236, 129, 27, 124, 223, 134, 77)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "explicitBinder"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__2 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__2_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 119, 193, 23, 170, 93, 183, 238)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3_value;
static const lean_array_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__4 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__4_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5_value),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__4_value)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__5 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "buildDeclSig"};
static const lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 196, 135, 185, 88, 103, 114, 194)}};
static const lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtWithBuildDeclSig___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithBuildDeclSig(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Formatters_fmtModuleFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "moduleFacetDecl"};
static const lean_object* l_Lake_Formatters_fmtModuleFacetDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtModuleFacetDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtModuleFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 43, 74, 179, 42, 185, 17, 154)}};
static const lean_object* l_Lake_Formatters_fmtModuleFacetDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtModuleFacetDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtModuleFacetDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 209, 242, 32, 88, 119, 104, 3)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtPackageFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "packageFacetDecl"};
static const lean_object* l_Lake_Formatters_fmtPackageFacetDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPackageFacetDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 92, 181, 116, 139, 59, 115, 98)}};
static const lean_object* l_Lake_Formatters_fmtPackageFacetDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPackageFacetDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtPackageFacetDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 96, 248, 90, 203, 184, 167, 222)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtLibraryFacetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "libraryFacetDecl"};
static const lean_object* l_Lake_Formatters_fmtLibraryFacetDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtLibraryFacetDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtLibraryFacetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 169, 186, 57, 250, 57, 9, 172)}};
static const lean_object* l_Lake_Formatters_fmtLibraryFacetDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtLibraryFacetDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryFacetDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryFacetDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtLibraryFacetDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 184, 151, 111, 41, 81, 184, 52)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtTargetCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "targetCommand"};
static const lean_object* l_Lake_Formatters_fmtTargetCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtTargetCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtTargetCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtTargetCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtTargetCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtTargetCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtTargetCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtTargetCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 4, 31, 14, 49, 110, 122, 182)}};
static const lean_object* l_Lake_Formatters_fmtTargetCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtTargetCommand___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtTargetCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtTargetCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtTargetCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 192, 172, 133, 3, 169, 229, 206)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtExternLibCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "externLibCommand"};
static const lean_object* l_Lake_Formatters_fmtExternLibCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 102, 133, 13, 61, 107, 230, 129)}};
static const lean_object* l_Lake_Formatters_fmtExternLibCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtExternLibCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "externLibDeclSpec"};
static const lean_object* l_Lake_Formatters_fmtExternLibCommand___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtExternLibCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(153, 47, 189, 11, 205, 24, 206, 176)}};
static const lean_object* l_Lake_Formatters_fmtExternLibCommand___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtExternLibCommand___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtExternLibCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtExternLibCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtExternLibCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 52, 31, 70, 129, 134, 109, 185)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "cacheServiceCommand"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 45, 201, 219, 139, 244, 81, 2)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declValEqns"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(185, 66, 113, 88, 174, 230, 155, 36)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "whereStructInst"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__12_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(164, 171, 248, 18, 201, 160, 43, 108)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__5_value;
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__6_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__7_value;
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "matchAltsWhereDecls"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__8 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__8_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(179, 171, 202, 53, 227, 199, 51, 48)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__9 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__9_value;
static const lean_string_object l_Lake_Formatters_fmtCacheServiceCommand___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__10 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__10_value;
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__8_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageCommand___closed__9_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__10_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lake_Formatters_fmtCacheServiceCommand___closed__11 = (const lean_object*)&l_Lake_Formatters_fmtCacheServiceCommand___closed__11_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCacheServiceCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCacheServiceCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtCacheServiceCommand"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 187, 78, 221, 231, 217, 40, 35)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtScriptDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scriptDecl"};
static const lean_object* l_Lake_Formatters_fmtScriptDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 18, 40, 229, 14, 216, 222, 158)}};
static const lean_object* l_Lake_Formatters_fmtScriptDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtScriptDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "scriptDeclSpec"};
static const lean_object* l_Lake_Formatters_fmtScriptDecl___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtScriptDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__3_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__2_value),LEAN_SCALAR_PTR_LITERAL(106, 145, 50, 108, 63, 62, 118, 110)}};
static const lean_object* l_Lake_Formatters_fmtScriptDecl___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtScriptDecl___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtScriptDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtScriptDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtScriptDecl"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 23, 199, 190, 174, 39, 134, 186)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtEvalVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalVer"};
static const lean_object* l_Lake_Formatters_fmtEvalVer___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtEvalVer___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtEvalVer___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtEvalVer___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtEvalVer___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtEvalVer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtEvalVer___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtEvalVer___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 252, 213, 234, 103, 11, 172, 191)}};
static const lean_object* l_Lake_Formatters_fmtEvalVer___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtEvalVer___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtEvalVer(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtEvalVer___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtEvalVer"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 133, 14, 228, 97, 115, 220, 58)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtVerLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "verLit"};
static const lean_object* l_Lake_Formatters_fmtVerLit___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtVerLit___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtVerLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtVerLit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtVerLit___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtVerLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtVerLit___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtVerLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 205, 236, 50, 125, 9, 172, 134)}};
static const lean_object* l_Lake_Formatters_fmtVerLit___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtVerLit___closed__1_value;
static const lean_string_object l_Lake_Formatters_fmtVerLit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l_Lake_Formatters_fmtVerLit___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtVerLit___closed__2_value;
static const lean_ctor_object l_Lake_Formatters_fmtVerLit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtVerLit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l_Lake_Formatters_fmtVerLit___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtVerLit___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerLit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtVerLit"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 71, 116, 47, 145, 161, 115, 102)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtFacetSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "facetSuffix"};
static const lean_object* l_Lake_Formatters_fmtFacetSuffix___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFacetSuffix___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtFacetSuffix___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFacetSuffix___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFacetSuffix___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtFacetSuffix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFacetSuffix___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtFacetSuffix___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 19, 148, 195, 91, 53, 9, 109)}};
static const lean_object* l_Lake_Formatters_fmtFacetSuffix___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFacetSuffix___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetSuffix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetSuffix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtFacetSuffix"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 251, 185, 9, 44, 12, 71, 42)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtPackageTargetLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "packageTargetLit"};
static const lean_object* l_Lake_Formatters_fmtPackageTargetLit___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPackageTargetLit___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetLit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageTargetLit___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageTargetLit___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageTargetLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 101, 186, 35, 177, 203, 61, 85)}};
static const lean_object* l_Lake_Formatters_fmtPackageTargetLit___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPackageTargetLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetLit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtPackageTargetLit"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 82, 40, 155, 105, 96, 49, 53)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Formatters_fmtModuleTargetKeyLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "moduleTargetKeyLit"};
static const lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtModuleTargetKeyLit___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtModuleTargetKeyLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 150, 87, 20, 34, 170, 193, 64)}};
static const lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtModuleTargetKeyLit"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 53, 220, 57, 45, 254, 134, 82)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtPackageTargetKeyLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "packageTargetKeyLit"};
static const lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPackageTargetKeyLit___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtPackageTargetKeyLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 78, 171, 75, 222, 86, 241, 235)}};
static const lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtPackageTargetKeyLit"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 150, 135, 196, 167, 184, 111, 40)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___boxed(lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "metaIf"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 98, 156, 191, 205, 206, 20, 202)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1_value;
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cmdDo"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__2 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__2_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(97, 39, 184, 30, 65, 63, 201, 66)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtMetaIf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtMetaIf___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMetaIf"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(178, 75, 147, 80, 6, 41, 61, 18)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtRunIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "runIO"};
static const lean_object* l_Lake_Formatters_fmtRunIO___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtRunIO___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtRunIO___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtRunIO___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRunIO___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 13, 75, 143, 104, 166, 231, 81)}};
static const lean_ctor_object l_Lake_Formatters_fmtRunIO___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtRunIO___closed__1_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtRunIO___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 189, 119, 141, 116, 67, 96, 12)}};
static const lean_object* l_Lake_Formatters_fmtRunIO___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtRunIO___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRunIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRunIO___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtRunIO"};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtGetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 224, 168, 72, 173, 113, 29, 138)}};
static const lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtGetConfig(lean_object* v_x_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__3));
lean_inc(v_x_11_);
v___x_15_ = l_Lean_Syntax_isOfKind(v_x_11_, v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; lean_object* v___x_17_; 
lean_dec(v_x_11_);
v___x_16_ = l_Lean_Fmt_Error_partialFormatter;
v___x_17_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_a_13_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_18_ = lean_unsigned_to_nat(1u);
v___x_19_ = l_Lean_Syntax_getArg(v_x_11_, v___x_18_);
v___x_20_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v___x_19_);
v___x_21_ = l_Lean_Syntax_isOfKind(v___x_19_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; 
lean_dec(v___x_19_);
lean_dec(v_x_11_);
v___x_22_ = l_Lean_Fmt_Error_partialFormatter;
v___x_23_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
lean_ctor_set(v___x_23_, 1, v_a_13_);
return v___x_23_;
}
else
{
lean_object* v___x_24_; lean_object* v_getConfigTk_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_24_ = lean_unsigned_to_nat(0u);
v_getConfigTk_25_ = l_Lean_Syntax_getArg(v_x_11_, v___x_24_);
lean_dec(v_x_11_);
v___x_26_ = lean_unsigned_to_nat(2u);
v___x_27_ = lean_mk_empty_array_with_capacity(v___x_26_);
v___x_28_ = lean_array_push(v___x_27_, v_getConfigTk_25_);
v___x_29_ = lean_array_push(v___x_28_, v___x_19_);
v___x_30_ = l_Lean_Fmt_fmtAppLike(v___x_29_, v_a_12_, v_a_13_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtGetConfig___boxed(lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lake_Formatters_fmtGetConfig(v_x_31_, v_a_32_, v_a_33_);
lean_dec_ref(v_a_32_);
return v_res_34_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_42_ = l_Lean_Fmt_fmtAttribute;
v___x_43_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__3));
v___x_44_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___closed__2));
v___x_45_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtGetConfig___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_42_, v___x_43_, v___x_44_, v___x_45_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___boxed(lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1();
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(lean_object* v_kwTk_53_, lean_object* v_name_x3f_54_, lean_object* v_config_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Fmt_fmt(v_kwTk_53_, v_a_56_, v_a_57_);
if (lean_ptr_tag(v___x_58_) == 0)
{
lean_object* v_a_59_; lean_object* v_a_60_; lean_object* v___y_62_; 
v_a_59_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_a_59_);
v_a_60_ = lean_ctor_get(v___x_58_, 1);
lean_inc(v_a_60_);
lean_dec_ref_known(v___x_58_, 2);
if (!lean_is_scalar(v_name_x3f_54_))
{
lean_object* v_val_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_81_; 
v_val_74_ = lean_ctor_get(v_name_x3f_54_, 0);
v_isSharedCheck_81_ = !lean_is_exclusive(v_name_x3f_54_);
if (v_isSharedCheck_81_ == 0)
{
v___x_76_ = v_name_x3f_54_;
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_val_74_);
lean_dec(v_name_x3f_54_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_79_; 
if (v_isShared_77_ == 0)
{
v___x_79_ = v___x_76_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_val_74_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
v___y_62_ = v___x_79_;
goto v___jp_61_;
}
}
}
else
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
v___y_62_ = v___x_73_;
goto v___jp_61_;
}
v___jp_61_:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Fmt_fmt_x3f(v___y_62_, v_a_56_, v_a_60_);
if (lean_ptr_tag(v___x_63_) == 0)
{
lean_object* v_a_64_; lean_object* v_a_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v_a_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_a_64_);
v_a_65_ = lean_ctor_get(v___x_63_, 1);
lean_inc(v_a_65_);
lean_dec_ref_known(v___x_63_, 2);
v___x_66_ = lean_unsigned_to_nat(2u);
v___x_67_ = lean_mk_empty_array_with_capacity(v___x_66_);
v___x_68_ = lean_array_push(v___x_67_, v_a_59_);
v___x_69_ = lean_array_push(v___x_68_, v_a_64_);
v___x_70_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___closed__0));
v___x_71_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_69_, v___x_70_);
v___x_72_ = l_Lake_Formatters_fmtWithOptConfig(v___x_71_, v_config_55_, v_a_56_, v_a_65_);
return v___x_72_;
}
else
{
lean_dec(v_a_59_);
lean_dec(v_config_55_);
return v___x_63_;
}
}
}
else
{
lean_dec(v_config_55_);
lean_dec(v_name_x3f_54_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___boxed(lean_object* v_kwTk_82_, lean_object* v_name_x3f_83_, lean_object* v_config_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v_kwTk_82_, v_name_x3f_83_, v_config_84_, v_a_85_, v_a_86_);
lean_dec_ref(v_a_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageCommand(lean_object* v_x_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__1));
lean_inc(v_x_121_);
v___x_125_ = l_Lean_Syntax_isOfKind(v_x_121_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v_x_121_);
v___x_126_ = l_Lean_Fmt_Error_partialFormatter;
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_123_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___y_132_; lean_object* v_name_x3f_133_; lean_object* v___y_134_; lean_object* v___y_135_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v_attributes_x3f_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v_docComment_x3f_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_185_ = l_Lean_Syntax_getArg(v_x_121_, v___x_128_);
v___x_186_ = l_Lean_Syntax_isNone(v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_185_);
v___x_188_ = l_Lean_Syntax_matchesNull(v___x_185_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_dec(v___x_185_);
lean_dec(v_x_121_);
v___x_189_ = l_Lean_Fmt_Error_partialFormatter;
v___x_190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
lean_ctor_set(v___x_190_, 1, v_a_123_);
return v___x_190_;
}
else
{
lean_object* v_docComment_x3f_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_docComment_x3f_191_ = l_Lean_Syntax_getArg(v___x_185_, v___x_128_);
lean_dec(v___x_185_);
v___x_192_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_191_);
v___x_193_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_191_, v___x_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; lean_object* v___x_195_; 
lean_dec(v_docComment_x3f_191_);
lean_dec(v_x_121_);
v___x_194_ = l_Lean_Fmt_Error_partialFormatter;
v___x_195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v_a_123_);
return v___x_195_;
}
else
{
lean_object* v___x_196_; 
v___x_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_196_, 0, v_docComment_x3f_191_);
v_docComment_x3f_169_ = v___x_196_;
v___y_170_ = v_a_122_;
v___y_171_ = v_a_123_;
goto v___jp_168_;
}
}
}
else
{
lean_object* v___x_197_; 
lean_dec(v___x_185_);
v___x_197_ = lean_box(0);
v_docComment_x3f_169_ = v___x_197_;
v___y_170_ = v_a_122_;
v___y_171_ = v_a_123_;
goto v___jp_168_;
}
v___jp_129_:
{
lean_object* v___x_136_; lean_object* v_config_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_136_ = lean_unsigned_to_nat(4u);
v_config_137_ = l_Lean_Syntax_getArg(v_x_121_, v___x_136_);
lean_dec(v_x_121_);
v___x_138_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__3));
lean_inc(v_config_137_);
v___x_139_ = l_Lean_Syntax_isOfKind(v_config_137_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_141_; 
lean_dec(v_config_137_);
lean_dec(v_name_x3f_133_);
lean_dec(v___y_132_);
lean_dec(v___y_131_);
lean_dec(v___y_130_);
v___x_140_ = l_Lean_Fmt_Error_partialFormatter;
v___x_141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v___y_135_);
return v___x_141_;
}
else
{
lean_object* v___x_142_; 
v___x_142_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v___y_132_, v_name_x3f_133_, v_config_137_, v___y_134_, v___y_135_);
if (lean_ptr_tag(v___x_142_) == 0)
{
lean_object* v_a_143_; lean_object* v_a_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v_a_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc(v_a_143_);
v_a_144_ = lean_ctor_get(v___x_142_, 1);
lean_inc(v_a_144_);
lean_dec_ref_known(v___x_142_, 2);
v___x_145_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_146_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_131_, v___y_130_, v___x_145_, v_a_143_, v___y_134_, v_a_144_);
return v___x_146_;
}
else
{
lean_dec(v___y_131_);
lean_dec(v___y_130_);
return v___x_142_;
}
}
}
v___jp_147_:
{
lean_object* v___x_153_; lean_object* v_packageTk_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_153_ = lean_unsigned_to_nat(2u);
v_packageTk_154_ = l_Lean_Syntax_getArg(v_x_121_, v___x_153_);
v___x_155_ = lean_unsigned_to_nat(3u);
v___x_156_ = l_Lean_Syntax_getArg(v_x_121_, v___x_155_);
v___x_157_ = l_Lean_Syntax_isNone(v___x_156_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; 
lean_inc(v___x_156_);
v___x_158_ = l_Lean_Syntax_matchesNull(v___x_156_, v___y_148_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
lean_dec(v___x_156_);
lean_dec(v_packageTk_154_);
lean_dec(v_attributes_x3f_150_);
lean_dec(v___y_149_);
lean_dec(v_x_121_);
v___x_159_ = l_Lean_Fmt_Error_partialFormatter;
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v___y_152_);
return v___x_160_;
}
else
{
lean_object* v_name_x3f_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_name_x3f_161_ = l_Lean_Syntax_getArg(v___x_156_, v___x_128_);
lean_dec(v___x_156_);
v___x_162_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_161_);
v___x_163_ = l_Lean_Syntax_isOfKind(v_name_x3f_161_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; 
lean_dec(v_name_x3f_161_);
lean_dec(v_packageTk_154_);
lean_dec(v_attributes_x3f_150_);
lean_dec(v___y_149_);
lean_dec(v_x_121_);
v___x_164_ = l_Lean_Fmt_Error_partialFormatter;
v___x_165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___y_152_);
return v___x_165_;
}
else
{
lean_object* v___x_166_; 
v___x_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_166_, 0, v_name_x3f_161_);
v___y_130_ = v_attributes_x3f_150_;
v___y_131_ = v___y_149_;
v___y_132_ = v_packageTk_154_;
v_name_x3f_133_ = v___x_166_;
v___y_134_ = v___y_151_;
v___y_135_ = v___y_152_;
goto v___jp_129_;
}
}
}
else
{
lean_object* v___x_167_; 
lean_dec(v___x_156_);
v___x_167_ = lean_box(0);
v___y_130_ = v_attributes_x3f_150_;
v___y_131_ = v___y_149_;
v___y_132_ = v_packageTk_154_;
v_name_x3f_133_ = v___x_167_;
v___y_134_ = v___y_151_;
v___y_135_ = v___y_152_;
goto v___jp_129_;
}
}
v___jp_168_:
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v___x_173_ = l_Lean_Syntax_getArg(v_x_121_, v___x_172_);
v___x_174_ = l_Lean_Syntax_isNone(v___x_173_);
if (v___x_174_ == 0)
{
uint8_t v___x_175_; 
lean_inc(v___x_173_);
v___x_175_ = l_Lean_Syntax_matchesNull(v___x_173_, v___x_172_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_177_; 
lean_dec(v___x_173_);
lean_dec(v_docComment_x3f_169_);
lean_dec(v_x_121_);
v___x_176_ = l_Lean_Fmt_Error_partialFormatter;
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
lean_ctor_set(v___x_177_, 1, v___y_171_);
return v___x_177_;
}
else
{
lean_object* v_attributes_x3f_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v_attributes_x3f_178_ = l_Lean_Syntax_getArg(v___x_173_, v___x_128_);
lean_dec(v___x_173_);
v___x_179_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_178_);
v___x_180_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_178_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v_attributes_x3f_178_);
lean_dec(v_docComment_x3f_169_);
lean_dec(v_x_121_);
v___x_181_ = l_Lean_Fmt_Error_partialFormatter;
v___x_182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
lean_ctor_set(v___x_182_, 1, v___y_171_);
return v___x_182_;
}
else
{
lean_object* v___x_183_; 
v___x_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_183_, 0, v_attributes_x3f_178_);
v___y_148_ = v___x_172_;
v___y_149_ = v_docComment_x3f_169_;
v_attributes_x3f_150_ = v___x_183_;
v___y_151_ = v___y_170_;
v___y_152_ = v___y_171_;
goto v___jp_147_;
}
}
}
else
{
lean_object* v___x_184_; 
lean_dec(v___x_173_);
v___x_184_ = lean_box(0);
v___y_148_ = v___x_172_;
v___y_149_ = v_docComment_x3f_169_;
v_attributes_x3f_150_ = v___x_184_;
v___y_151_ = v___y_170_;
v___y_152_ = v___y_171_;
goto v___jp_147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageCommand___boxed(lean_object* v_x_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_Lake_Formatters_fmtPackageCommand(v_x_198_, v_a_199_, v_a_200_);
lean_dec_ref(v_a_199_);
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1(){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_208_ = l_Lean_Fmt_fmtAttribute;
v___x_209_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__1));
v___x_210_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___closed__1));
v___x_211_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPackageCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_208_, v___x_209_, v___x_210_, v___x_211_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___boxed(lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1();
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanLibCommand(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lake_Formatters_fmtLeanLibCommand___closed__1));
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
lean_object* v___x_228_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v_name_x3f_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v_attributes_x3f_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v_docComment_x3f_269_; lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_285_ = l_Lean_Syntax_getArg(v_x_221_, v___x_228_);
v___x_286_ = l_Lean_Syntax_isNone(v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_287_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_285_);
v___x_288_ = l_Lean_Syntax_matchesNull(v___x_285_, v___x_287_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; lean_object* v___x_290_; 
lean_dec(v___x_285_);
lean_dec(v_x_221_);
v___x_289_ = l_Lean_Fmt_Error_partialFormatter;
v___x_290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v_a_223_);
return v___x_290_;
}
else
{
lean_object* v_docComment_x3f_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v_docComment_x3f_291_ = l_Lean_Syntax_getArg(v___x_285_, v___x_228_);
lean_dec(v___x_285_);
v___x_292_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_291_);
v___x_293_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_291_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_dec(v_docComment_x3f_291_);
lean_dec(v_x_221_);
v___x_294_ = l_Lean_Fmt_Error_partialFormatter;
v___x_295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v_a_223_);
return v___x_295_;
}
else
{
lean_object* v___x_296_; 
v___x_296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_296_, 0, v_docComment_x3f_291_);
v_docComment_x3f_269_ = v___x_296_;
v___y_270_ = v_a_222_;
v___y_271_ = v_a_223_;
goto v___jp_268_;
}
}
}
else
{
lean_object* v___x_297_; 
lean_dec(v___x_285_);
v___x_297_ = lean_box(0);
v_docComment_x3f_269_ = v___x_297_;
v___y_270_ = v_a_222_;
v___y_271_ = v_a_223_;
goto v___jp_268_;
}
v___jp_229_:
{
lean_object* v___x_236_; lean_object* v_config_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_236_ = lean_unsigned_to_nat(4u);
v_config_237_ = l_Lean_Syntax_getArg(v_x_221_, v___x_236_);
lean_dec(v_x_221_);
v___x_238_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__3));
lean_inc(v_config_237_);
v___x_239_ = l_Lean_Syntax_isOfKind(v_config_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___x_241_; 
lean_dec(v_config_237_);
lean_dec(v_name_x3f_233_);
lean_dec(v___y_232_);
lean_dec(v___y_231_);
lean_dec(v___y_230_);
v___x_240_ = l_Lean_Fmt_Error_partialFormatter;
v___x_241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
lean_ctor_set(v___x_241_, 1, v___y_235_);
return v___x_241_;
}
else
{
lean_object* v___x_242_; 
v___x_242_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v___y_231_, v_name_x3f_233_, v_config_237_, v___y_234_, v___y_235_);
if (lean_ptr_tag(v___x_242_) == 0)
{
lean_object* v_a_243_; lean_object* v_a_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v_a_243_ = lean_ctor_get(v___x_242_, 0);
lean_inc(v_a_243_);
v_a_244_ = lean_ctor_get(v___x_242_, 1);
lean_inc(v_a_244_);
lean_dec_ref_known(v___x_242_, 2);
v___x_245_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_246_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_230_, v___y_232_, v___x_245_, v_a_243_, v___y_234_, v_a_244_);
return v___x_246_;
}
else
{
lean_dec(v___y_232_);
lean_dec(v___y_230_);
return v___x_242_;
}
}
}
v___jp_247_:
{
lean_object* v___x_253_; lean_object* v_leanLibTk_254_; lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_253_ = lean_unsigned_to_nat(2u);
v_leanLibTk_254_ = l_Lean_Syntax_getArg(v_x_221_, v___x_253_);
v___x_255_ = lean_unsigned_to_nat(3u);
v___x_256_ = l_Lean_Syntax_getArg(v_x_221_, v___x_255_);
v___x_257_ = l_Lean_Syntax_isNone(v___x_256_);
if (v___x_257_ == 0)
{
uint8_t v___x_258_; 
lean_inc(v___x_256_);
v___x_258_ = l_Lean_Syntax_matchesNull(v___x_256_, v___y_249_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec(v___x_256_);
lean_dec(v_leanLibTk_254_);
lean_dec(v_attributes_x3f_250_);
lean_dec(v___y_248_);
lean_dec(v_x_221_);
v___x_259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___y_252_);
return v___x_260_;
}
else
{
lean_object* v_name_x3f_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v_name_x3f_261_ = l_Lean_Syntax_getArg(v___x_256_, v___x_228_);
lean_dec(v___x_256_);
v___x_262_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_261_);
v___x_263_ = l_Lean_Syntax_isOfKind(v_name_x3f_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec(v_name_x3f_261_);
lean_dec(v_leanLibTk_254_);
lean_dec(v_attributes_x3f_250_);
lean_dec(v___y_248_);
lean_dec(v_x_221_);
v___x_264_ = l_Lean_Fmt_Error_partialFormatter;
v___x_265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set(v___x_265_, 1, v___y_252_);
return v___x_265_;
}
else
{
lean_object* v___x_266_; 
v___x_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_266_, 0, v_name_x3f_261_);
v___y_230_ = v___y_248_;
v___y_231_ = v_leanLibTk_254_;
v___y_232_ = v_attributes_x3f_250_;
v_name_x3f_233_ = v___x_266_;
v___y_234_ = v___y_251_;
v___y_235_ = v___y_252_;
goto v___jp_229_;
}
}
}
else
{
lean_object* v___x_267_; 
lean_dec(v___x_256_);
v___x_267_ = lean_box(0);
v___y_230_ = v___y_248_;
v___y_231_ = v_leanLibTk_254_;
v___y_232_ = v_attributes_x3f_250_;
v_name_x3f_233_ = v___x_267_;
v___y_234_ = v___y_251_;
v___y_235_ = v___y_252_;
goto v___jp_229_;
}
}
v___jp_268_:
{
lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_272_ = lean_unsigned_to_nat(1u);
v___x_273_ = l_Lean_Syntax_getArg(v_x_221_, v___x_272_);
v___x_274_ = l_Lean_Syntax_isNone(v___x_273_);
if (v___x_274_ == 0)
{
uint8_t v___x_275_; 
lean_inc(v___x_273_);
v___x_275_ = l_Lean_Syntax_matchesNull(v___x_273_, v___x_272_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v___x_273_);
lean_dec(v_docComment_x3f_269_);
lean_dec(v_x_221_);
v___x_276_ = l_Lean_Fmt_Error_partialFormatter;
v___x_277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v___y_271_);
return v___x_277_;
}
else
{
lean_object* v_attributes_x3f_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v_attributes_x3f_278_ = l_Lean_Syntax_getArg(v___x_273_, v___x_228_);
lean_dec(v___x_273_);
v___x_279_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_278_);
v___x_280_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_278_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; 
lean_dec(v_attributes_x3f_278_);
lean_dec(v_docComment_x3f_269_);
lean_dec(v_x_221_);
v___x_281_ = l_Lean_Fmt_Error_partialFormatter;
v___x_282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v___y_271_);
return v___x_282_;
}
else
{
lean_object* v___x_283_; 
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v_attributes_x3f_278_);
v___y_248_ = v_docComment_x3f_269_;
v___y_249_ = v___x_272_;
v_attributes_x3f_250_ = v___x_283_;
v___y_251_ = v___y_270_;
v___y_252_ = v___y_271_;
goto v___jp_247_;
}
}
}
else
{
lean_object* v___x_284_; 
lean_dec(v___x_273_);
v___x_284_ = lean_box(0);
v___y_248_ = v_docComment_x3f_269_;
v___y_249_ = v___x_272_;
v_attributes_x3f_250_ = v___x_284_;
v___y_251_ = v___y_270_;
v___y_252_ = v___y_271_;
goto v___jp_247_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanLibCommand___boxed(lean_object* v_x_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lake_Formatters_fmtLeanLibCommand(v_x_298_, v_a_299_, v_a_300_);
lean_dec_ref(v_a_299_);
return v_res_301_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1(){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_308_ = l_Lean_Fmt_fmtAttribute;
v___x_309_ = ((lean_object*)(l_Lake_Formatters_fmtLeanLibCommand___closed__1));
v___x_310_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___closed__1));
v___x_311_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtLeanLibCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_308_, v___x_309_, v___x_310_, v___x_311_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___boxed(lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1();
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanExeCommand(lean_object* v_x_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = ((lean_object*)(l_Lake_Formatters_fmtLeanExeCommand___closed__1));
lean_inc(v_x_321_);
v___x_325_ = l_Lean_Syntax_isOfKind(v_x_321_, v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec(v_x_321_);
v___x_326_ = l_Lean_Fmt_Error_partialFormatter;
v___x_327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v_a_323_);
return v___x_327_;
}
else
{
lean_object* v___x_328_; lean_object* v___y_330_; lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v_name_x3f_333_; lean_object* v___y_334_; lean_object* v___y_335_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v_attributes_x3f_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v_docComment_x3f_369_; lean_object* v___y_370_; lean_object* v___y_371_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_328_ = lean_unsigned_to_nat(0u);
v___x_385_ = l_Lean_Syntax_getArg(v_x_321_, v___x_328_);
v___x_386_ = l_Lean_Syntax_isNone(v___x_385_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_387_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_385_);
v___x_388_ = l_Lean_Syntax_matchesNull(v___x_385_, v___x_387_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; 
lean_dec(v___x_385_);
lean_dec(v_x_321_);
v___x_389_ = l_Lean_Fmt_Error_partialFormatter;
v___x_390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v_a_323_);
return v___x_390_;
}
else
{
lean_object* v_docComment_x3f_391_; lean_object* v___x_392_; uint8_t v___x_393_; 
v_docComment_x3f_391_ = l_Lean_Syntax_getArg(v___x_385_, v___x_328_);
lean_dec(v___x_385_);
v___x_392_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_391_);
v___x_393_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_391_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; lean_object* v___x_395_; 
lean_dec(v_docComment_x3f_391_);
lean_dec(v_x_321_);
v___x_394_ = l_Lean_Fmt_Error_partialFormatter;
v___x_395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
lean_ctor_set(v___x_395_, 1, v_a_323_);
return v___x_395_;
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v_docComment_x3f_391_);
v_docComment_x3f_369_ = v___x_396_;
v___y_370_ = v_a_322_;
v___y_371_ = v_a_323_;
goto v___jp_368_;
}
}
}
else
{
lean_object* v___x_397_; 
lean_dec(v___x_385_);
v___x_397_ = lean_box(0);
v_docComment_x3f_369_ = v___x_397_;
v___y_370_ = v_a_322_;
v___y_371_ = v_a_323_;
goto v___jp_368_;
}
v___jp_329_:
{
lean_object* v___x_336_; lean_object* v_config_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_336_ = lean_unsigned_to_nat(4u);
v_config_337_ = l_Lean_Syntax_getArg(v_x_321_, v___x_336_);
lean_dec(v_x_321_);
v___x_338_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__3));
lean_inc(v_config_337_);
v___x_339_ = l_Lean_Syntax_isOfKind(v_config_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v_config_337_);
lean_dec(v_name_x3f_333_);
lean_dec(v___y_332_);
lean_dec(v___y_331_);
lean_dec(v___y_330_);
v___x_340_ = l_Lean_Fmt_Error_partialFormatter;
v___x_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___y_335_);
return v___x_341_;
}
else
{
lean_object* v___x_342_; 
v___x_342_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v___y_330_, v_name_x3f_333_, v_config_337_, v___y_334_, v___y_335_);
if (lean_ptr_tag(v___x_342_) == 0)
{
lean_object* v_a_343_; lean_object* v_a_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v_a_343_ = lean_ctor_get(v___x_342_, 0);
lean_inc(v_a_343_);
v_a_344_ = lean_ctor_get(v___x_342_, 1);
lean_inc(v_a_344_);
lean_dec_ref_known(v___x_342_, 2);
v___x_345_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_346_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_332_, v___y_331_, v___x_345_, v_a_343_, v___y_334_, v_a_344_);
return v___x_346_;
}
else
{
lean_dec(v___y_332_);
lean_dec(v___y_331_);
return v___x_342_;
}
}
}
v___jp_347_:
{
lean_object* v___x_353_; lean_object* v_leanExeTk_354_; lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_353_ = lean_unsigned_to_nat(2u);
v_leanExeTk_354_ = l_Lean_Syntax_getArg(v_x_321_, v___x_353_);
v___x_355_ = lean_unsigned_to_nat(3u);
v___x_356_ = l_Lean_Syntax_getArg(v_x_321_, v___x_355_);
v___x_357_ = l_Lean_Syntax_isNone(v___x_356_);
if (v___x_357_ == 0)
{
uint8_t v___x_358_; 
lean_inc(v___x_356_);
v___x_358_ = l_Lean_Syntax_matchesNull(v___x_356_, v___y_348_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_360_; 
lean_dec(v___x_356_);
lean_dec(v_leanExeTk_354_);
lean_dec(v_attributes_x3f_350_);
lean_dec(v___y_349_);
lean_dec(v_x_321_);
v___x_359_ = l_Lean_Fmt_Error_partialFormatter;
v___x_360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
lean_ctor_set(v___x_360_, 1, v___y_352_);
return v___x_360_;
}
else
{
lean_object* v_name_x3f_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v_name_x3f_361_ = l_Lean_Syntax_getArg(v___x_356_, v___x_328_);
lean_dec(v___x_356_);
v___x_362_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_361_);
v___x_363_ = l_Lean_Syntax_isOfKind(v_name_x3f_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; lean_object* v___x_365_; 
lean_dec(v_name_x3f_361_);
lean_dec(v_leanExeTk_354_);
lean_dec(v_attributes_x3f_350_);
lean_dec(v___y_349_);
lean_dec(v_x_321_);
v___x_364_ = l_Lean_Fmt_Error_partialFormatter;
v___x_365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
lean_ctor_set(v___x_365_, 1, v___y_352_);
return v___x_365_;
}
else
{
lean_object* v___x_366_; 
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v_name_x3f_361_);
v___y_330_ = v_leanExeTk_354_;
v___y_331_ = v_attributes_x3f_350_;
v___y_332_ = v___y_349_;
v_name_x3f_333_ = v___x_366_;
v___y_334_ = v___y_351_;
v___y_335_ = v___y_352_;
goto v___jp_329_;
}
}
}
else
{
lean_object* v___x_367_; 
lean_dec(v___x_356_);
v___x_367_ = lean_box(0);
v___y_330_ = v_leanExeTk_354_;
v___y_331_ = v_attributes_x3f_350_;
v___y_332_ = v___y_349_;
v_name_x3f_333_ = v___x_367_;
v___y_334_ = v___y_351_;
v___y_335_ = v___y_352_;
goto v___jp_329_;
}
}
v___jp_368_:
{
lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_372_ = lean_unsigned_to_nat(1u);
v___x_373_ = l_Lean_Syntax_getArg(v_x_321_, v___x_372_);
v___x_374_ = l_Lean_Syntax_isNone(v___x_373_);
if (v___x_374_ == 0)
{
uint8_t v___x_375_; 
lean_inc(v___x_373_);
v___x_375_ = l_Lean_Syntax_matchesNull(v___x_373_, v___x_372_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; 
lean_dec(v___x_373_);
lean_dec(v_docComment_x3f_369_);
lean_dec(v_x_321_);
v___x_376_ = l_Lean_Fmt_Error_partialFormatter;
v___x_377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v___y_371_);
return v___x_377_;
}
else
{
lean_object* v_attributes_x3f_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v_attributes_x3f_378_ = l_Lean_Syntax_getArg(v___x_373_, v___x_328_);
lean_dec(v___x_373_);
v___x_379_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_378_);
v___x_380_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_378_, v___x_379_);
if (v___x_380_ == 0)
{
lean_object* v___x_381_; lean_object* v___x_382_; 
lean_dec(v_attributes_x3f_378_);
lean_dec(v_docComment_x3f_369_);
lean_dec(v_x_321_);
v___x_381_ = l_Lean_Fmt_Error_partialFormatter;
v___x_382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
lean_ctor_set(v___x_382_, 1, v___y_371_);
return v___x_382_;
}
else
{
lean_object* v___x_383_; 
v___x_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_383_, 0, v_attributes_x3f_378_);
v___y_348_ = v___x_372_;
v___y_349_ = v_docComment_x3f_369_;
v_attributes_x3f_350_ = v___x_383_;
v___y_351_ = v___y_370_;
v___y_352_ = v___y_371_;
goto v___jp_347_;
}
}
}
else
{
lean_object* v___x_384_; 
lean_dec(v___x_373_);
v___x_384_ = lean_box(0);
v___y_348_ = v___x_372_;
v___y_349_ = v_docComment_x3f_369_;
v_attributes_x3f_350_ = v___x_384_;
v___y_351_ = v___y_370_;
v___y_352_ = v___y_371_;
goto v___jp_347_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLeanExeCommand___boxed(lean_object* v_x_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lake_Formatters_fmtLeanExeCommand(v_x_398_, v_a_399_, v_a_400_);
lean_dec_ref(v_a_399_);
return v_res_401_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1(){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_408_ = l_Lean_Fmt_fmtAttribute;
v___x_409_ = ((lean_object*)(l_Lake_Formatters_fmtLeanExeCommand___closed__1));
v___x_410_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___closed__1));
v___x_411_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtLeanExeCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_408_, v___x_409_, v___x_410_, v___x_411_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___boxed(lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1();
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputFileCommand(lean_object* v_x_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = ((lean_object*)(l_Lake_Formatters_fmtInputFileCommand___closed__1));
lean_inc(v_x_421_);
v___x_425_ = l_Lean_Syntax_isOfKind(v_x_421_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; 
lean_dec(v_x_421_);
v___x_426_ = l_Lean_Fmt_Error_partialFormatter;
v___x_427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v_a_423_);
return v___x_427_;
}
else
{
lean_object* v___x_428_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; lean_object* v_name_x3f_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_448_; lean_object* v___y_449_; lean_object* v_attributes_x3f_450_; lean_object* v___y_451_; lean_object* v___y_452_; lean_object* v_docComment_x3f_469_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_485_ = l_Lean_Syntax_getArg(v_x_421_, v___x_428_);
v___x_486_ = l_Lean_Syntax_isNone(v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_487_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_485_);
v___x_488_ = l_Lean_Syntax_matchesNull(v___x_485_, v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; 
lean_dec(v___x_485_);
lean_dec(v_x_421_);
v___x_489_ = l_Lean_Fmt_Error_partialFormatter;
v___x_490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
lean_ctor_set(v___x_490_, 1, v_a_423_);
return v___x_490_;
}
else
{
lean_object* v_docComment_x3f_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v_docComment_x3f_491_ = l_Lean_Syntax_getArg(v___x_485_, v___x_428_);
lean_dec(v___x_485_);
v___x_492_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_491_);
v___x_493_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_491_, v___x_492_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; lean_object* v___x_495_; 
lean_dec(v_docComment_x3f_491_);
lean_dec(v_x_421_);
v___x_494_ = l_Lean_Fmt_Error_partialFormatter;
v___x_495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v_a_423_);
return v___x_495_;
}
else
{
lean_object* v___x_496_; 
v___x_496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_496_, 0, v_docComment_x3f_491_);
v_docComment_x3f_469_ = v___x_496_;
v___y_470_ = v_a_422_;
v___y_471_ = v_a_423_;
goto v___jp_468_;
}
}
}
else
{
lean_object* v___x_497_; 
lean_dec(v___x_485_);
v___x_497_ = lean_box(0);
v_docComment_x3f_469_ = v___x_497_;
v___y_470_ = v_a_422_;
v___y_471_ = v_a_423_;
goto v___jp_468_;
}
v___jp_429_:
{
lean_object* v___x_436_; lean_object* v_config_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_436_ = lean_unsigned_to_nat(4u);
v_config_437_ = l_Lean_Syntax_getArg(v_x_421_, v___x_436_);
lean_dec(v_x_421_);
v___x_438_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__3));
lean_inc(v_config_437_);
v___x_439_ = l_Lean_Syntax_isOfKind(v_config_437_, v___x_438_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; lean_object* v___x_441_; 
lean_dec(v_config_437_);
lean_dec(v_name_x3f_433_);
lean_dec(v___y_432_);
lean_dec(v___y_431_);
lean_dec(v___y_430_);
v___x_440_ = l_Lean_Fmt_Error_partialFormatter;
v___x_441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___y_435_);
return v___x_441_;
}
else
{
lean_object* v___x_442_; 
v___x_442_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v___y_432_, v_name_x3f_433_, v_config_437_, v___y_434_, v___y_435_);
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_object* v_a_443_; lean_object* v_a_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v_a_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_a_443_);
v_a_444_ = lean_ctor_get(v___x_442_, 1);
lean_inc(v_a_444_);
lean_dec_ref_known(v___x_442_, 2);
v___x_445_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_446_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_431_, v___y_430_, v___x_445_, v_a_443_, v___y_434_, v_a_444_);
return v___x_446_;
}
else
{
lean_dec(v___y_431_);
lean_dec(v___y_430_);
return v___x_442_;
}
}
}
v___jp_447_:
{
lean_object* v___x_453_; lean_object* v_inputFileTk_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_453_ = lean_unsigned_to_nat(2u);
v_inputFileTk_454_ = l_Lean_Syntax_getArg(v_x_421_, v___x_453_);
v___x_455_ = lean_unsigned_to_nat(3u);
v___x_456_ = l_Lean_Syntax_getArg(v_x_421_, v___x_455_);
v___x_457_ = l_Lean_Syntax_isNone(v___x_456_);
if (v___x_457_ == 0)
{
uint8_t v___x_458_; 
lean_inc(v___x_456_);
v___x_458_ = l_Lean_Syntax_matchesNull(v___x_456_, v___y_449_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; lean_object* v___x_460_; 
lean_dec(v___x_456_);
lean_dec(v_inputFileTk_454_);
lean_dec(v_attributes_x3f_450_);
lean_dec(v___y_448_);
lean_dec(v_x_421_);
v___x_459_ = l_Lean_Fmt_Error_partialFormatter;
v___x_460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___y_452_);
return v___x_460_;
}
else
{
lean_object* v_name_x3f_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v_name_x3f_461_ = l_Lean_Syntax_getArg(v___x_456_, v___x_428_);
lean_dec(v___x_456_);
v___x_462_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_461_);
v___x_463_ = l_Lean_Syntax_isOfKind(v_name_x3f_461_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; 
lean_dec(v_name_x3f_461_);
lean_dec(v_inputFileTk_454_);
lean_dec(v_attributes_x3f_450_);
lean_dec(v___y_448_);
lean_dec(v_x_421_);
v___x_464_ = l_Lean_Fmt_Error_partialFormatter;
v___x_465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v___y_452_);
return v___x_465_;
}
else
{
lean_object* v___x_466_; 
v___x_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_466_, 0, v_name_x3f_461_);
v___y_430_ = v_attributes_x3f_450_;
v___y_431_ = v___y_448_;
v___y_432_ = v_inputFileTk_454_;
v_name_x3f_433_ = v___x_466_;
v___y_434_ = v___y_451_;
v___y_435_ = v___y_452_;
goto v___jp_429_;
}
}
}
else
{
lean_object* v___x_467_; 
lean_dec(v___x_456_);
v___x_467_ = lean_box(0);
v___y_430_ = v_attributes_x3f_450_;
v___y_431_ = v___y_448_;
v___y_432_ = v_inputFileTk_454_;
v_name_x3f_433_ = v___x_467_;
v___y_434_ = v___y_451_;
v___y_435_ = v___y_452_;
goto v___jp_429_;
}
}
v___jp_468_:
{
lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_472_ = lean_unsigned_to_nat(1u);
v___x_473_ = l_Lean_Syntax_getArg(v_x_421_, v___x_472_);
v___x_474_ = l_Lean_Syntax_isNone(v___x_473_);
if (v___x_474_ == 0)
{
uint8_t v___x_475_; 
lean_inc(v___x_473_);
v___x_475_ = l_Lean_Syntax_matchesNull(v___x_473_, v___x_472_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
lean_dec(v___x_473_);
lean_dec(v_docComment_x3f_469_);
lean_dec(v_x_421_);
v___x_476_ = l_Lean_Fmt_Error_partialFormatter;
v___x_477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___y_471_);
return v___x_477_;
}
else
{
lean_object* v_attributes_x3f_478_; lean_object* v___x_479_; uint8_t v___x_480_; 
v_attributes_x3f_478_ = l_Lean_Syntax_getArg(v___x_473_, v___x_428_);
lean_dec(v___x_473_);
v___x_479_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_478_);
v___x_480_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_478_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; 
lean_dec(v_attributes_x3f_478_);
lean_dec(v_docComment_x3f_469_);
lean_dec(v_x_421_);
v___x_481_ = l_Lean_Fmt_Error_partialFormatter;
v___x_482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
lean_ctor_set(v___x_482_, 1, v___y_471_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; 
v___x_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_483_, 0, v_attributes_x3f_478_);
v___y_448_ = v_docComment_x3f_469_;
v___y_449_ = v___x_472_;
v_attributes_x3f_450_ = v___x_483_;
v___y_451_ = v___y_470_;
v___y_452_ = v___y_471_;
goto v___jp_447_;
}
}
}
else
{
lean_object* v___x_484_; 
lean_dec(v___x_473_);
v___x_484_ = lean_box(0);
v___y_448_ = v_docComment_x3f_469_;
v___y_449_ = v___x_472_;
v_attributes_x3f_450_ = v___x_484_;
v___y_451_ = v___y_470_;
v___y_452_ = v___y_471_;
goto v___jp_447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputFileCommand___boxed(lean_object* v_x_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lake_Formatters_fmtInputFileCommand(v_x_498_, v_a_499_, v_a_500_);
lean_dec_ref(v_a_499_);
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1(){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_508_ = l_Lean_Fmt_fmtAttribute;
v___x_509_ = ((lean_object*)(l_Lake_Formatters_fmtInputFileCommand___closed__1));
v___x_510_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___closed__1));
v___x_511_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtInputFileCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_508_, v___x_509_, v___x_510_, v___x_511_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___boxed(lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1();
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputDirCommand(lean_object* v_x_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v___x_524_; uint8_t v___x_525_; 
v___x_524_ = ((lean_object*)(l_Lake_Formatters_fmtInputDirCommand___closed__1));
lean_inc(v_x_521_);
v___x_525_ = l_Lean_Syntax_isOfKind(v_x_521_, v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; lean_object* v___x_527_; 
lean_dec(v_x_521_);
v___x_526_ = l_Lean_Fmt_Error_partialFormatter;
v___x_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v_a_523_);
return v___x_527_;
}
else
{
lean_object* v___x_528_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v_name_x3f_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v_attributes_x3f_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v_docComment_x3f_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_585_ = l_Lean_Syntax_getArg(v_x_521_, v___x_528_);
v___x_586_ = l_Lean_Syntax_isNone(v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_585_);
v___x_588_ = l_Lean_Syntax_matchesNull(v___x_585_, v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; 
lean_dec(v___x_585_);
lean_dec(v_x_521_);
v___x_589_ = l_Lean_Fmt_Error_partialFormatter;
v___x_590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v_a_523_);
return v___x_590_;
}
else
{
lean_object* v_docComment_x3f_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v_docComment_x3f_591_ = l_Lean_Syntax_getArg(v___x_585_, v___x_528_);
lean_dec(v___x_585_);
v___x_592_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_591_);
v___x_593_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_591_, v___x_592_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; 
lean_dec(v_docComment_x3f_591_);
lean_dec(v_x_521_);
v___x_594_ = l_Lean_Fmt_Error_partialFormatter;
v___x_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
lean_ctor_set(v___x_595_, 1, v_a_523_);
return v___x_595_;
}
else
{
lean_object* v___x_596_; 
v___x_596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_596_, 0, v_docComment_x3f_591_);
v_docComment_x3f_569_ = v___x_596_;
v___y_570_ = v_a_522_;
v___y_571_ = v_a_523_;
goto v___jp_568_;
}
}
}
else
{
lean_object* v___x_597_; 
lean_dec(v___x_585_);
v___x_597_ = lean_box(0);
v_docComment_x3f_569_ = v___x_597_;
v___y_570_ = v_a_522_;
v___y_571_ = v_a_523_;
goto v___jp_568_;
}
v___jp_529_:
{
lean_object* v___x_536_; lean_object* v_config_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_536_ = lean_unsigned_to_nat(4u);
v_config_537_ = l_Lean_Syntax_getArg(v_x_521_, v___x_536_);
lean_dec(v_x_521_);
v___x_538_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__3));
lean_inc(v_config_537_);
v___x_539_ = l_Lean_Syntax_isOfKind(v_config_537_, v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; lean_object* v___x_541_; 
lean_dec(v_config_537_);
lean_dec(v_name_x3f_533_);
lean_dec(v___y_532_);
lean_dec(v___y_531_);
lean_dec(v___y_530_);
v___x_540_ = l_Lean_Fmt_Error_partialFormatter;
v___x_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v___y_535_);
return v___x_541_;
}
else
{
lean_object* v___x_542_; 
v___x_542_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand(v___y_531_, v_name_x3f_533_, v_config_537_, v___y_534_, v___y_535_);
if (lean_ptr_tag(v___x_542_) == 0)
{
lean_object* v_a_543_; lean_object* v_a_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v_a_543_ = lean_ctor_get(v___x_542_, 0);
lean_inc(v_a_543_);
v_a_544_ = lean_ctor_get(v___x_542_, 1);
lean_inc(v_a_544_);
lean_dec_ref_known(v___x_542_, 2);
v___x_545_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_546_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_532_, v___y_530_, v___x_545_, v_a_543_, v___y_534_, v_a_544_);
return v___x_546_;
}
else
{
lean_dec(v___y_532_);
lean_dec(v___y_530_);
return v___x_542_;
}
}
}
v___jp_547_:
{
lean_object* v___x_553_; lean_object* v_inputDirTk_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_553_ = lean_unsigned_to_nat(2u);
v_inputDirTk_554_ = l_Lean_Syntax_getArg(v_x_521_, v___x_553_);
v___x_555_ = lean_unsigned_to_nat(3u);
v___x_556_ = l_Lean_Syntax_getArg(v_x_521_, v___x_555_);
v___x_557_ = l_Lean_Syntax_isNone(v___x_556_);
if (v___x_557_ == 0)
{
uint8_t v___x_558_; 
lean_inc(v___x_556_);
v___x_558_ = l_Lean_Syntax_matchesNull(v___x_556_, v___y_549_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; lean_object* v___x_560_; 
lean_dec(v___x_556_);
lean_dec(v_inputDirTk_554_);
lean_dec(v_attributes_x3f_550_);
lean_dec(v___y_548_);
lean_dec(v_x_521_);
v___x_559_ = l_Lean_Fmt_Error_partialFormatter;
v___x_560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v___y_552_);
return v___x_560_;
}
else
{
lean_object* v_name_x3f_561_; lean_object* v___x_562_; uint8_t v___x_563_; 
v_name_x3f_561_ = l_Lean_Syntax_getArg(v___x_556_, v___x_528_);
lean_dec(v___x_556_);
v___x_562_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_561_);
v___x_563_ = l_Lean_Syntax_isOfKind(v_name_x3f_561_, v___x_562_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; lean_object* v___x_565_; 
lean_dec(v_name_x3f_561_);
lean_dec(v_inputDirTk_554_);
lean_dec(v_attributes_x3f_550_);
lean_dec(v___y_548_);
lean_dec(v_x_521_);
v___x_564_ = l_Lean_Fmt_Error_partialFormatter;
v___x_565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
lean_ctor_set(v___x_565_, 1, v___y_552_);
return v___x_565_;
}
else
{
lean_object* v___x_566_; 
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v_name_x3f_561_);
v___y_530_ = v_attributes_x3f_550_;
v___y_531_ = v_inputDirTk_554_;
v___y_532_ = v___y_548_;
v_name_x3f_533_ = v___x_566_;
v___y_534_ = v___y_551_;
v___y_535_ = v___y_552_;
goto v___jp_529_;
}
}
}
else
{
lean_object* v___x_567_; 
lean_dec(v___x_556_);
v___x_567_ = lean_box(0);
v___y_530_ = v_attributes_x3f_550_;
v___y_531_ = v_inputDirTk_554_;
v___y_532_ = v___y_548_;
v_name_x3f_533_ = v___x_567_;
v___y_534_ = v___y_551_;
v___y_535_ = v___y_552_;
goto v___jp_529_;
}
}
v___jp_568_:
{
lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_572_ = lean_unsigned_to_nat(1u);
v___x_573_ = l_Lean_Syntax_getArg(v_x_521_, v___x_572_);
v___x_574_ = l_Lean_Syntax_isNone(v___x_573_);
if (v___x_574_ == 0)
{
uint8_t v___x_575_; 
lean_inc(v___x_573_);
v___x_575_ = l_Lean_Syntax_matchesNull(v___x_573_, v___x_572_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; lean_object* v___x_577_; 
lean_dec(v___x_573_);
lean_dec(v_docComment_x3f_569_);
lean_dec(v_x_521_);
v___x_576_ = l_Lean_Fmt_Error_partialFormatter;
v___x_577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
lean_ctor_set(v___x_577_, 1, v___y_571_);
return v___x_577_;
}
else
{
lean_object* v_attributes_x3f_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v_attributes_x3f_578_ = l_Lean_Syntax_getArg(v___x_573_, v___x_528_);
lean_dec(v___x_573_);
v___x_579_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_578_);
v___x_580_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_578_, v___x_579_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; 
lean_dec(v_attributes_x3f_578_);
lean_dec(v_docComment_x3f_569_);
lean_dec(v_x_521_);
v___x_581_ = l_Lean_Fmt_Error_partialFormatter;
v___x_582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v___y_571_);
return v___x_582_;
}
else
{
lean_object* v___x_583_; 
v___x_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_583_, 0, v_attributes_x3f_578_);
v___y_548_ = v_docComment_x3f_569_;
v___y_549_ = v___x_572_;
v_attributes_x3f_550_ = v___x_583_;
v___y_551_ = v___y_570_;
v___y_552_ = v___y_571_;
goto v___jp_547_;
}
}
}
else
{
lean_object* v___x_584_; 
lean_dec(v___x_573_);
v___x_584_ = lean_box(0);
v___y_548_ = v_docComment_x3f_569_;
v___y_549_ = v___x_572_;
v_attributes_x3f_550_ = v___x_584_;
v___y_551_ = v___y_570_;
v___y_552_ = v___y_571_;
goto v___jp_547_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtInputDirCommand___boxed(lean_object* v_x_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lake_Formatters_fmtInputDirCommand(v_x_598_, v_a_599_, v_a_600_);
lean_dec_ref(v_a_599_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1(){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_608_ = l_Lean_Fmt_fmtAttribute;
v___x_609_ = ((lean_object*)(l_Lake_Formatters_fmtInputDirCommand___closed__1));
v___x_610_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___closed__1));
v___x_611_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtInputDirCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_608_, v___x_609_, v___x_610_, v___x_611_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___boxed(lean_object* v_a_614_){
_start:
{
lean_object* v_res_615_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1();
v_res_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_615_, 0, _res.v0);
}
return v_res_615_;
}
}
static lean_object* _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0(void){
_start:
{
uint8_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = 0;
v___x_617_ = lean_box(0);
v___x_618_ = l_Lean_SourceInfo_fromRef(v___x_617_, v___x_616_);
return v___x_618_;
}
}
static lean_object* _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6(void){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_Array_mkArray0___redArg();
return v___x_629_;
}
}
static lean_object* _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_630_ = lean_obj_once(&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6, &l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6_once, _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__6);
v___x_631_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5));
v___x_632_ = lean_obj_once(&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0, &l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0_once, _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0);
v___x_633_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v___x_631_);
lean_ctor_set(v___x_633_, 2, v___x_630_);
return v___x_633_;
}
}
static lean_object* _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8(void){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v___x_634_ = lean_obj_once(&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7, &l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7_once, _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__7);
v___x_635_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
v___x_636_ = lean_obj_once(&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0, &l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0_once, _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__0);
v___x_637_ = l_Lean_Syntax_node2(v___x_636_, v___x_635_, v___x_634_, v___x_634_);
return v___x_637_;
}
}
static lean_object* _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix(void){
_start:
{
lean_object* v___x_638_; 
v___x_638_ = lean_obj_once(&l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8, &l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8_once, _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__8);
return v___x_638_;
}
}
static lean_object* _init_l_Lake_Formatters_fmtPostUpdateDecl___closed__3(void){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_646_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix;
v___x_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPostUpdateDecl(lean_object* v_x_676_, lean_object* v_a_677_, lean_object* v_a_678_){
_start:
{
lean_object* v___x_679_; uint8_t v___x_680_; 
v___x_679_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__1));
lean_inc(v_x_676_);
v___x_680_ = l_Lean_Syntax_isOfKind(v_x_676_, v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; lean_object* v___x_682_; 
lean_dec(v_x_676_);
v___x_681_ = l_Lean_Fmt_Error_partialFormatter;
v___x_682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v_a_678_);
return v___x_682_;
}
else
{
lean_object* v___x_683_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v_whereDecls_x3f_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v_whereDecls_x3f_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v_binder_x3f_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v_attributes_x3f_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v_docComment_x3f_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_849_ = l_Lean_Syntax_getArg(v_x_676_, v___x_683_);
v___x_850_ = l_Lean_Syntax_isNone(v___x_849_);
if (v___x_850_ == 0)
{
lean_object* v___x_851_; uint8_t v___x_852_; 
v___x_851_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_849_);
v___x_852_ = l_Lean_Syntax_matchesNull(v___x_849_, v___x_851_);
if (v___x_852_ == 0)
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v___x_849_);
lean_dec(v_x_676_);
v___x_853_ = l_Lean_Fmt_Error_partialFormatter;
v___x_854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
lean_ctor_set(v___x_854_, 1, v_a_678_);
return v___x_854_;
}
else
{
lean_object* v_docComment_x3f_855_; lean_object* v___x_856_; uint8_t v___x_857_; 
v_docComment_x3f_855_ = l_Lean_Syntax_getArg(v___x_849_, v___x_683_);
lean_dec(v___x_849_);
v___x_856_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_855_);
v___x_857_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_855_, v___x_856_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; 
lean_dec(v_docComment_x3f_855_);
lean_dec(v_x_676_);
v___x_858_ = l_Lean_Fmt_Error_partialFormatter;
v___x_859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
lean_ctor_set(v___x_859_, 1, v_a_678_);
return v___x_859_;
}
else
{
lean_object* v___x_860_; 
v___x_860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_860_, 0, v_docComment_x3f_855_);
v_docComment_x3f_833_ = v___x_860_;
v___y_834_ = v_a_677_;
v___y_835_ = v_a_678_;
goto v___jp_832_;
}
}
}
else
{
lean_object* v___x_861_; 
lean_dec(v___x_849_);
v___x_861_ = lean_box(0);
v_docComment_x3f_833_ = v___x_861_;
v___y_834_ = v_a_677_;
v___y_835_ = v_a_678_;
goto v___jp_832_;
}
v___jp_684_:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_694_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
v___x_695_ = lean_obj_once(&l_Lake_Formatters_fmtPostUpdateDecl___closed__3, &l_Lake_Formatters_fmtPostUpdateDecl___closed__3_once, _init_l_Lake_Formatters_fmtPostUpdateDecl___closed__3);
lean_inc_n(v___y_692_, 3);
v___x_696_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_691_, v___y_692_, v___y_693_, v___x_694_, v___y_692_, v___y_692_, v___y_692_, v___y_687_, v___x_695_, v___y_689_, v___y_690_, v___y_685_);
if (lean_ptr_tag(v___x_696_) == 0)
{
lean_object* v_a_697_; lean_object* v_a_698_; lean_object* v___x_699_; 
v_a_697_ = lean_ctor_get(v___x_696_, 0);
lean_inc(v_a_697_);
v_a_698_ = lean_ctor_get(v___x_696_, 1);
lean_inc(v_a_698_);
lean_dec_ref_known(v___x_696_, 2);
v___x_699_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_688_, v___y_686_, v___x_694_, v_a_697_, v___y_690_, v_a_698_);
return v___x_699_;
}
else
{
lean_dec(v___y_688_);
lean_dec(v___y_686_);
return v___x_696_;
}
}
v___jp_700_:
{
lean_object* v___x_709_; 
v___x_709_ = lean_box(0);
if (!lean_is_scalar(v___y_705_))
{
lean_object* v_val_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
v_val_710_ = lean_ctor_get(v___y_705_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___y_705_);
if (v_isSharedCheck_717_ == 0)
{
v___x_712_ = v___y_705_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_val_710_);
lean_dec(v___y_705_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_val_710_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
v___y_685_ = v___y_708_;
v___y_686_ = v___y_701_;
v___y_687_ = v___y_702_;
v___y_688_ = v___y_703_;
v___y_689_ = v_whereDecls_x3f_706_;
v___y_690_ = v___y_707_;
v___y_691_ = v___y_704_;
v___y_692_ = v___x_709_;
v___y_693_ = v___x_715_;
goto v___jp_684_;
}
}
}
else
{
v___y_685_ = v___y_708_;
v___y_686_ = v___y_701_;
v___y_687_ = v___y_702_;
v___y_688_ = v___y_703_;
v___y_689_ = v_whereDecls_x3f_706_;
v___y_690_ = v___y_707_;
v___y_691_ = v___y_704_;
v___y_692_ = v___x_709_;
v___y_693_ = v___x_709_;
goto v___jp_684_;
}
}
v___jp_718_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_730_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
v___x_731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_731_, 0, v___y_724_);
v___x_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_732_, 0, v___y_728_);
lean_inc_n(v___y_719_, 2);
v___x_733_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_725_, v___y_719_, v___y_729_, v___x_730_, v___y_719_, v___y_719_, v___x_731_, v___y_727_, v___x_732_, v___y_722_, v___y_723_, v___y_726_);
if (lean_ptr_tag(v___x_733_) == 0)
{
lean_object* v_a_734_; lean_object* v_a_735_; lean_object* v___x_736_; 
v_a_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_a_734_);
v_a_735_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_a_735_);
lean_dec_ref_known(v___x_733_, 2);
v___x_736_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_721_, v___y_720_, v___x_730_, v_a_734_, v___y_723_, v_a_735_);
return v___x_736_;
}
else
{
lean_dec(v___y_721_);
lean_dec(v___y_720_);
return v___x_733_;
}
}
v___jp_737_:
{
lean_object* v___x_748_; 
v___x_748_ = lean_box(0);
if (!lean_is_scalar(v___y_742_))
{
lean_object* v_val_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_756_; 
v_val_749_ = lean_ctor_get(v___y_742_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___y_742_);
if (v_isSharedCheck_756_ == 0)
{
v___x_751_ = v___y_742_;
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_val_749_);
lean_dec(v___y_742_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_val_749_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
v___y_719_ = v___x_748_;
v___y_720_ = v___y_738_;
v___y_721_ = v___y_739_;
v___y_722_ = v_whereDecls_x3f_745_;
v___y_723_ = v___y_746_;
v___y_724_ = v___y_740_;
v___y_725_ = v___y_741_;
v___y_726_ = v___y_747_;
v___y_727_ = v___y_744_;
v___y_728_ = v___y_743_;
v___y_729_ = v___x_754_;
goto v___jp_718_;
}
}
}
else
{
v___y_719_ = v___x_748_;
v___y_720_ = v___y_738_;
v___y_721_ = v___y_739_;
v___y_722_ = v_whereDecls_x3f_745_;
v___y_723_ = v___y_746_;
v___y_724_ = v___y_740_;
v___y_725_ = v___y_741_;
v___y_726_ = v___y_747_;
v___y_727_ = v___y_744_;
v___y_728_ = v___y_743_;
v___y_729_ = v___x_748_;
goto v___jp_718_;
}
}
v___jp_757_:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_767_ = lean_unsigned_to_nat(4u);
v___x_768_ = l_Lean_Syntax_getArg(v_x_676_, v___x_767_);
lean_dec(v_x_676_);
v___x_769_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__5));
lean_inc(v___x_768_);
v___x_770_ = l_Lean_Syntax_isOfKind(v___x_768_, v___x_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_771_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__7));
lean_inc(v___x_768_);
v___x_772_ = l_Lean_Syntax_isOfKind(v___x_768_, v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; 
lean_dec(v___x_768_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_773_ = l_Lean_Fmt_Error_partialFormatter;
v___x_774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v___y_766_);
return v___x_774_;
}
else
{
lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_775_ = l_Lean_Syntax_getArg(v___x_768_, v___x_683_);
v___x_776_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__9));
lean_inc(v___x_775_);
v___x_777_ = l_Lean_Syntax_isOfKind(v___x_775_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec(v___x_775_);
lean_dec(v___x_768_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_778_ = l_Lean_Fmt_Error_partialFormatter;
v___x_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___y_766_);
return v___x_779_;
}
else
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = l_Lean_Syntax_getArg(v___x_768_, v___y_760_);
lean_dec(v___x_768_);
v___x_781_ = l_Lean_Syntax_isNone(v___x_780_);
if (v___x_781_ == 0)
{
uint8_t v___x_782_; 
lean_inc(v___x_780_);
v___x_782_ = l_Lean_Syntax_matchesNull(v___x_780_, v___y_760_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec(v___x_780_);
lean_dec(v___x_775_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_783_ = l_Lean_Fmt_Error_partialFormatter;
v___x_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v___y_766_);
return v___x_784_;
}
else
{
lean_object* v_whereDecls_x3f_785_; lean_object* v___x_786_; uint8_t v___x_787_; 
v_whereDecls_x3f_785_ = l_Lean_Syntax_getArg(v___x_780_, v___x_683_);
lean_dec(v___x_780_);
v___x_786_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_785_);
v___x_787_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_785_, v___x_786_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; 
lean_dec(v_whereDecls_x3f_785_);
lean_dec(v___x_775_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_788_ = l_Lean_Fmt_Error_partialFormatter;
v___x_789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v___y_766_);
return v___x_789_;
}
else
{
lean_object* v___x_790_; 
v___x_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_790_, 0, v_whereDecls_x3f_785_);
v___y_701_ = v___y_758_;
v___y_702_ = v___x_775_;
v___y_703_ = v___y_761_;
v___y_704_ = v___y_763_;
v___y_705_ = v_binder_x3f_764_;
v_whereDecls_x3f_706_ = v___x_790_;
v___y_707_ = v___y_765_;
v___y_708_ = v___y_766_;
goto v___jp_700_;
}
}
}
else
{
lean_object* v___x_791_; 
lean_dec(v___x_780_);
v___x_791_ = lean_box(0);
v___y_701_ = v___y_758_;
v___y_702_ = v___x_775_;
v___y_703_ = v___y_761_;
v___y_704_ = v___y_763_;
v___y_705_ = v_binder_x3f_764_;
v_whereDecls_x3f_706_ = v___x_791_;
v___y_707_ = v___y_765_;
v___y_708_ = v___y_766_;
goto v___jp_700_;
}
}
}
}
else
{
lean_object* v_terminationSuffix_792_; lean_object* v___x_793_; uint8_t v___x_794_; 
v_terminationSuffix_792_ = l_Lean_Syntax_getArg(v___x_768_, v___y_759_);
v___x_793_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_792_);
v___x_794_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_792_, v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; 
lean_dec(v_terminationSuffix_792_);
lean_dec(v___x_768_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_795_ = l_Lean_Fmt_Error_partialFormatter;
v___x_796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
lean_ctor_set(v___x_796_, 1, v___y_766_);
return v___x_796_;
}
else
{
lean_object* v_colonEqTk_797_; lean_object* v___x_798_; lean_object* v___x_799_; uint8_t v___x_800_; 
v_colonEqTk_797_ = l_Lean_Syntax_getArg(v___x_768_, v___x_683_);
v___x_798_ = l_Lean_Syntax_getArg(v___x_768_, v___y_760_);
v___x_799_ = l_Lean_Syntax_getArg(v___x_768_, v___y_762_);
lean_dec(v___x_768_);
v___x_800_ = l_Lean_Syntax_isNone(v___x_799_);
if (v___x_800_ == 0)
{
uint8_t v___x_801_; 
lean_inc(v___x_799_);
v___x_801_ = l_Lean_Syntax_matchesNull(v___x_799_, v___y_760_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v___x_799_);
lean_dec(v___x_798_);
lean_dec(v_colonEqTk_797_);
lean_dec(v_terminationSuffix_792_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_802_ = l_Lean_Fmt_Error_partialFormatter;
v___x_803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
lean_ctor_set(v___x_803_, 1, v___y_766_);
return v___x_803_;
}
else
{
lean_object* v_whereDecls_x3f_804_; lean_object* v___x_805_; uint8_t v___x_806_; 
v_whereDecls_x3f_804_ = l_Lean_Syntax_getArg(v___x_799_, v___x_683_);
lean_dec(v___x_799_);
v___x_805_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_804_);
v___x_806_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_804_, v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_whereDecls_x3f_804_);
lean_dec(v___x_798_);
lean_dec(v_colonEqTk_797_);
lean_dec(v_terminationSuffix_792_);
lean_dec(v_binder_x3f_764_);
lean_dec(v___y_763_);
lean_dec(v___y_761_);
lean_dec(v___y_758_);
v___x_807_ = l_Lean_Fmt_Error_partialFormatter;
v___x_808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
lean_ctor_set(v___x_808_, 1, v___y_766_);
return v___x_808_;
}
else
{
lean_object* v___x_809_; 
v___x_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_809_, 0, v_whereDecls_x3f_804_);
v___y_738_ = v___y_758_;
v___y_739_ = v___y_761_;
v___y_740_ = v_colonEqTk_797_;
v___y_741_ = v___y_763_;
v___y_742_ = v_binder_x3f_764_;
v___y_743_ = v_terminationSuffix_792_;
v___y_744_ = v___x_798_;
v_whereDecls_x3f_745_ = v___x_809_;
v___y_746_ = v___y_765_;
v___y_747_ = v___y_766_;
goto v___jp_737_;
}
}
}
else
{
lean_object* v___x_810_; 
lean_dec(v___x_799_);
v___x_810_ = lean_box(0);
v___y_738_ = v___y_758_;
v___y_739_ = v___y_761_;
v___y_740_ = v_colonEqTk_797_;
v___y_741_ = v___y_763_;
v___y_742_ = v_binder_x3f_764_;
v___y_743_ = v_terminationSuffix_792_;
v___y_744_ = v___x_798_;
v_whereDecls_x3f_745_ = v___x_810_;
v___y_746_ = v___y_765_;
v___y_747_ = v___y_766_;
goto v___jp_737_;
}
}
}
}
v___jp_811_:
{
lean_object* v___x_817_; lean_object* v_postUpdateTk_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_817_ = lean_unsigned_to_nat(2u);
v_postUpdateTk_818_ = l_Lean_Syntax_getArg(v_x_676_, v___x_817_);
v___x_819_ = lean_unsigned_to_nat(3u);
v___x_820_ = l_Lean_Syntax_getArg(v_x_676_, v___x_819_);
v___x_821_ = l_Lean_Syntax_isNone(v___x_820_);
if (v___x_821_ == 0)
{
uint8_t v___x_822_; 
lean_inc(v___x_820_);
v___x_822_ = l_Lean_Syntax_matchesNull(v___x_820_, v___y_812_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v___x_820_);
lean_dec(v_postUpdateTk_818_);
lean_dec(v_attributes_x3f_814_);
lean_dec(v___y_813_);
lean_dec(v_x_676_);
v___x_823_ = l_Lean_Fmt_Error_partialFormatter;
v___x_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___y_816_);
return v___x_824_;
}
else
{
lean_object* v_binder_x3f_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v_binder_x3f_825_ = l_Lean_Syntax_getArg(v___x_820_, v___x_683_);
lean_dec(v___x_820_);
v___x_826_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__13));
lean_inc(v_binder_x3f_825_);
v___x_827_ = l_Lean_Syntax_isOfKind(v_binder_x3f_825_, v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_829_; 
lean_dec(v_binder_x3f_825_);
lean_dec(v_postUpdateTk_818_);
lean_dec(v_attributes_x3f_814_);
lean_dec(v___y_813_);
lean_dec(v_x_676_);
v___x_828_ = l_Lean_Fmt_Error_partialFormatter;
v___x_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v___y_816_);
return v___x_829_;
}
else
{
lean_object* v___x_830_; 
v___x_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_830_, 0, v_binder_x3f_825_);
v___y_758_ = v_attributes_x3f_814_;
v___y_759_ = v___x_817_;
v___y_760_ = v___y_812_;
v___y_761_ = v___y_813_;
v___y_762_ = v___x_819_;
v___y_763_ = v_postUpdateTk_818_;
v_binder_x3f_764_ = v___x_830_;
v___y_765_ = v___y_815_;
v___y_766_ = v___y_816_;
goto v___jp_757_;
}
}
}
else
{
lean_object* v___x_831_; 
lean_dec(v___x_820_);
v___x_831_ = lean_box(0);
v___y_758_ = v_attributes_x3f_814_;
v___y_759_ = v___x_817_;
v___y_760_ = v___y_812_;
v___y_761_ = v___y_813_;
v___y_762_ = v___x_819_;
v___y_763_ = v_postUpdateTk_818_;
v_binder_x3f_764_ = v___x_831_;
v___y_765_ = v___y_815_;
v___y_766_ = v___y_816_;
goto v___jp_757_;
}
}
v___jp_832_:
{
lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_836_ = lean_unsigned_to_nat(1u);
v___x_837_ = l_Lean_Syntax_getArg(v_x_676_, v___x_836_);
v___x_838_ = l_Lean_Syntax_isNone(v___x_837_);
if (v___x_838_ == 0)
{
uint8_t v___x_839_; 
lean_inc(v___x_837_);
v___x_839_ = l_Lean_Syntax_matchesNull(v___x_837_, v___x_836_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_841_; 
lean_dec(v___x_837_);
lean_dec(v_docComment_x3f_833_);
lean_dec(v_x_676_);
v___x_840_ = l_Lean_Fmt_Error_partialFormatter;
v___x_841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
lean_ctor_set(v___x_841_, 1, v___y_835_);
return v___x_841_;
}
else
{
lean_object* v_attributes_x3f_842_; lean_object* v___x_843_; uint8_t v___x_844_; 
v_attributes_x3f_842_ = l_Lean_Syntax_getArg(v___x_837_, v___x_683_);
lean_dec(v___x_837_);
v___x_843_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_842_);
v___x_844_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_842_, v___x_843_);
if (v___x_844_ == 0)
{
lean_object* v___x_845_; lean_object* v___x_846_; 
lean_dec(v_attributes_x3f_842_);
lean_dec(v_docComment_x3f_833_);
lean_dec(v_x_676_);
v___x_845_ = l_Lean_Fmt_Error_partialFormatter;
v___x_846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
lean_ctor_set(v___x_846_, 1, v___y_835_);
return v___x_846_;
}
else
{
lean_object* v___x_847_; 
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v_attributes_x3f_842_);
v___y_812_ = v___x_836_;
v___y_813_ = v_docComment_x3f_833_;
v_attributes_x3f_814_ = v___x_847_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
goto v___jp_811_;
}
}
}
else
{
lean_object* v___x_848_; 
lean_dec(v___x_837_);
v___x_848_ = lean_box(0);
v___y_812_ = v___x_836_;
v___y_813_ = v_docComment_x3f_833_;
v_attributes_x3f_814_ = v___x_848_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
goto v___jp_811_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPostUpdateDecl___boxed(lean_object* v_x_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lake_Formatters_fmtPostUpdateDecl(v_x_862_, v_a_863_, v_a_864_);
lean_dec_ref(v_a_863_);
return v_res_865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1(){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_872_ = l_Lean_Fmt_fmtAttribute;
v___x_873_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__1));
v___x_874_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___closed__1));
v___x_875_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPostUpdateDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_872_, v___x_873_, v___x_874_, v___x_875_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___boxed(lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1();
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromPath(lean_object* v_x_885_, lean_object* v_a_886_, lean_object* v_a_887_){
_start:
{
lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_888_ = ((lean_object*)(l_Lake_Formatters_fmtFromPath___closed__1));
lean_inc(v_x_885_);
v___x_889_ = l_Lean_Syntax_isOfKind(v_x_885_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_x_885_);
v___x_890_ = l_Lean_Fmt_Error_partialFormatter;
v___x_891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
lean_ctor_set(v___x_891_, 1, v_a_887_);
return v___x_891_;
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v___x_894_; 
v___x_892_ = lean_unsigned_to_nat(0u);
v___x_893_ = l_Lean_Syntax_getArg(v_x_885_, v___x_892_);
v___x_894_ = l_Lean_Syntax_matchesNull(v___x_893_, v___x_892_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; lean_object* v___x_896_; 
lean_dec(v_x_885_);
v___x_895_ = l_Lean_Fmt_Error_partialFormatter;
v___x_896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_895_);
lean_ctor_set(v___x_896_, 1, v_a_887_);
return v___x_896_;
}
else
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_897_ = lean_unsigned_to_nat(1u);
v___x_898_ = l_Lean_Syntax_getArg(v_x_885_, v___x_897_);
lean_dec(v_x_885_);
v___x_899_ = l_Lean_Fmt_fmt(v___x_898_, v_a_886_, v_a_887_);
return v___x_899_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromPath___boxed(lean_object* v_x_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_Lake_Formatters_fmtFromPath(v_x_900_, v_a_901_, v_a_902_);
lean_dec_ref(v_a_901_);
return v_res_903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1(){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_910_ = l_Lean_Fmt_fmtAttribute;
v___x_911_ = ((lean_object*)(l_Lake_Formatters_fmtFromPath___closed__1));
v___x_912_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___closed__1));
v___x_913_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFromPath___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_910_, v___x_911_, v___x_912_, v___x_913_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___boxed(lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1();
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromGit(lean_object* v_x_923_, lean_object* v_a_924_, lean_object* v_a_925_){
_start:
{
lean_object* v___x_926_; uint8_t v___x_927_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; 
v___x_926_ = ((lean_object*)(l_Lake_Formatters_fmtFromGit___closed__1));
lean_inc(v_x_923_);
v___x_927_ = l_Lean_Syntax_isOfKind(v_x_923_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_987_; lean_object* v___x_988_; 
lean_dec(v_x_923_);
v___x_987_ = l_Lean_Fmt_Error_partialFormatter;
v___x_988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
lean_ctor_set(v___x_988_, 1, v_a_925_);
return v___x_988_;
}
else
{
lean_object* v___x_989_; lean_object* v_gitTk_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v_slashTk_x3f_996_; lean_object* v_subDir_x3f_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___x_1020_; lean_object* v_atTk_x3f_1022_; lean_object* v_rev_x3f_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v___x_989_ = lean_unsigned_to_nat(0u);
v_gitTk_990_ = l_Lean_Syntax_getArg(v_x_923_, v___x_989_);
v___x_991_ = lean_unsigned_to_nat(1u);
v___x_992_ = l_Lean_Syntax_getArg(v_x_923_, v___x_991_);
v___x_1020_ = lean_unsigned_to_nat(2u);
v___x_1037_ = l_Lean_Syntax_getArg(v_x_923_, v___x_1020_);
v___x_1038_ = l_Lean_Syntax_isNone(v___x_1037_);
if (v___x_1038_ == 0)
{
uint8_t v___x_1039_; 
lean_inc(v___x_1037_);
v___x_1039_ = l_Lean_Syntax_matchesNull(v___x_1037_, v___x_1020_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
lean_dec(v___x_1037_);
lean_dec(v___x_992_);
lean_dec(v_gitTk_990_);
lean_dec(v_x_923_);
v___x_1040_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1040_);
lean_ctor_set(v___x_1041_, 1, v_a_925_);
return v___x_1041_;
}
else
{
lean_object* v_atTk_x3f_1042_; lean_object* v_rev_x3f_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v_atTk_x3f_1042_ = l_Lean_Syntax_getArg(v___x_1037_, v___x_989_);
v_rev_x3f_1043_ = l_Lean_Syntax_getArg(v___x_1037_, v___x_991_);
lean_dec(v___x_1037_);
v___x_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1044_, 0, v_atTk_x3f_1042_);
v___x_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1045_, 0, v_rev_x3f_1043_);
v_atTk_x3f_1022_ = v___x_1044_;
v_rev_x3f_1023_ = v___x_1045_;
v___y_1024_ = v_a_924_;
v___y_1025_ = v_a_925_;
goto v___jp_1021_;
}
}
else
{
lean_object* v___x_1046_; 
lean_dec(v___x_1037_);
v___x_1046_ = lean_box(0);
v_atTk_x3f_1022_ = v___x_1046_;
v_rev_x3f_1023_ = v___x_1046_;
v___y_1024_ = v_a_924_;
v___y_1025_ = v_a_925_;
goto v___jp_1021_;
}
v___jp_993_:
{
lean_object* v___x_1000_; 
v___x_1000_ = l_Lean_Fmt_fmt(v_gitTk_990_, v___y_998_, v___y_999_);
if (lean_ptr_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; lean_object* v_a_1002_; lean_object* v___x_1003_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1001_);
v_a_1002_ = lean_ctor_get(v___x_1000_, 1);
lean_inc(v_a_1002_);
lean_dec_ref_known(v___x_1000_, 2);
v___x_1003_ = l_Lean_Fmt_fmt(v___x_992_, v___y_998_, v_a_1002_);
if (lean_ptr_tag(v___x_1003_) == 0)
{
lean_object* v_a_1004_; lean_object* v_a_1005_; lean_object* v___x_1006_; 
v_a_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_a_1004_);
v_a_1005_ = lean_ctor_get(v___x_1003_, 1);
lean_inc(v_a_1005_);
lean_dec_ref_known(v___x_1003_, 2);
v___x_1006_ = l_Lean_Fmt_fmt_x3f(v___y_995_, v___y_998_, v_a_1005_);
if (lean_ptr_tag(v___x_1006_) == 0)
{
if (!lean_is_scalar(v___y_994_))
{
lean_object* v_a_1010_; lean_object* v_a_1011_; lean_object* v_val_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
v_a_1010_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_a_1010_);
v_a_1011_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1006_, 2);
v_val_1012_ = lean_ctor_get(v___y_994_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___y_994_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___y_994_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_val_1012_);
lean_dec(v___y_994_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_val_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
v___y_962_ = v_slashTk_x3f_996_;
v___y_963_ = v_a_1004_;
v___y_964_ = v_a_1010_;
v___y_965_ = v_a_1001_;
v___y_966_ = v_subDir_x3f_997_;
v___y_967_ = v_a_1011_;
v___y_968_ = v___y_998_;
v___y_969_ = v___x_1017_;
goto v___jp_961_;
}
}
}
else
{
lean_object* v_a_1007_; lean_object* v_a_1008_; lean_object* v___x_1009_; 
v_a_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_a_1007_);
v_a_1008_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_1006_, 2);
v___x_1009_ = lean_box(0);
v___y_962_ = v_slashTk_x3f_996_;
v___y_963_ = v_a_1004_;
v___y_964_ = v_a_1007_;
v___y_965_ = v_a_1001_;
v___y_966_ = v_subDir_x3f_997_;
v___y_967_ = v_a_1008_;
v___y_968_ = v___y_998_;
v___y_969_ = v___x_1009_;
goto v___jp_961_;
}
}
else
{
lean_dec(v_a_1004_);
lean_dec(v_a_1001_);
lean_dec(v_subDir_x3f_997_);
lean_dec(v_slashTk_x3f_996_);
lean_dec(v___y_994_);
return v___x_1006_;
}
}
else
{
lean_dec(v_a_1001_);
lean_dec(v_subDir_x3f_997_);
lean_dec(v_slashTk_x3f_996_);
lean_dec(v___y_995_);
lean_dec(v___y_994_);
return v___x_1003_;
}
}
else
{
lean_dec(v_subDir_x3f_997_);
lean_dec(v_slashTk_x3f_996_);
lean_dec(v___y_995_);
lean_dec(v___y_994_);
lean_dec(v___x_992_);
return v___x_1000_;
}
}
v___jp_1021_:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1026_ = lean_unsigned_to_nat(3u);
v___x_1027_ = l_Lean_Syntax_getArg(v_x_923_, v___x_1026_);
lean_dec(v_x_923_);
v___x_1028_ = l_Lean_Syntax_isNone(v___x_1027_);
if (v___x_1028_ == 0)
{
uint8_t v___x_1029_; 
lean_inc(v___x_1027_);
v___x_1029_ = l_Lean_Syntax_matchesNull(v___x_1027_, v___x_1020_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
lean_dec(v___x_1027_);
lean_dec(v_rev_x3f_1023_);
lean_dec(v_atTk_x3f_1022_);
lean_dec(v___x_992_);
lean_dec(v_gitTk_990_);
v___x_1030_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
lean_ctor_set(v___x_1031_, 1, v___y_1025_);
return v___x_1031_;
}
else
{
lean_object* v_slashTk_x3f_1032_; lean_object* v_subDir_x3f_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v_slashTk_x3f_1032_ = l_Lean_Syntax_getArg(v___x_1027_, v___x_989_);
v_subDir_x3f_1033_ = l_Lean_Syntax_getArg(v___x_1027_, v___x_991_);
lean_dec(v___x_1027_);
v___x_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1034_, 0, v_slashTk_x3f_1032_);
v___x_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1035_, 0, v_subDir_x3f_1033_);
v___y_994_ = v_rev_x3f_1023_;
v___y_995_ = v_atTk_x3f_1022_;
v_slashTk_x3f_996_ = v___x_1034_;
v_subDir_x3f_997_ = v___x_1035_;
v___y_998_ = v___y_1024_;
v___y_999_ = v___y_1025_;
goto v___jp_993_;
}
}
else
{
lean_object* v___x_1036_; 
lean_dec(v___x_1027_);
v___x_1036_ = lean_box(0);
v___y_994_ = v_rev_x3f_1023_;
v___y_995_ = v_atTk_x3f_1022_;
v_slashTk_x3f_996_ = v___x_1036_;
v_subDir_x3f_997_ = v___x_1036_;
v___y_998_ = v___y_1024_;
v___y_999_ = v___y_1025_;
goto v___jp_993_;
}
}
}
v___jp_928_:
{
lean_object* v___x_937_; 
v___x_937_ = l_Lean_Fmt_fmt_x3f(v___y_936_, v___y_934_, v___y_929_);
if (lean_ptr_tag(v___x_937_) == 0)
{
lean_object* v_a_938_; lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_960_; 
v_a_938_ = lean_ctor_get(v___x_937_, 0);
v_a_939_ = lean_ctor_get(v___x_937_, 1);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_937_);
if (v_isSharedCheck_960_ == 0)
{
v___x_941_ = v___x_937_;
v_isShared_942_ = v_isSharedCheck_960_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_inc(v_a_938_);
lean_dec(v___x_937_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_960_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; uint8_t v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; lean_object* v___x_956_; lean_object* v___x_958_; 
v___x_943_ = lean_unsigned_to_nat(3u);
v___x_944_ = lean_mk_empty_array_with_capacity(v___x_943_);
lean_inc_ref(v___x_944_);
v___x_945_ = lean_array_push(v___x_944_, v___y_930_);
v___x_946_ = lean_array_push(v___x_945_, v___y_932_);
v___x_947_ = lean_array_push(v___x_946_, v___y_933_);
v___x_948_ = 0;
v___x_949_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_949_, 0, v___x_927_);
lean_ctor_set_uint8(v___x_949_, 1, v___x_948_);
lean_ctor_set_uint8(v___x_949_, 2, v___x_927_);
lean_ctor_set_uint8(v___x_949_, 3, v___x_927_);
v___x_950_ = l_Lean_Fmt_Layouts_infixOperator(v___x_947_, v___x_949_);
v___x_951_ = lean_array_push(v___x_944_, v___x_950_);
v___x_952_ = lean_array_push(v___x_951_, v___y_935_);
v___x_953_ = lean_array_push(v___x_952_, v_a_938_);
v___x_954_ = l_Lean_Fmt_Layouts_infixOperator(v___x_953_, v___x_949_);
lean_dec_ref_known(v___x_949_, 0);
v___x_955_ = 0;
v___x_956_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v___y_931_, v___x_954_, v___x_955_);
if (v_isShared_942_ == 0)
{
lean_ctor_set(v___x_941_, 0, v___x_956_);
v___x_958_ = v___x_941_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_956_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v_a_939_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
else
{
lean_dec_ref(v___y_935_);
lean_dec_ref(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec_ref(v___y_930_);
return v___x_937_;
}
}
v___jp_961_:
{
lean_object* v___x_970_; 
v___x_970_ = l_Lean_Fmt_fmt_x3f(v___y_969_, v___y_968_, v___y_967_);
if (lean_ptr_tag(v___x_970_) == 0)
{
lean_object* v_a_971_; lean_object* v_a_972_; lean_object* v___x_973_; 
v_a_971_ = lean_ctor_get(v___x_970_, 0);
lean_inc(v_a_971_);
v_a_972_ = lean_ctor_get(v___x_970_, 1);
lean_inc(v_a_972_);
lean_dec_ref_known(v___x_970_, 2);
v___x_973_ = l_Lean_Fmt_fmt_x3f(v___y_962_, v___y_968_, v_a_972_);
if (lean_ptr_tag(v___x_973_) == 0)
{
if (!lean_is_scalar(v___y_966_))
{
lean_object* v_a_977_; lean_object* v_a_978_; lean_object* v_val_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
v_a_977_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_977_);
v_a_978_ = lean_ctor_get(v___x_973_, 1);
lean_inc(v_a_978_);
lean_dec_ref_known(v___x_973_, 2);
v_val_979_ = lean_ctor_get(v___y_966_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___y_966_);
if (v_isSharedCheck_986_ == 0)
{
v___x_981_ = v___y_966_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_val_979_);
lean_dec(v___y_966_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_val_979_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
v___y_929_ = v_a_978_;
v___y_930_ = v___y_963_;
v___y_931_ = v___y_965_;
v___y_932_ = v___y_964_;
v___y_933_ = v_a_971_;
v___y_934_ = v___y_968_;
v___y_935_ = v_a_977_;
v___y_936_ = v___x_984_;
goto v___jp_928_;
}
}
}
else
{
lean_object* v_a_974_; lean_object* v_a_975_; lean_object* v___x_976_; 
v_a_974_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_974_);
v_a_975_ = lean_ctor_get(v___x_973_, 1);
lean_inc(v_a_975_);
lean_dec_ref_known(v___x_973_, 2);
v___x_976_ = lean_box(0);
v___y_929_ = v_a_975_;
v___y_930_ = v___y_963_;
v___y_931_ = v___y_965_;
v___y_932_ = v___y_964_;
v___y_933_ = v_a_971_;
v___y_934_ = v___y_968_;
v___y_935_ = v_a_974_;
v___y_936_ = v___x_976_;
goto v___jp_928_;
}
}
else
{
lean_dec(v_a_971_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec_ref(v___y_963_);
return v___x_973_;
}
}
else
{
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
return v___x_970_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromGit___boxed(lean_object* v_x_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_Lake_Formatters_fmtFromGit(v_x_1047_, v_a_1048_, v_a_1049_);
lean_dec_ref(v_a_1048_);
return v_res_1050_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1(){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1057_ = l_Lean_Fmt_fmtAttribute;
v___x_1058_ = ((lean_object*)(l_Lake_Formatters_fmtFromGit___closed__1));
v___x_1059_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___closed__1));
v___x_1060_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFromGit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1057_, v___x_1058_, v___x_1059_, v___x_1060_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___boxed(lean_object* v_a_1063_){
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1();
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromSource(lean_object* v_x_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v___x_1073_; uint8_t v___x_1074_; 
v___x_1073_ = ((lean_object*)(l_Lake_Formatters_fmtFromSource___closed__1));
lean_inc(v_x_1070_);
v___x_1074_ = l_Lean_Syntax_isOfKind(v_x_1070_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
lean_dec(v_x_1070_);
v___x_1075_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
lean_ctor_set(v___x_1076_, 1, v_a_1072_);
return v___x_1076_;
}
else
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1077_ = lean_unsigned_to_nat(0u);
v___x_1078_ = l_Lean_Syntax_getArg(v_x_1070_, v___x_1077_);
lean_dec(v_x_1070_);
v___x_1079_ = ((lean_object*)(l_Lake_Formatters_fmtFromGit___closed__1));
lean_inc(v___x_1078_);
v___x_1080_ = l_Lean_Syntax_isOfKind(v___x_1078_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1081_ = ((lean_object*)(l_Lake_Formatters_fmtFromPath___closed__1));
lean_inc(v___x_1078_);
v___x_1082_ = l_Lean_Syntax_isOfKind(v___x_1078_, v___x_1081_);
if (v___x_1082_ == 0)
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
lean_dec(v___x_1078_);
v___x_1083_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1083_);
lean_ctor_set(v___x_1084_, 1, v_a_1072_);
return v___x_1084_;
}
else
{
lean_object* v___x_1085_; 
v___x_1085_ = l_Lean_Fmt_fmt(v___x_1078_, v_a_1071_, v_a_1072_);
return v___x_1085_;
}
}
else
{
lean_object* v___x_1086_; 
v___x_1086_ = l_Lean_Fmt_fmt(v___x_1078_, v_a_1071_, v_a_1072_);
return v___x_1086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromSource___boxed(lean_object* v_x_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lake_Formatters_fmtFromSource(v_x_1087_, v_a_1088_, v_a_1089_);
lean_dec_ref(v_a_1088_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1(){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1097_ = l_Lean_Fmt_fmtAttribute;
v___x_1098_ = ((lean_object*)(l_Lake_Formatters_fmtFromSource___closed__1));
v___x_1099_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___closed__1));
v___x_1100_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFromSource___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1097_, v___x_1098_, v___x_1099_, v___x_1100_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___boxed(lean_object* v_a_1103_){
_start:
{
lean_object* v_res_1104_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1();
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromClause(lean_object* v_x_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lake_Formatters_fmtFromClause___closed__1));
lean_inc(v_x_1110_);
v___x_1114_ = l_Lean_Syntax_isOfKind(v_x_1110_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
lean_dec(v_x_1110_);
v___x_1115_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
lean_ctor_set(v___x_1116_, 1, v_a_1112_);
return v___x_1116_;
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; 
v___x_1117_ = lean_unsigned_to_nat(1u);
v___x_1118_ = l_Lean_Syntax_getArg(v_x_1110_, v___x_1117_);
v___x_1119_ = ((lean_object*)(l_Lake_Formatters_fmtFromSource___closed__1));
lean_inc(v___x_1118_);
v___x_1120_ = l_Lean_Syntax_isOfKind(v___x_1118_, v___x_1119_);
if (v___x_1120_ == 0)
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
lean_dec(v___x_1118_);
lean_dec(v_x_1110_);
v___x_1121_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
lean_ctor_set(v___x_1122_, 1, v_a_1112_);
return v___x_1122_;
}
else
{
lean_object* v___x_1123_; lean_object* v_fromTk_1124_; lean_object* v___x_1125_; 
v___x_1123_ = lean_unsigned_to_nat(0u);
v_fromTk_1124_ = l_Lean_Syntax_getArg(v_x_1110_, v___x_1123_);
lean_dec(v_x_1110_);
v___x_1125_ = l_Lean_Fmt_fmt(v_fromTk_1124_, v_a_1111_, v_a_1112_);
if (lean_ptr_tag(v___x_1125_) == 0)
{
lean_object* v_a_1126_; lean_object* v_a_1127_; lean_object* v___x_1128_; 
v_a_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_a_1126_);
v_a_1127_ = lean_ctor_get(v___x_1125_, 1);
lean_inc(v_a_1127_);
lean_dec_ref_known(v___x_1125_, 2);
v___x_1128_ = l_Lean_Fmt_fmt(v___x_1118_, v_a_1111_, v_a_1127_);
if (lean_ptr_tag(v___x_1128_) == 0)
{
lean_object* v_a_1129_; lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1139_; 
v_a_1129_ = lean_ctor_get(v___x_1128_, 0);
v_a_1130_ = lean_ctor_get(v___x_1128_, 1);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1132_ = v___x_1128_;
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_inc(v_a_1129_);
lean_dec(v___x_1128_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
uint8_t v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1137_; 
v___x_1134_ = 1;
v___x_1135_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_1126_, v_a_1129_, v___x_1134_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1135_);
v___x_1137_ = v___x_1132_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_a_1130_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
}
else
{
lean_dec(v_a_1126_);
return v___x_1128_;
}
}
else
{
lean_dec(v___x_1118_);
return v___x_1125_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFromClause___boxed(lean_object* v_x_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l_Lake_Formatters_fmtFromClause(v_x_1140_, v_a_1141_, v_a_1142_);
lean_dec_ref(v_a_1141_);
return v_res_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1(){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1150_ = l_Lean_Fmt_fmtAttribute;
v___x_1151_ = ((lean_object*)(l_Lake_Formatters_fmtFromClause___closed__1));
v___x_1152_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___closed__1));
v___x_1153_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFromClause___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1150_, v___x_1151_, v___x_1152_, v___x_1153_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___boxed(lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1();
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithClause(lean_object* v_x_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1166_ = ((lean_object*)(l_Lake_Formatters_fmtWithClause___closed__1));
lean_inc(v_x_1163_);
v___x_1167_ = l_Lean_Syntax_isOfKind(v_x_1163_, v___x_1166_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec(v_x_1163_);
v___x_1168_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v_a_1165_);
return v___x_1169_;
}
else
{
lean_object* v___x_1170_; lean_object* v_withTk_1171_; lean_object* v___x_1172_; 
v___x_1170_ = lean_unsigned_to_nat(0u);
v_withTk_1171_ = l_Lean_Syntax_getArg(v_x_1163_, v___x_1170_);
v___x_1172_ = l_Lean_Fmt_fmt(v_withTk_1171_, v_a_1164_, v_a_1165_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; lean_object* v_a_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_a_1173_);
v_a_1174_ = lean_ctor_get(v___x_1172_, 1);
lean_inc(v_a_1174_);
lean_dec_ref_known(v___x_1172_, 2);
v___x_1175_ = lean_unsigned_to_nat(1u);
v___x_1176_ = l_Lean_Syntax_getArg(v_x_1163_, v___x_1175_);
lean_dec(v_x_1163_);
v___x_1177_ = l_Lean_Fmt_fmt(v___x_1176_, v_a_1164_, v_a_1174_);
if (lean_ptr_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v_a_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1188_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
v_a_1179_ = lean_ctor_get(v___x_1177_, 1);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1181_ = v___x_1177_;
v_isShared_1182_ = v_isSharedCheck_1188_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_a_1179_);
lean_inc(v_a_1178_);
lean_dec(v___x_1177_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1188_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
uint8_t v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1186_; 
v___x_1183_ = 1;
v___x_1184_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_1173_, v_a_1178_, v___x_1183_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v___x_1184_);
v___x_1186_ = v___x_1181_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_a_1179_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
else
{
lean_dec(v_a_1173_);
return v___x_1177_;
}
}
else
{
lean_dec(v_x_1163_);
return v___x_1172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithClause___boxed(lean_object* v_x_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lake_Formatters_fmtWithClause(v_x_1189_, v_a_1190_, v_a_1191_);
lean_dec_ref(v_a_1190_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1(){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1199_ = l_Lean_Fmt_fmtAttribute;
v___x_1200_ = ((lean_object*)(l_Lake_Formatters_fmtWithClause___closed__1));
v___x_1201_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___closed__1));
v___x_1202_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtWithClause___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1199_, v___x_1200_, v___x_1201_, v___x_1202_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___boxed(lean_object* v_a_1205_){
_start:
{
lean_object* v_res_1206_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1();
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDepName(lean_object* v_x_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v___x_1218_; uint8_t v___x_1219_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v_scope_x3f_1251_; lean_object* v_slashTk_x3f_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; 
v___x_1218_ = ((lean_object*)(l_Lake_Formatters_fmtDepName___closed__1));
lean_inc(v_x_1215_);
v___x_1219_ = l_Lean_Syntax_isOfKind(v_x_1215_, v___x_1218_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
lean_dec(v_x_1215_);
v___x_1270_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v_a_1217_);
return v___x_1271_;
}
else
{
lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v___x_1272_ = lean_unsigned_to_nat(0u);
v___x_1273_ = l_Lean_Syntax_getArg(v_x_1215_, v___x_1272_);
v___x_1274_ = l_Lean_Syntax_isNone(v___x_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1273_);
v___x_1276_ = l_Lean_Syntax_matchesNull(v___x_1273_, v___x_1275_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
lean_dec(v___x_1273_);
lean_dec(v_x_1215_);
v___x_1277_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1277_);
lean_ctor_set(v___x_1278_, 1, v_a_1217_);
return v___x_1278_;
}
else
{
lean_object* v_scope_x3f_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v_scope_x3f_1279_ = l_Lean_Syntax_getArg(v___x_1273_, v___x_1272_);
v___x_1280_ = ((lean_object*)(l_Lake_Formatters_fmtDepName___closed__3));
lean_inc(v_scope_x3f_1279_);
v___x_1281_ = l_Lean_Syntax_isOfKind(v_scope_x3f_1279_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
lean_dec(v_scope_x3f_1279_);
lean_dec(v___x_1273_);
lean_dec(v_x_1215_);
v___x_1282_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v_a_1217_);
return v___x_1283_;
}
else
{
lean_object* v___x_1284_; lean_object* v_slashTk_x3f_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1284_ = lean_unsigned_to_nat(1u);
v_slashTk_x3f_1285_ = l_Lean_Syntax_getArg(v___x_1273_, v___x_1284_);
lean_dec(v___x_1273_);
v___x_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1286_, 0, v_scope_x3f_1279_);
v___x_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_slashTk_x3f_1285_);
v_scope_x3f_1251_ = v___x_1286_;
v_slashTk_x3f_1252_ = v___x_1287_;
v___y_1253_ = v_a_1216_;
v___y_1254_ = v_a_1217_;
goto v___jp_1250_;
}
}
}
else
{
lean_object* v___x_1288_; 
lean_dec(v___x_1273_);
v___x_1288_ = lean_box(0);
v_scope_x3f_1251_ = v___x_1288_;
v_slashTk_x3f_1252_ = v___x_1288_;
v___y_1253_ = v_a_1216_;
v___y_1254_ = v_a_1217_;
goto v___jp_1250_;
}
}
v___jp_1220_:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Fmt_fmt_x3f(v___y_1225_, v___y_1224_, v___y_1222_);
if (lean_ptr_tag(v___x_1226_) == 0)
{
lean_object* v_a_1227_; lean_object* v_a_1228_; lean_object* v___x_1229_; 
v_a_1227_ = lean_ctor_get(v___x_1226_, 0);
lean_inc(v_a_1227_);
v_a_1228_ = lean_ctor_get(v___x_1226_, 1);
lean_inc(v_a_1228_);
lean_dec_ref_known(v___x_1226_, 2);
v___x_1229_ = l_Lean_Fmt_fmt_x3f(v___y_1221_, v___y_1224_, v_a_1228_);
if (lean_ptr_tag(v___x_1229_) == 0)
{
lean_object* v_a_1230_; lean_object* v_a_1231_; lean_object* v___x_1232_; 
v_a_1230_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_a_1230_);
v_a_1231_ = lean_ctor_get(v___x_1229_, 1);
lean_inc(v_a_1231_);
lean_dec_ref_known(v___x_1229_, 2);
v___x_1232_ = l_Lean_Fmt_fmt(v___y_1223_, v___y_1224_, v_a_1231_);
if (lean_ptr_tag(v___x_1232_) == 0)
{
lean_object* v_a_1233_; lean_object* v_a_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1249_; 
v_a_1233_ = lean_ctor_get(v___x_1232_, 0);
v_a_1234_ = lean_ctor_get(v___x_1232_, 1);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1236_ = v___x_1232_;
v_isShared_1237_ = v_isSharedCheck_1249_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_a_1234_);
lean_inc(v_a_1233_);
lean_dec(v___x_1232_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1249_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1247_; 
v___x_1238_ = lean_unsigned_to_nat(3u);
v___x_1239_ = lean_mk_empty_array_with_capacity(v___x_1238_);
v___x_1240_ = lean_array_push(v___x_1239_, v_a_1227_);
v___x_1241_ = lean_array_push(v___x_1240_, v_a_1230_);
v___x_1242_ = lean_array_push(v___x_1241_, v_a_1233_);
v___x_1243_ = 0;
v___x_1244_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1244_, 0, v___x_1219_);
lean_ctor_set_uint8(v___x_1244_, 1, v___x_1243_);
lean_ctor_set_uint8(v___x_1244_, 2, v___x_1219_);
lean_ctor_set_uint8(v___x_1244_, 3, v___x_1219_);
v___x_1245_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1242_, v___x_1244_);
lean_dec_ref_known(v___x_1244_, 0);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 0, v___x_1245_);
v___x_1247_ = v___x_1236_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1245_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_a_1234_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
else
{
lean_dec(v_a_1230_);
lean_dec(v_a_1227_);
return v___x_1232_;
}
}
else
{
lean_dec(v_a_1227_);
lean_dec(v___y_1223_);
return v___x_1229_;
}
}
else
{
lean_dec(v___y_1223_);
lean_dec(v___y_1221_);
return v___x_1226_;
}
}
v___jp_1250_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; 
v___x_1255_ = lean_unsigned_to_nat(1u);
v___x_1256_ = l_Lean_Syntax_getArg(v_x_1215_, v___x_1255_);
lean_dec(v_x_1215_);
v___x_1257_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v___x_1256_);
v___x_1258_ = l_Lean_Syntax_isOfKind(v___x_1256_, v___x_1257_);
if (v___x_1258_ == 0)
{
lean_object* v___x_1259_; lean_object* v___x_1260_; 
lean_dec(v___x_1256_);
lean_dec(v_slashTk_x3f_1252_);
lean_dec(v_scope_x3f_1251_);
v___x_1259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
lean_ctor_set(v___x_1260_, 1, v___y_1254_);
return v___x_1260_;
}
else
{
if (!lean_is_scalar(v_scope_x3f_1251_))
{
lean_object* v_val_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1269_; 
v_val_1262_ = lean_ctor_get(v_scope_x3f_1251_, 0);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_scope_x3f_1251_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1264_ = v_scope_x3f_1251_;
v_isShared_1265_ = v_isSharedCheck_1269_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_val_1262_);
lean_dec(v_scope_x3f_1251_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1269_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1267_; 
if (v_isShared_1265_ == 0)
{
v___x_1267_ = v___x_1264_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_val_1262_);
v___x_1267_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
v___y_1221_ = v_slashTk_x3f_1252_;
v___y_1222_ = v___y_1254_;
v___y_1223_ = v___x_1256_;
v___y_1224_ = v___y_1253_;
v___y_1225_ = v___x_1267_;
goto v___jp_1220_;
}
}
}
else
{
lean_object* v___x_1261_; 
v___x_1261_ = lean_box(0);
v___y_1221_ = v_slashTk_x3f_1252_;
v___y_1222_ = v___y_1254_;
v___y_1223_ = v___x_1256_;
v___y_1224_ = v___y_1253_;
v___y_1225_ = v___x_1261_;
goto v___jp_1220_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDepName___boxed(lean_object* v_x_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l_Lake_Formatters_fmtDepName(v_x_1289_, v_a_1290_, v_a_1291_);
lean_dec_ref(v_a_1290_);
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1(){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1299_ = l_Lean_Fmt_fmtAttribute;
v___x_1300_ = ((lean_object*)(l_Lake_Formatters_fmtDepName___closed__1));
v___x_1301_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___closed__1));
v___x_1302_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtDepName___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1299_, v___x_1300_, v___x_1301_, v___x_1302_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___boxed(lean_object* v_a_1305_){
_start:
{
lean_object* v_res_1306_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1();
v_res_1306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1306_, 0, _res.v0);
}
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerSpec(lean_object* v_x_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v_gitTk_x3f_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___x_1336_; uint8_t v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lake_Formatters_fmtVerSpec___closed__1));
lean_inc(v_x_1312_);
v___x_1337_ = l_Lean_Syntax_isOfKind(v_x_1312_, v___x_1336_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
lean_dec(v_x_1312_);
v___x_1338_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v_a_1314_);
return v___x_1339_;
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = l_Lean_Syntax_getArg(v_x_1312_, v___x_1340_);
v___x_1342_ = l_Lean_Syntax_isNone(v___x_1341_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1341_);
v___x_1344_ = l_Lean_Syntax_matchesNull(v___x_1341_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
lean_dec(v___x_1341_);
lean_dec(v_x_1312_);
v___x_1345_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
lean_ctor_set(v___x_1346_, 1, v_a_1314_);
return v___x_1346_;
}
else
{
lean_object* v_gitTk_x3f_1347_; lean_object* v___x_1348_; 
v_gitTk_x3f_1347_ = l_Lean_Syntax_getArg(v___x_1341_, v___x_1340_);
lean_dec(v___x_1341_);
v___x_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1348_, 0, v_gitTk_x3f_1347_);
v_gitTk_x3f_1316_ = v___x_1348_;
v___y_1317_ = v_a_1313_;
v___y_1318_ = v_a_1314_;
goto v___jp_1315_;
}
}
else
{
lean_object* v___x_1349_; 
lean_dec(v___x_1341_);
v___x_1349_ = lean_box(0);
v_gitTk_x3f_1316_ = v___x_1349_;
v___y_1317_ = v_a_1313_;
v___y_1318_ = v_a_1314_;
goto v___jp_1315_;
}
}
v___jp_1315_:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Lean_Fmt_fmt_x3f(v_gitTk_x3f_1316_, v___y_1317_, v___y_1318_);
if (lean_ptr_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v_a_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
lean_inc(v_a_1320_);
v_a_1321_ = lean_ctor_get(v___x_1319_, 1);
lean_inc(v_a_1321_);
lean_dec_ref_known(v___x_1319_, 2);
v___x_1322_ = lean_unsigned_to_nat(1u);
v___x_1323_ = l_Lean_Syntax_getArg(v_x_1312_, v___x_1322_);
lean_dec(v_x_1312_);
v___x_1324_ = l_Lean_Fmt_fmt(v___x_1323_, v___y_1317_, v_a_1321_);
if (lean_ptr_tag(v___x_1324_) == 0)
{
lean_object* v_a_1325_; lean_object* v_a_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1335_; 
v_a_1325_ = lean_ctor_get(v___x_1324_, 0);
v_a_1326_ = lean_ctor_get(v___x_1324_, 1);
v_isSharedCheck_1335_ = !lean_is_exclusive(v___x_1324_);
if (v_isSharedCheck_1335_ == 0)
{
v___x_1328_ = v___x_1324_;
v_isShared_1329_ = v_isSharedCheck_1335_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_a_1326_);
lean_inc(v_a_1325_);
lean_dec(v___x_1324_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1335_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
uint8_t v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1333_; 
v___x_1330_ = 1;
v___x_1331_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_1320_, v_a_1325_, v___x_1330_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 0, v___x_1331_);
v___x_1333_ = v___x_1328_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1331_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v_a_1326_);
v___x_1333_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
return v___x_1333_;
}
}
}
else
{
lean_dec(v_a_1320_);
return v___x_1324_;
}
}
else
{
lean_dec(v_x_1312_);
return v___x_1319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerSpec___boxed(lean_object* v_x_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_Lake_Formatters_fmtVerSpec(v_x_1350_, v_a_1351_, v_a_1352_);
lean_dec_ref(v_a_1351_);
return v_res_1353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1(){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1360_ = l_Lean_Fmt_fmtAttribute;
v___x_1361_ = ((lean_object*)(l_Lake_Formatters_fmtVerSpec___closed__1));
v___x_1362_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___closed__1));
v___x_1363_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtVerSpec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1360_, v___x_1361_, v___x_1362_, v___x_1363_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___boxed(lean_object* v_a_1366_){
_start:
{
lean_object* v_res_1367_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1();
v_res_1367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1367_, 0, _res.v0);
}
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRequireDecl(lean_object* v_x_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v___x_1386_; uint8_t v___x_1387_; 
v___x_1386_ = ((lean_object*)(l_Lake_Formatters_fmtRequireDecl___closed__1));
lean_inc(v_x_1383_);
v___x_1387_ = l_Lean_Syntax_isOfKind(v_x_1383_, v___x_1386_);
if (v___x_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1389_; 
lean_dec(v_x_1383_);
v___x_1388_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
lean_ctor_set(v___x_1389_, 1, v_a_1385_);
return v___x_1389_;
}
else
{
lean_object* v___x_1390_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1395_; lean_object* v___y_1396_; lean_object* v___y_1397_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v_withClause_x3f_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v_fromClause_x3f_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v_atTk_x3f_1535_; lean_object* v_ver_x3f_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v_docComment_x3f_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1587_ = l_Lean_Syntax_getArg(v_x_1383_, v___x_1390_);
v___x_1588_ = l_Lean_Syntax_isNone(v___x_1587_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1589_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1587_);
v___x_1590_ = l_Lean_Syntax_matchesNull(v___x_1587_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec(v___x_1587_);
lean_dec(v_x_1383_);
v___x_1591_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
lean_ctor_set(v___x_1592_, 1, v_a_1385_);
return v___x_1592_;
}
else
{
lean_object* v_docComment_x3f_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v_docComment_x3f_1593_ = l_Lean_Syntax_getArg(v___x_1587_, v___x_1390_);
lean_dec(v___x_1587_);
v___x_1594_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_1593_);
v___x_1595_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1593_, v___x_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
lean_dec(v_docComment_x3f_1593_);
lean_dec(v_x_1383_);
v___x_1596_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1596_);
lean_ctor_set(v___x_1597_, 1, v_a_1385_);
return v___x_1597_;
}
else
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1598_, 0, v_docComment_x3f_1593_);
v_docComment_x3f_1552_ = v___x_1598_;
v___y_1553_ = v_a_1384_;
v___y_1554_ = v_a_1385_;
goto v___jp_1551_;
}
}
}
else
{
lean_object* v___x_1599_; 
lean_dec(v___x_1587_);
v___x_1599_ = lean_box(0);
v_docComment_x3f_1552_ = v___x_1599_;
v___y_1553_ = v_a_1384_;
v___y_1554_ = v_a_1385_;
goto v___jp_1551_;
}
v___jp_1391_:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_Fmt_fmt_x3f(v___y_1400_, v___y_1394_, v___y_1393_);
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; lean_object* v_a_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
v_a_1403_ = lean_ctor_get(v___x_1401_, 1);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1401_, 2);
v___x_1404_ = lean_unsigned_to_nat(3u);
v___x_1405_ = lean_mk_empty_array_with_capacity(v___x_1404_);
v___x_1406_ = lean_array_push(v___x_1405_, v___y_1396_);
v___x_1407_ = lean_array_push(v___x_1406_, v___y_1392_);
v___x_1408_ = lean_array_push(v___x_1407_, v___y_1399_);
v___x_1409_ = 0;
v___x_1410_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1410_, 0, v___x_1387_);
lean_ctor_set_uint8(v___x_1410_, 1, v___x_1409_);
lean_ctor_set_uint8(v___x_1410_, 2, v___x_1387_);
lean_ctor_set_uint8(v___x_1410_, 3, v___x_1387_);
v___x_1411_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1408_, v___x_1410_);
lean_dec_ref_known(v___x_1410_, 0);
v___x_1412_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1412_, 0, v___y_1397_);
lean_ctor_set_uint8(v___x_1412_, sizeof(void*)*1, v___x_1387_);
v___x_1413_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1413_, 0, v___x_1411_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*1, v___x_1387_);
v___x_1414_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1414_, 0, v___y_1395_);
lean_ctor_set_uint8(v___x_1414_, sizeof(void*)*1, v___x_1387_);
v___x_1415_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1415_, 0, v_a_1402_);
lean_ctor_set_uint8(v___x_1415_, sizeof(void*)*1, v___x_1387_);
v___x_1416_ = lean_unsigned_to_nat(4u);
v___x_1417_ = lean_mk_empty_array_with_capacity(v___x_1416_);
v___x_1418_ = lean_array_push(v___x_1417_, v___x_1412_);
v___x_1419_ = lean_array_push(v___x_1418_, v___x_1413_);
v___x_1420_ = lean_array_push(v___x_1419_, v___x_1414_);
v___x_1421_ = lean_array_push(v___x_1420_, v___x_1415_);
v___x_1422_ = l_Lean_Fmt_Layouts_blocks(v___x_1421_, v___x_1387_);
lean_dec_ref(v___x_1421_);
v___x_1423_ = lean_box(0);
v___x_1424_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_1425_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_1398_, v___x_1423_, v___x_1424_, v___x_1422_, v___y_1394_, v_a_1403_);
return v___x_1425_;
}
else
{
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec_ref(v___y_1392_);
return v___x_1401_;
}
}
v___jp_1426_:
{
lean_object* v___x_1436_; 
v___x_1436_ = l_Lean_Fmt_fmt_x3f(v___y_1435_, v___y_1429_, v___y_1427_);
if (lean_ptr_tag(v___x_1436_) == 0)
{
if (!lean_is_scalar(v___y_1431_))
{
lean_object* v_a_1440_; lean_object* v_a_1441_; lean_object* v_val_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1449_; 
v_a_1440_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_a_1440_);
v_a_1441_ = lean_ctor_get(v___x_1436_, 1);
lean_inc(v_a_1441_);
lean_dec_ref_known(v___x_1436_, 2);
v_val_1442_ = lean_ctor_get(v___y_1431_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___y_1431_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1444_ = v___y_1431_;
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_val_1442_);
lean_dec(v___y_1431_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
if (v_isShared_1445_ == 0)
{
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_val_1442_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
v___y_1392_ = v___y_1428_;
v___y_1393_ = v_a_1441_;
v___y_1394_ = v___y_1429_;
v___y_1395_ = v_a_1440_;
v___y_1396_ = v___y_1430_;
v___y_1397_ = v___y_1432_;
v___y_1398_ = v___y_1434_;
v___y_1399_ = v___y_1433_;
v___y_1400_ = v___x_1447_;
goto v___jp_1391_;
}
}
}
else
{
lean_object* v_a_1437_; lean_object* v_a_1438_; lean_object* v___x_1439_; 
v_a_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_a_1437_);
v_a_1438_ = lean_ctor_get(v___x_1436_, 1);
lean_inc(v_a_1438_);
lean_dec_ref_known(v___x_1436_, 2);
v___x_1439_ = lean_box(0);
v___y_1392_ = v___y_1428_;
v___y_1393_ = v_a_1438_;
v___y_1394_ = v___y_1429_;
v___y_1395_ = v_a_1437_;
v___y_1396_ = v___y_1430_;
v___y_1397_ = v___y_1432_;
v___y_1398_ = v___y_1434_;
v___y_1399_ = v___y_1433_;
v___y_1400_ = v___x_1439_;
goto v___jp_1391_;
}
}
else
{
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec_ref(v___y_1428_);
return v___x_1436_;
}
}
v___jp_1450_:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_Fmt_fmt_x3f(v___y_1459_, v___y_1454_, v___y_1453_);
if (lean_ptr_tag(v___x_1460_) == 0)
{
if (!lean_is_scalar(v___y_1452_))
{
lean_object* v_a_1464_; lean_object* v_a_1465_; lean_object* v_val_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1473_; 
v_a_1464_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1464_);
v_a_1465_ = lean_ctor_get(v___x_1460_, 1);
lean_inc(v_a_1465_);
lean_dec_ref_known(v___x_1460_, 2);
v_val_1466_ = lean_ctor_get(v___y_1452_, 0);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___y_1452_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1468_ = v___y_1452_;
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_val_1466_);
lean_dec(v___y_1452_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v_val_1466_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
v___y_1427_ = v_a_1465_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1454_;
v___y_1430_ = v___y_1455_;
v___y_1431_ = v___y_1457_;
v___y_1432_ = v___y_1456_;
v___y_1433_ = v_a_1464_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___x_1471_;
goto v___jp_1426_;
}
}
}
else
{
lean_object* v_a_1461_; lean_object* v_a_1462_; lean_object* v___x_1463_; 
v_a_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1461_);
v_a_1462_ = lean_ctor_get(v___x_1460_, 1);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1460_, 2);
v___x_1463_ = lean_box(0);
v___y_1427_ = v_a_1462_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1454_;
v___y_1430_ = v___y_1455_;
v___y_1431_ = v___y_1457_;
v___y_1432_ = v___y_1456_;
v___y_1433_ = v_a_1461_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___x_1463_;
goto v___jp_1426_;
}
}
else
{
lean_dec(v___y_1458_);
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
return v___x_1460_;
}
}
v___jp_1474_:
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_Fmt_fmt(v___y_1479_, v___y_1482_, v___y_1483_);
if (lean_ptr_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v_a_1486_; lean_object* v___x_1487_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_a_1485_);
v_a_1486_ = lean_ctor_get(v___x_1484_, 1);
lean_inc(v_a_1486_);
lean_dec_ref_known(v___x_1484_, 2);
v___x_1487_ = l_Lean_Fmt_fmt(v___y_1477_, v___y_1482_, v_a_1486_);
if (lean_ptr_tag(v___x_1487_) == 0)
{
lean_object* v_a_1488_; lean_object* v_a_1489_; lean_object* v___x_1490_; 
v_a_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_a_1488_);
v_a_1489_ = lean_ctor_get(v___x_1487_, 1);
lean_inc(v_a_1489_);
lean_dec_ref_known(v___x_1487_, 2);
v___x_1490_ = l_Lean_Fmt_fmt_x3f(v___y_1478_, v___y_1482_, v_a_1489_);
if (lean_ptr_tag(v___x_1490_) == 0)
{
if (!lean_is_scalar(v___y_1476_))
{
lean_object* v_a_1494_; lean_object* v_a_1495_; lean_object* v_val_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
v_a_1494_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1494_);
v_a_1495_ = lean_ctor_get(v___x_1490_, 1);
lean_inc(v_a_1495_);
lean_dec_ref_known(v___x_1490_, 2);
v_val_1496_ = lean_ctor_get(v___y_1476_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___y_1476_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___y_1476_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_val_1496_);
lean_dec(v___y_1476_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_val_1496_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
v___y_1451_ = v_a_1494_;
v___y_1452_ = v___y_1475_;
v___y_1453_ = v_a_1495_;
v___y_1454_ = v___y_1482_;
v___y_1455_ = v_a_1488_;
v___y_1456_ = v_a_1485_;
v___y_1457_ = v_withClause_x3f_1481_;
v___y_1458_ = v___y_1480_;
v___y_1459_ = v___x_1501_;
goto v___jp_1450_;
}
}
}
else
{
lean_object* v_a_1491_; lean_object* v_a_1492_; lean_object* v___x_1493_; 
v_a_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1491_);
v_a_1492_ = lean_ctor_get(v___x_1490_, 1);
lean_inc(v_a_1492_);
lean_dec_ref_known(v___x_1490_, 2);
v___x_1493_ = lean_box(0);
v___y_1451_ = v_a_1491_;
v___y_1452_ = v___y_1475_;
v___y_1453_ = v_a_1492_;
v___y_1454_ = v___y_1482_;
v___y_1455_ = v_a_1488_;
v___y_1456_ = v_a_1485_;
v___y_1457_ = v_withClause_x3f_1481_;
v___y_1458_ = v___y_1480_;
v___y_1459_ = v___x_1493_;
goto v___jp_1450_;
}
}
else
{
lean_dec(v_a_1488_);
lean_dec(v_a_1485_);
lean_dec(v_withClause_x3f_1481_);
lean_dec(v___y_1480_);
lean_dec(v___y_1476_);
lean_dec(v___y_1475_);
return v___x_1490_;
}
}
else
{
lean_dec(v_a_1485_);
lean_dec(v_withClause_x3f_1481_);
lean_dec(v___y_1480_);
lean_dec(v___y_1478_);
lean_dec(v___y_1476_);
lean_dec(v___y_1475_);
return v___x_1487_;
}
}
else
{
lean_dec(v_withClause_x3f_1481_);
lean_dec(v___y_1480_);
lean_dec(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec(v___y_1475_);
return v___x_1484_;
}
}
v___jp_1504_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1515_ = lean_unsigned_to_nat(3u);
v___x_1516_ = l_Lean_Syntax_getArg(v___y_1509_, v___x_1515_);
lean_dec(v___y_1509_);
v___x_1517_ = l_Lean_Syntax_isNone(v___x_1516_);
if (v___x_1517_ == 0)
{
uint8_t v___x_1518_; 
lean_inc(v___x_1516_);
v___x_1518_ = l_Lean_Syntax_matchesNull(v___x_1516_, v___y_1510_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec(v___x_1516_);
lean_dec(v_fromClause_x3f_1512_);
lean_dec(v___y_1511_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec(v___y_1505_);
v___x_1519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v___y_1514_);
return v___x_1520_;
}
else
{
lean_object* v_withClause_x3f_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; 
v_withClause_x3f_1521_ = l_Lean_Syntax_getArg(v___x_1516_, v___x_1390_);
lean_dec(v___x_1516_);
v___x_1522_ = ((lean_object*)(l_Lake_Formatters_fmtWithClause___closed__1));
lean_inc(v_withClause_x3f_1521_);
v___x_1523_ = l_Lean_Syntax_isOfKind(v_withClause_x3f_1521_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
lean_dec(v_withClause_x3f_1521_);
lean_dec(v_fromClause_x3f_1512_);
lean_dec(v___y_1511_);
lean_dec(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec(v___y_1505_);
v___x_1524_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
lean_ctor_set(v___x_1525_, 1, v___y_1514_);
return v___x_1525_;
}
else
{
lean_object* v___x_1526_; 
v___x_1526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1526_, 0, v_withClause_x3f_1521_);
v___y_1475_ = v_fromClause_x3f_1512_;
v___y_1476_ = v___y_1505_;
v___y_1477_ = v___y_1506_;
v___y_1478_ = v___y_1508_;
v___y_1479_ = v___y_1507_;
v___y_1480_ = v___y_1511_;
v_withClause_x3f_1481_ = v___x_1526_;
v___y_1482_ = v___y_1513_;
v___y_1483_ = v___y_1514_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1527_; 
lean_dec(v___x_1516_);
v___x_1527_ = lean_box(0);
v___y_1475_ = v_fromClause_x3f_1512_;
v___y_1476_ = v___y_1505_;
v___y_1477_ = v___y_1506_;
v___y_1478_ = v___y_1508_;
v___y_1479_ = v___y_1507_;
v___y_1480_ = v___y_1511_;
v_withClause_x3f_1481_ = v___x_1527_;
v___y_1482_ = v___y_1513_;
v___y_1483_ = v___y_1514_;
goto v___jp_1474_;
}
}
v___jp_1528_:
{
lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1539_ = l_Lean_Syntax_getArg(v___y_1532_, v___y_1530_);
v___x_1540_ = l_Lean_Syntax_isNone(v___x_1539_);
if (v___x_1540_ == 0)
{
uint8_t v___x_1541_; 
lean_inc(v___x_1539_);
v___x_1541_ = l_Lean_Syntax_matchesNull(v___x_1539_, v___y_1533_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
lean_dec(v___x_1539_);
lean_dec(v_ver_x3f_1536_);
lean_dec(v_atTk_x3f_1535_);
lean_dec(v___y_1534_);
lean_dec(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec(v___y_1529_);
v___x_1542_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1542_);
lean_ctor_set(v___x_1543_, 1, v___y_1538_);
return v___x_1543_;
}
else
{
lean_object* v_fromClause_x3f_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
v_fromClause_x3f_1544_ = l_Lean_Syntax_getArg(v___x_1539_, v___x_1390_);
lean_dec(v___x_1539_);
v___x_1545_ = ((lean_object*)(l_Lake_Formatters_fmtFromClause___closed__1));
lean_inc(v_fromClause_x3f_1544_);
v___x_1546_ = l_Lean_Syntax_isOfKind(v_fromClause_x3f_1544_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
lean_dec(v_fromClause_x3f_1544_);
lean_dec(v_ver_x3f_1536_);
lean_dec(v_atTk_x3f_1535_);
lean_dec(v___y_1534_);
lean_dec(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec(v___y_1529_);
v___x_1547_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___y_1538_);
return v___x_1548_;
}
else
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1549_, 0, v_fromClause_x3f_1544_);
v___y_1505_ = v_ver_x3f_1536_;
v___y_1506_ = v___y_1529_;
v___y_1507_ = v___y_1531_;
v___y_1508_ = v_atTk_x3f_1535_;
v___y_1509_ = v___y_1532_;
v___y_1510_ = v___y_1533_;
v___y_1511_ = v___y_1534_;
v_fromClause_x3f_1512_ = v___x_1549_;
v___y_1513_ = v___y_1537_;
v___y_1514_ = v___y_1538_;
goto v___jp_1504_;
}
}
}
else
{
lean_object* v___x_1550_; 
lean_dec(v___x_1539_);
v___x_1550_ = lean_box(0);
v___y_1505_ = v_ver_x3f_1536_;
v___y_1506_ = v___y_1529_;
v___y_1507_ = v___y_1531_;
v___y_1508_ = v_atTk_x3f_1535_;
v___y_1509_ = v___y_1532_;
v___y_1510_ = v___y_1533_;
v___y_1511_ = v___y_1534_;
v_fromClause_x3f_1512_ = v___x_1550_;
v___y_1513_ = v___y_1537_;
v___y_1514_ = v___y_1538_;
goto v___jp_1504_;
}
}
v___jp_1551_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1555_ = lean_unsigned_to_nat(2u);
v___x_1556_ = l_Lean_Syntax_getArg(v_x_1383_, v___x_1555_);
v___x_1557_ = ((lean_object*)(l_Lake_Formatters_fmtRequireDecl___closed__3));
lean_inc(v___x_1556_);
v___x_1558_ = l_Lean_Syntax_isOfKind(v___x_1556_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_dec(v___x_1556_);
lean_dec(v_docComment_x3f_1552_);
lean_dec(v_x_1383_);
v___x_1559_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1559_);
lean_ctor_set(v___x_1560_, 1, v___y_1554_);
return v___x_1560_;
}
else
{
lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1561_ = l_Lean_Syntax_getArg(v___x_1556_, v___x_1390_);
v___x_1562_ = ((lean_object*)(l_Lake_Formatters_fmtDepName___closed__1));
lean_inc(v___x_1561_);
v___x_1563_ = l_Lean_Syntax_isOfKind(v___x_1561_, v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
lean_dec(v___x_1561_);
lean_dec(v___x_1556_);
lean_dec(v_docComment_x3f_1552_);
lean_dec(v_x_1383_);
v___x_1564_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1564_);
lean_ctor_set(v___x_1565_, 1, v___y_1554_);
return v___x_1565_;
}
else
{
lean_object* v___x_1566_; lean_object* v_requireTk_1567_; lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1566_ = lean_unsigned_to_nat(1u);
v_requireTk_1567_ = l_Lean_Syntax_getArg(v_x_1383_, v___x_1566_);
lean_dec(v_x_1383_);
v___x_1568_ = l_Lean_Syntax_getArg(v___x_1556_, v___x_1566_);
v___x_1569_ = l_Lean_Syntax_isNone(v___x_1568_);
if (v___x_1569_ == 0)
{
uint8_t v___x_1570_; 
lean_inc(v___x_1568_);
v___x_1570_ = l_Lean_Syntax_matchesNull(v___x_1568_, v___x_1566_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1571_; lean_object* v___x_1572_; 
lean_dec(v___x_1568_);
lean_dec(v_requireTk_1567_);
lean_dec(v___x_1561_);
lean_dec(v___x_1556_);
lean_dec(v_docComment_x3f_1552_);
v___x_1571_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
lean_ctor_set(v___x_1572_, 1, v___y_1554_);
return v___x_1572_;
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; uint8_t v___x_1575_; 
v___x_1573_ = l_Lean_Syntax_getArg(v___x_1568_, v___x_1390_);
lean_dec(v___x_1568_);
v___x_1574_ = ((lean_object*)(l_Lake_Formatters_fmtRequireDecl___closed__5));
lean_inc(v___x_1573_);
v___x_1575_ = l_Lean_Syntax_isOfKind(v___x_1573_, v___x_1574_);
if (v___x_1575_ == 0)
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
lean_dec(v___x_1573_);
lean_dec(v_requireTk_1567_);
lean_dec(v___x_1561_);
lean_dec(v___x_1556_);
lean_dec(v_docComment_x3f_1552_);
v___x_1576_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
lean_ctor_set(v___x_1577_, 1, v___y_1554_);
return v___x_1577_;
}
else
{
lean_object* v_ver_x3f_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
v_ver_x3f_1578_ = l_Lean_Syntax_getArg(v___x_1573_, v___x_1566_);
v___x_1579_ = ((lean_object*)(l_Lake_Formatters_fmtVerSpec___closed__1));
lean_inc(v_ver_x3f_1578_);
v___x_1580_ = l_Lean_Syntax_isOfKind(v_ver_x3f_1578_, v___x_1579_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
lean_dec(v_ver_x3f_1578_);
lean_dec(v___x_1573_);
lean_dec(v_requireTk_1567_);
lean_dec(v___x_1561_);
lean_dec(v___x_1556_);
lean_dec(v_docComment_x3f_1552_);
v___x_1581_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
lean_ctor_set(v___x_1582_, 1, v___y_1554_);
return v___x_1582_;
}
else
{
lean_object* v_atTk_x3f_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v_atTk_x3f_1583_ = l_Lean_Syntax_getArg(v___x_1573_, v___x_1390_);
lean_dec(v___x_1573_);
v___x_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1584_, 0, v_atTk_x3f_1583_);
v___x_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1585_, 0, v_ver_x3f_1578_);
v___y_1529_ = v___x_1561_;
v___y_1530_ = v___x_1555_;
v___y_1531_ = v_requireTk_1567_;
v___y_1532_ = v___x_1556_;
v___y_1533_ = v___x_1566_;
v___y_1534_ = v_docComment_x3f_1552_;
v_atTk_x3f_1535_ = v___x_1584_;
v_ver_x3f_1536_ = v___x_1585_;
v___y_1537_ = v___y_1553_;
v___y_1538_ = v___y_1554_;
goto v___jp_1528_;
}
}
}
}
else
{
lean_object* v___x_1586_; 
lean_dec(v___x_1568_);
v___x_1586_ = lean_box(0);
v___y_1529_ = v___x_1561_;
v___y_1530_ = v___x_1555_;
v___y_1531_ = v_requireTk_1567_;
v___y_1532_ = v___x_1556_;
v___y_1533_ = v___x_1566_;
v___y_1534_ = v_docComment_x3f_1552_;
v_atTk_x3f_1535_ = v___x_1586_;
v_ver_x3f_1536_ = v___x_1586_;
v___y_1537_ = v___y_1553_;
v___y_1538_ = v___y_1554_;
goto v___jp_1528_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRequireDecl___boxed(lean_object* v_x_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_Lake_Formatters_fmtRequireDecl(v_x_1600_, v_a_1601_, v_a_1602_);
lean_dec_ref(v_a_1601_);
return v_res_1603_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1(){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1610_ = l_Lean_Fmt_fmtAttribute;
v___x_1611_ = ((lean_object*)(l_Lake_Formatters_fmtRequireDecl___closed__1));
v___x_1612_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___closed__1));
v___x_1613_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtRequireDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1610_, v___x_1611_, v___x_1612_, v___x_1613_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___boxed(lean_object* v_a_1616_){
_start:
{
lean_object* v_res_1617_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1();
v_res_1617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1617_, 0, _res.v0);
}
return v_res_1617_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(lean_object* v_binder_x3f_1635_, lean_object* v_a_1636_){
_start:
{
if (lean_obj_tag(v_binder_x3f_1635_) == 1)
{
lean_object* v_val_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1716_; 
v_val_1637_ = lean_ctor_get(v_binder_x3f_1635_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_binder_x3f_1635_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1639_ = v_binder_x3f_1635_;
v_isShared_1640_ = v_isSharedCheck_1716_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_val_1637_);
lean_dec(v_binder_x3f_1635_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1716_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1641_; uint8_t v___x_1642_; 
v___x_1641_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__13));
lean_inc(v_val_1637_);
v___x_1642_ = l_Lean_Syntax_isOfKind(v_val_1637_, v___x_1641_);
if (v___x_1642_ == 0)
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
lean_del_object(v___x_1639_);
lean_dec(v_val_1637_);
v___x_1643_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
lean_ctor_set(v___x_1644_, 1, v_a_1636_);
return v___x_1644_;
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = l_Lean_Syntax_getArg(v_val_1637_, v___x_1645_);
lean_dec(v_val_1637_);
v___x_1647_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v___x_1646_);
v___x_1648_ = l_Lean_Syntax_isOfKind(v___x_1646_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__1));
lean_inc(v___x_1646_);
v___x_1650_ = l_Lean_Syntax_isOfKind(v___x_1646_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
lean_dec(v___x_1646_);
lean_del_object(v___x_1639_);
v___x_1651_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
lean_ctor_set(v___x_1652_, 1, v_a_1636_);
return v___x_1652_;
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1653_ = lean_unsigned_to_nat(1u);
v___x_1654_ = l_Lean_Syntax_getArg(v___x_1646_, v___x_1653_);
lean_inc(v___x_1654_);
v___x_1655_ = l_Lean_Syntax_isOfKind(v___x_1654_, v___x_1647_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
lean_dec(v___x_1654_);
lean_dec(v___x_1646_);
lean_del_object(v___x_1639_);
v___x_1656_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1657_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
lean_ctor_set(v___x_1657_, 1, v_a_1636_);
return v___x_1657_;
}
else
{
lean_object* v_lbTk_1658_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v_typeAscriptionTk_x3f_1685_; lean_object* v_type_x3f_1686_; lean_object* v___y_1687_; lean_object* v___x_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; 
v_lbTk_1658_ = l_Lean_Syntax_getArg(v___x_1646_, v___x_1645_);
v___x_1699_ = lean_unsigned_to_nat(2u);
v___x_1700_ = l_Lean_Syntax_getArg(v___x_1646_, v___x_1699_);
v___x_1701_ = l_Lean_Syntax_isNone(v___x_1700_);
if (v___x_1701_ == 0)
{
uint8_t v___x_1702_; 
lean_inc(v___x_1700_);
v___x_1702_ = l_Lean_Syntax_matchesNull(v___x_1700_, v___x_1699_);
if (v___x_1702_ == 0)
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
lean_dec(v___x_1700_);
lean_dec(v_lbTk_1658_);
lean_dec(v___x_1654_);
lean_dec(v___x_1646_);
lean_del_object(v___x_1639_);
v___x_1703_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
lean_ctor_set(v___x_1704_, 1, v_a_1636_);
return v___x_1704_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1705_; lean_object* v_type_x3f_1706_; lean_object* v___x_1708_; 
v_typeAscriptionTk_x3f_1705_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1645_);
v_type_x3f_1706_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1653_);
lean_dec(v___x_1700_);
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 0, v_typeAscriptionTk_x3f_1705_);
v___x_1708_ = v___x_1639_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_typeAscriptionTk_x3f_1705_);
v___x_1708_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1709_; 
v___x_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1709_, 0, v_type_x3f_1706_);
v_typeAscriptionTk_x3f_1685_ = v___x_1708_;
v_type_x3f_1686_ = v___x_1709_;
v___y_1687_ = v_a_1636_;
goto v___jp_1684_;
}
}
}
else
{
lean_object* v___x_1711_; 
lean_dec(v___x_1700_);
lean_del_object(v___x_1639_);
v___x_1711_ = lean_box(0);
v_typeAscriptionTk_x3f_1685_ = v___x_1711_;
v_type_x3f_1686_ = v___x_1711_;
v___y_1687_ = v_a_1636_;
goto v___jp_1684_;
}
v___jp_1659_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1663_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__3));
v___x_1664_ = lean_mk_empty_array_with_capacity(v___x_1653_);
lean_inc_ref(v___x_1664_);
v___x_1665_ = lean_array_push(v___x_1664_, v___x_1654_);
v___x_1666_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5));
v___x_1667_ = lean_box(2);
v___x_1668_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
lean_ctor_set(v___x_1668_, 1, v___x_1666_);
lean_ctor_set(v___x_1668_, 2, v___x_1665_);
v___x_1669_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__5));
v___x_1670_ = lean_unsigned_to_nat(5u);
v___x_1671_ = lean_mk_empty_array_with_capacity(v___x_1670_);
v___x_1672_ = lean_array_push(v___x_1671_, v_lbTk_1658_);
v___x_1673_ = lean_array_push(v___x_1672_, v___x_1668_);
v___x_1674_ = lean_array_push(v___x_1673_, v___y_1662_);
v___x_1675_ = lean_array_push(v___x_1674_, v___x_1669_);
v___x_1676_ = lean_array_push(v___x_1675_, v___y_1661_);
v___x_1677_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1667_);
lean_ctor_set(v___x_1677_, 1, v___x_1663_);
lean_ctor_set(v___x_1677_, 2, v___x_1676_);
v___x_1678_ = lean_array_push(v___x_1664_, v___x_1677_);
v___x_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1678_);
lean_ctor_set(v___x_1679_, 1, v___y_1660_);
return v___x_1679_;
}
v___jp_1680_:
{
lean_object* v___x_1683_; 
v___x_1683_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg___closed__5));
v___y_1660_ = v___y_1682_;
v___y_1661_ = v___y_1681_;
v___y_1662_ = v___x_1683_;
goto v___jp_1659_;
}
v___jp_1684_:
{
lean_object* v___x_1688_; lean_object* v_rbTk_1689_; 
v___x_1688_ = lean_unsigned_to_nat(3u);
v_rbTk_1689_ = l_Lean_Syntax_getArg(v___x_1646_, v___x_1688_);
lean_dec(v___x_1646_);
if (lean_obj_tag(v_typeAscriptionTk_x3f_1685_) == 1)
{
if (lean_obj_tag(v_type_x3f_1686_) == 1)
{
lean_object* v_val_1690_; lean_object* v_val_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v_val_1690_ = lean_ctor_get(v_typeAscriptionTk_x3f_1685_, 0);
lean_inc(v_val_1690_);
lean_dec_ref_known(v_typeAscriptionTk_x3f_1685_, 1);
v_val_1691_ = lean_ctor_get(v_type_x3f_1686_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v_type_x3f_1686_, 1);
v___x_1692_ = lean_unsigned_to_nat(2u);
v___x_1693_ = lean_mk_empty_array_with_capacity(v___x_1692_);
v___x_1694_ = lean_array_push(v___x_1693_, v_val_1690_);
v___x_1695_ = lean_array_push(v___x_1694_, v_val_1691_);
v___x_1696_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__5));
v___x_1697_ = lean_box(2);
v___x_1698_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
lean_ctor_set(v___x_1698_, 1, v___x_1696_);
lean_ctor_set(v___x_1698_, 2, v___x_1695_);
v___y_1660_ = v___y_1687_;
v___y_1661_ = v_rbTk_1689_;
v___y_1662_ = v___x_1698_;
goto v___jp_1659_;
}
else
{
lean_dec_ref_known(v_typeAscriptionTk_x3f_1685_, 1);
lean_dec(v_type_x3f_1686_);
v___y_1681_ = v_rbTk_1689_;
v___y_1682_ = v___y_1687_;
goto v___jp_1680_;
}
}
else
{
lean_dec(v_type_x3f_1686_);
lean_dec(v_typeAscriptionTk_x3f_1685_);
v___y_1681_ = v_rbTk_1689_;
v___y_1682_ = v___y_1687_;
goto v___jp_1680_;
}
}
}
}
}
else
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
lean_del_object(v___x_1639_);
v___x_1712_ = lean_unsigned_to_nat(1u);
v___x_1713_ = lean_mk_empty_array_with_capacity(v___x_1712_);
v___x_1714_ = lean_array_push(v___x_1713_, v___x_1646_);
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v_a_1636_);
return v___x_1715_;
}
}
}
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
lean_dec(v_binder_x3f_1635_);
v___x_1717_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
v___x_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1717_);
lean_ctor_set(v___x_1718_, 1, v_a_1636_);
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders(lean_object* v_binder_x3f_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(v_binder_x3f_1719_, v_a_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___boxed(lean_object* v_binder_x3f_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders(v_binder_x3f_1723_, v_a_1724_, v_a_1725_);
lean_dec_ref(v_a_1724_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithBuildDeclSig(lean_object* v_kw_1738_, lean_object* v_sig_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v___x_1742_; uint8_t v___x_1743_; 
v___x_1742_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__1));
lean_inc(v_sig_1739_);
v___x_1743_ = l_Lean_Syntax_isOfKind(v_sig_1739_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v_sig_1739_);
lean_dec(v_kw_1738_);
v___x_1744_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v_a_1741_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v_whereDecls_x3f_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___x_1777_; uint8_t v___x_1778_; 
v___x_1746_ = lean_unsigned_to_nat(0u);
v___x_1747_ = l_Lean_Syntax_getArg(v_sig_1739_, v___x_1746_);
v___x_1777_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v___x_1747_);
v___x_1778_ = l_Lean_Syntax_isOfKind(v___x_1747_, v___x_1777_);
if (v___x_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_dec(v___x_1747_);
lean_dec(v_sig_1739_);
lean_dec(v_kw_1738_);
v___x_1779_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1779_);
lean_ctor_set(v___x_1780_, 1, v_a_1741_);
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; lean_object* v_binder_x3f_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___x_1819_; uint8_t v___x_1820_; 
v___x_1781_ = lean_unsigned_to_nat(1u);
v___x_1819_ = l_Lean_Syntax_getArg(v_sig_1739_, v___x_1781_);
v___x_1820_ = l_Lean_Syntax_isNone(v___x_1819_);
if (v___x_1820_ == 0)
{
uint8_t v___x_1821_; 
lean_inc(v___x_1819_);
v___x_1821_ = l_Lean_Syntax_matchesNull(v___x_1819_, v___x_1781_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_dec(v___x_1819_);
lean_dec(v___x_1747_);
lean_dec(v_sig_1739_);
lean_dec(v_kw_1738_);
v___x_1822_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v_a_1741_);
return v___x_1823_;
}
else
{
lean_object* v_binder_x3f_1824_; lean_object* v___x_1825_; uint8_t v___x_1826_; 
v_binder_x3f_1824_ = l_Lean_Syntax_getArg(v___x_1819_, v___x_1746_);
lean_dec(v___x_1819_);
v___x_1825_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__13));
lean_inc(v_binder_x3f_1824_);
v___x_1826_ = l_Lean_Syntax_isOfKind(v_binder_x3f_1824_, v___x_1825_);
if (v___x_1826_ == 0)
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
lean_dec(v_binder_x3f_1824_);
lean_dec(v___x_1747_);
lean_dec(v_sig_1739_);
lean_dec(v_kw_1738_);
v___x_1827_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
lean_ctor_set(v___x_1828_, 1, v_a_1741_);
return v___x_1828_;
}
else
{
lean_object* v___x_1829_; 
v___x_1829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1829_, 0, v_binder_x3f_1824_);
v_binder_x3f_1783_ = v___x_1829_;
v___y_1784_ = v_a_1740_;
v___y_1785_ = v_a_1741_;
goto v___jp_1782_;
}
}
}
else
{
lean_object* v___x_1830_; 
lean_dec(v___x_1819_);
v___x_1830_ = lean_box(0);
v_binder_x3f_1783_ = v___x_1830_;
v___y_1784_ = v_a_1740_;
v___y_1785_ = v_a_1741_;
goto v___jp_1782_;
}
v___jp_1782_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; 
v___x_1786_ = lean_unsigned_to_nat(2u);
v___x_1787_ = l_Lean_Syntax_getArg(v_sig_1739_, v___x_1786_);
v___x_1788_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__3));
lean_inc(v___x_1787_);
v___x_1789_ = l_Lean_Syntax_isOfKind(v___x_1787_, v___x_1788_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
lean_dec(v___x_1787_);
lean_dec(v_binder_x3f_1783_);
lean_dec(v___x_1747_);
lean_dec(v_sig_1739_);
lean_dec(v_kw_1738_);
v___x_1790_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
lean_ctor_set(v___x_1791_, 1, v___y_1785_);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v___x_1792_ = lean_unsigned_to_nat(3u);
v___x_1793_ = l_Lean_Syntax_getArg(v_sig_1739_, v___x_1792_);
lean_dec(v_sig_1739_);
v___x_1794_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__5));
lean_inc(v___x_1793_);
v___x_1795_ = l_Lean_Syntax_isOfKind(v___x_1793_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
lean_dec(v___x_1793_);
lean_dec(v___x_1787_);
lean_dec(v_binder_x3f_1783_);
lean_dec(v___x_1747_);
lean_dec(v_kw_1738_);
v___x_1796_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1797_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1797_, 0, v___x_1796_);
lean_ctor_set(v___x_1797_, 1, v___y_1785_);
return v___x_1797_;
}
else
{
lean_object* v_terminationSuffix_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_terminationSuffix_1798_ = l_Lean_Syntax_getArg(v___x_1793_, v___x_1786_);
v___x_1799_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_1798_);
v___x_1800_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
lean_dec(v_terminationSuffix_1798_);
lean_dec(v___x_1793_);
lean_dec(v___x_1787_);
lean_dec(v_binder_x3f_1783_);
lean_dec(v___x_1747_);
lean_dec(v_kw_1738_);
v___x_1801_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
lean_ctor_set(v___x_1802_, 1, v___y_1785_);
return v___x_1802_;
}
else
{
lean_object* v_typeAscriptionTk_1803_; lean_object* v___x_1804_; lean_object* v_colonEqTk_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; 
v_typeAscriptionTk_1803_ = l_Lean_Syntax_getArg(v___x_1787_, v___x_1746_);
v___x_1804_ = l_Lean_Syntax_getArg(v___x_1787_, v___x_1781_);
lean_dec(v___x_1787_);
v_colonEqTk_1805_ = l_Lean_Syntax_getArg(v___x_1793_, v___x_1746_);
v___x_1806_ = l_Lean_Syntax_getArg(v___x_1793_, v___x_1781_);
v___x_1807_ = l_Lean_Syntax_getArg(v___x_1793_, v___x_1792_);
lean_dec(v___x_1793_);
v___x_1808_ = l_Lean_Syntax_isNone(v___x_1807_);
if (v___x_1808_ == 0)
{
uint8_t v___x_1809_; 
lean_inc(v___x_1807_);
v___x_1809_ = l_Lean_Syntax_matchesNull(v___x_1807_, v___x_1781_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; lean_object* v___x_1811_; 
lean_dec(v___x_1807_);
lean_dec(v___x_1806_);
lean_dec(v_colonEqTk_1805_);
lean_dec(v___x_1804_);
lean_dec(v_typeAscriptionTk_1803_);
lean_dec(v_terminationSuffix_1798_);
lean_dec(v_binder_x3f_1783_);
lean_dec(v___x_1747_);
lean_dec(v_kw_1738_);
v___x_1810_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1810_);
lean_ctor_set(v___x_1811_, 1, v___y_1785_);
return v___x_1811_;
}
else
{
lean_object* v_whereDecls_x3f_1812_; lean_object* v___x_1813_; uint8_t v___x_1814_; 
v_whereDecls_x3f_1812_ = l_Lean_Syntax_getArg(v___x_1807_, v___x_1746_);
lean_dec(v___x_1807_);
v___x_1813_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_1812_);
v___x_1814_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_1812_, v___x_1813_);
if (v___x_1814_ == 0)
{
lean_object* v___x_1815_; lean_object* v___x_1816_; 
lean_dec(v_whereDecls_x3f_1812_);
lean_dec(v___x_1806_);
lean_dec(v_colonEqTk_1805_);
lean_dec(v___x_1804_);
lean_dec(v_typeAscriptionTk_1803_);
lean_dec(v_terminationSuffix_1798_);
lean_dec(v_binder_x3f_1783_);
lean_dec(v___x_1747_);
lean_dec(v_kw_1738_);
v___x_1815_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
lean_ctor_set(v___x_1816_, 1, v___y_1785_);
return v___x_1816_;
}
else
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_whereDecls_x3f_1812_);
v___y_1749_ = v_typeAscriptionTk_1803_;
v___y_1750_ = v_binder_x3f_1783_;
v___y_1751_ = v___x_1806_;
v___y_1752_ = v_terminationSuffix_1798_;
v___y_1753_ = v_colonEqTk_1805_;
v___y_1754_ = v___x_1804_;
v_whereDecls_x3f_1755_ = v___x_1817_;
v___y_1756_ = v___y_1784_;
v___y_1757_ = v___y_1785_;
goto v___jp_1748_;
}
}
}
else
{
lean_object* v___x_1818_; 
lean_dec(v___x_1807_);
v___x_1818_ = lean_box(0);
v___y_1749_ = v_typeAscriptionTk_1803_;
v___y_1750_ = v_binder_x3f_1783_;
v___y_1751_ = v___x_1806_;
v___y_1752_ = v_terminationSuffix_1798_;
v___y_1753_ = v_colonEqTk_1805_;
v___y_1754_ = v___x_1804_;
v_whereDecls_x3f_1755_ = v___x_1818_;
v___y_1756_ = v___y_1784_;
v___y_1757_ = v___y_1785_;
goto v___jp_1748_;
}
}
}
}
}
}
v___jp_1748_:
{
lean_object* v___x_1758_; 
v___x_1758_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(v___y_1750_, v___y_1757_);
if (lean_ptr_tag(v___x_1758_) == 0)
{
lean_object* v_a_1759_; lean_object* v_a_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v_a_1759_ = lean_ctor_get(v___x_1758_, 0);
lean_inc(v_a_1759_);
v_a_1760_ = lean_ctor_get(v___x_1758_, 1);
lean_inc(v_a_1760_);
lean_dec_ref_known(v___x_1758_, 2);
v___x_1761_ = lean_box(0);
v___x_1762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1747_);
v___x_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1763_, 0, v___y_1749_);
v___x_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1764_, 0, v___y_1754_);
v___x_1765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1765_, 0, v___y_1753_);
v___x_1766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1766_, 0, v___y_1752_);
v___x_1767_ = l_Lean_Fmt_fmtAssignmentDeclaration(v_kw_1738_, v___x_1761_, v___x_1762_, v_a_1759_, v___x_1763_, v___x_1764_, v___x_1765_, v___y_1751_, v___x_1766_, v_whereDecls_x3f_1755_, v___y_1756_, v_a_1760_);
return v___x_1767_;
}
else
{
lean_object* v_a_1768_; lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1776_; 
lean_dec(v_whereDecls_x3f_1755_);
lean_dec(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec(v___y_1752_);
lean_dec(v___y_1751_);
lean_dec(v___y_1749_);
lean_dec(v___x_1747_);
lean_dec(v_kw_1738_);
v_a_1768_ = lean_ctor_get(v___x_1758_, 0);
v_a_1769_ = lean_ctor_get(v___x_1758_, 1);
v_isSharedCheck_1776_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1771_ = v___x_1758_;
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_inc(v_a_1768_);
lean_dec(v___x_1758_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_a_1768_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v_a_1769_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtWithBuildDeclSig___boxed(lean_object* v_kw_1831_, lean_object* v_sig_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l_Lake_Formatters_fmtWithBuildDeclSig(v_kw_1831_, v_sig_1832_, v_a_1833_, v_a_1834_);
lean_dec_ref(v_a_1833_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleFacetDecl(lean_object* v_x_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = ((lean_object*)(l_Lake_Formatters_fmtModuleFacetDecl___closed__1));
lean_inc(v_x_1841_);
v___x_1845_ = l_Lean_Syntax_isOfKind(v_x_1841_, v___x_1844_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
lean_dec(v_x_1841_);
v___x_1846_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
lean_ctor_set(v___x_1847_, 1, v_a_1843_);
return v___x_1847_;
}
else
{
lean_object* v___x_1848_; lean_object* v___y_1850_; lean_object* v_attributes_x3f_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v_docComment_x3f_1868_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___x_1884_; uint8_t v___x_1885_; 
v___x_1848_ = lean_unsigned_to_nat(0u);
v___x_1884_ = l_Lean_Syntax_getArg(v_x_1841_, v___x_1848_);
v___x_1885_ = l_Lean_Syntax_isNone(v___x_1884_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1884_);
v___x_1887_ = l_Lean_Syntax_matchesNull(v___x_1884_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; lean_object* v___x_1889_; 
lean_dec(v___x_1884_);
lean_dec(v_x_1841_);
v___x_1888_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1888_);
lean_ctor_set(v___x_1889_, 1, v_a_1843_);
return v___x_1889_;
}
else
{
lean_object* v_docComment_x3f_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v_docComment_x3f_1890_ = l_Lean_Syntax_getArg(v___x_1884_, v___x_1848_);
lean_dec(v___x_1884_);
v___x_1891_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_1890_);
v___x_1892_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1890_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
lean_dec(v_docComment_x3f_1890_);
lean_dec(v_x_1841_);
v___x_1893_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
lean_ctor_set(v___x_1894_, 1, v_a_1843_);
return v___x_1894_;
}
else
{
lean_object* v___x_1895_; 
v___x_1895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1895_, 0, v_docComment_x3f_1890_);
v_docComment_x3f_1868_ = v___x_1895_;
v___y_1869_ = v_a_1842_;
v___y_1870_ = v_a_1843_;
goto v___jp_1867_;
}
}
}
else
{
lean_object* v___x_1896_; 
lean_dec(v___x_1884_);
v___x_1896_ = lean_box(0);
v_docComment_x3f_1868_ = v___x_1896_;
v___y_1869_ = v_a_1842_;
v___y_1870_ = v_a_1843_;
goto v___jp_1867_;
}
v___jp_1849_:
{
lean_object* v___x_1854_; lean_object* v_sig_1855_; lean_object* v___x_1856_; uint8_t v___x_1857_; 
v___x_1854_ = lean_unsigned_to_nat(3u);
v_sig_1855_ = l_Lean_Syntax_getArg(v_x_1841_, v___x_1854_);
v___x_1856_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__1));
lean_inc(v_sig_1855_);
v___x_1857_ = l_Lean_Syntax_isOfKind(v_sig_1855_, v___x_1856_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
lean_dec(v_sig_1855_);
lean_dec(v_attributes_x3f_1851_);
lean_dec(v___y_1850_);
lean_dec(v_x_1841_);
v___x_1858_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1858_);
lean_ctor_set(v___x_1859_, 1, v___y_1853_);
return v___x_1859_;
}
else
{
lean_object* v___x_1860_; lean_object* v_moduleFacetTk_1861_; lean_object* v___x_1862_; 
v___x_1860_ = lean_unsigned_to_nat(2u);
v_moduleFacetTk_1861_ = l_Lean_Syntax_getArg(v_x_1841_, v___x_1860_);
lean_dec(v_x_1841_);
v___x_1862_ = l_Lake_Formatters_fmtWithBuildDeclSig(v_moduleFacetTk_1861_, v_sig_1855_, v___y_1852_, v___y_1853_);
if (lean_ptr_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v_a_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_a_1863_);
v_a_1864_ = lean_ctor_get(v___x_1862_, 1);
lean_inc(v_a_1864_);
lean_dec_ref_known(v___x_1862_, 2);
v___x_1865_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_1866_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_1850_, v_attributes_x3f_1851_, v___x_1865_, v_a_1863_, v___y_1852_, v_a_1864_);
return v___x_1866_;
}
else
{
lean_dec(v_attributes_x3f_1851_);
lean_dec(v___y_1850_);
return v___x_1862_;
}
}
}
v___jp_1867_:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; 
v___x_1871_ = lean_unsigned_to_nat(1u);
v___x_1872_ = l_Lean_Syntax_getArg(v_x_1841_, v___x_1871_);
v___x_1873_ = l_Lean_Syntax_isNone(v___x_1872_);
if (v___x_1873_ == 0)
{
uint8_t v___x_1874_; 
lean_inc(v___x_1872_);
v___x_1874_ = l_Lean_Syntax_matchesNull(v___x_1872_, v___x_1871_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec(v___x_1872_);
lean_dec(v_docComment_x3f_1868_);
lean_dec(v_x_1841_);
v___x_1875_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___y_1870_);
return v___x_1876_;
}
else
{
lean_object* v_attributes_x3f_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v_attributes_x3f_1877_ = l_Lean_Syntax_getArg(v___x_1872_, v___x_1848_);
lean_dec(v___x_1872_);
v___x_1878_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_1877_);
v___x_1879_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_1877_, v___x_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
lean_dec(v_attributes_x3f_1877_);
lean_dec(v_docComment_x3f_1868_);
lean_dec(v_x_1841_);
v___x_1880_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1881_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v___y_1870_);
return v___x_1881_;
}
else
{
lean_object* v___x_1882_; 
v___x_1882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1882_, 0, v_attributes_x3f_1877_);
v___y_1850_ = v_docComment_x3f_1868_;
v_attributes_x3f_1851_ = v___x_1882_;
v___y_1852_ = v___y_1869_;
v___y_1853_ = v___y_1870_;
goto v___jp_1849_;
}
}
}
else
{
lean_object* v___x_1883_; 
lean_dec(v___x_1872_);
v___x_1883_ = lean_box(0);
v___y_1850_ = v_docComment_x3f_1868_;
v_attributes_x3f_1851_ = v___x_1883_;
v___y_1852_ = v___y_1869_;
v___y_1853_ = v___y_1870_;
goto v___jp_1849_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleFacetDecl___boxed(lean_object* v_x_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Lake_Formatters_fmtModuleFacetDecl(v_x_1897_, v_a_1898_, v_a_1899_);
lean_dec_ref(v_a_1898_);
return v_res_1900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1(){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1907_ = l_Lean_Fmt_fmtAttribute;
v___x_1908_ = ((lean_object*)(l_Lake_Formatters_fmtModuleFacetDecl___closed__1));
v___x_1909_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___closed__1));
v___x_1910_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtModuleFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1907_, v___x_1908_, v___x_1909_, v___x_1910_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___boxed(lean_object* v_a_1913_){
_start:
{
lean_object* v_res_1914_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1();
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageFacetDecl(lean_object* v_x_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1923_ = ((lean_object*)(l_Lake_Formatters_fmtPackageFacetDecl___closed__1));
lean_inc(v_x_1920_);
v___x_1924_ = l_Lean_Syntax_isOfKind(v_x_1920_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
lean_dec(v_x_1920_);
v___x_1925_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set(v___x_1926_, 1, v_a_1922_);
return v___x_1926_;
}
else
{
lean_object* v___x_1927_; lean_object* v___y_1929_; lean_object* v_attributes_x3f_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v_docComment_x3f_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___x_1963_; uint8_t v___x_1964_; 
v___x_1927_ = lean_unsigned_to_nat(0u);
v___x_1963_ = l_Lean_Syntax_getArg(v_x_1920_, v___x_1927_);
v___x_1964_ = l_Lean_Syntax_isNone(v___x_1963_);
if (v___x_1964_ == 0)
{
lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1965_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1963_);
v___x_1966_ = l_Lean_Syntax_matchesNull(v___x_1963_, v___x_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; lean_object* v___x_1968_; 
lean_dec(v___x_1963_);
lean_dec(v_x_1920_);
v___x_1967_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
lean_ctor_set(v___x_1968_, 1, v_a_1922_);
return v___x_1968_;
}
else
{
lean_object* v_docComment_x3f_1969_; lean_object* v___x_1970_; uint8_t v___x_1971_; 
v_docComment_x3f_1969_ = l_Lean_Syntax_getArg(v___x_1963_, v___x_1927_);
lean_dec(v___x_1963_);
v___x_1970_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_1969_);
v___x_1971_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
lean_dec(v_docComment_x3f_1969_);
lean_dec(v_x_1920_);
v___x_1972_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v_a_1922_);
return v___x_1973_;
}
else
{
lean_object* v___x_1974_; 
v___x_1974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1974_, 0, v_docComment_x3f_1969_);
v_docComment_x3f_1947_ = v___x_1974_;
v___y_1948_ = v_a_1921_;
v___y_1949_ = v_a_1922_;
goto v___jp_1946_;
}
}
}
else
{
lean_object* v___x_1975_; 
lean_dec(v___x_1963_);
v___x_1975_ = lean_box(0);
v_docComment_x3f_1947_ = v___x_1975_;
v___y_1948_ = v_a_1921_;
v___y_1949_ = v_a_1922_;
goto v___jp_1946_;
}
v___jp_1928_:
{
lean_object* v___x_1933_; lean_object* v_sig_1934_; lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1933_ = lean_unsigned_to_nat(3u);
v_sig_1934_ = l_Lean_Syntax_getArg(v_x_1920_, v___x_1933_);
v___x_1935_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__1));
lean_inc(v_sig_1934_);
v___x_1936_ = l_Lean_Syntax_isOfKind(v_sig_1934_, v___x_1935_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec(v_sig_1934_);
lean_dec(v_attributes_x3f_1930_);
lean_dec(v___y_1929_);
lean_dec(v_x_1920_);
v___x_1937_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
lean_ctor_set(v___x_1938_, 1, v___y_1932_);
return v___x_1938_;
}
else
{
lean_object* v___x_1939_; lean_object* v_packageFacetTk_1940_; lean_object* v___x_1941_; 
v___x_1939_ = lean_unsigned_to_nat(2u);
v_packageFacetTk_1940_ = l_Lean_Syntax_getArg(v_x_1920_, v___x_1939_);
lean_dec(v_x_1920_);
v___x_1941_ = l_Lake_Formatters_fmtWithBuildDeclSig(v_packageFacetTk_1940_, v_sig_1934_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_1941_) == 0)
{
lean_object* v_a_1942_; lean_object* v_a_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
lean_inc(v_a_1942_);
v_a_1943_ = lean_ctor_get(v___x_1941_, 1);
lean_inc(v_a_1943_);
lean_dec_ref_known(v___x_1941_, 2);
v___x_1944_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_1945_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_1929_, v_attributes_x3f_1930_, v___x_1944_, v_a_1942_, v___y_1931_, v_a_1943_);
return v___x_1945_;
}
else
{
lean_dec(v_attributes_x3f_1930_);
lean_dec(v___y_1929_);
return v___x_1941_;
}
}
}
v___jp_1946_:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; uint8_t v___x_1952_; 
v___x_1950_ = lean_unsigned_to_nat(1u);
v___x_1951_ = l_Lean_Syntax_getArg(v_x_1920_, v___x_1950_);
v___x_1952_ = l_Lean_Syntax_isNone(v___x_1951_);
if (v___x_1952_ == 0)
{
uint8_t v___x_1953_; 
lean_inc(v___x_1951_);
v___x_1953_ = l_Lean_Syntax_matchesNull(v___x_1951_, v___x_1950_);
if (v___x_1953_ == 0)
{
lean_object* v___x_1954_; lean_object* v___x_1955_; 
lean_dec(v___x_1951_);
lean_dec(v_docComment_x3f_1947_);
lean_dec(v_x_1920_);
v___x_1954_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
lean_ctor_set(v___x_1955_, 1, v___y_1949_);
return v___x_1955_;
}
else
{
lean_object* v_attributes_x3f_1956_; lean_object* v___x_1957_; uint8_t v___x_1958_; 
v_attributes_x3f_1956_ = l_Lean_Syntax_getArg(v___x_1951_, v___x_1927_);
lean_dec(v___x_1951_);
v___x_1957_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_1956_);
v___x_1958_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_1956_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_object* v___x_1959_; lean_object* v___x_1960_; 
lean_dec(v_attributes_x3f_1956_);
lean_dec(v_docComment_x3f_1947_);
lean_dec(v_x_1920_);
v___x_1959_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
lean_ctor_set(v___x_1960_, 1, v___y_1949_);
return v___x_1960_;
}
else
{
lean_object* v___x_1961_; 
v___x_1961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1961_, 0, v_attributes_x3f_1956_);
v___y_1929_ = v_docComment_x3f_1947_;
v_attributes_x3f_1930_ = v___x_1961_;
v___y_1931_ = v___y_1948_;
v___y_1932_ = v___y_1949_;
goto v___jp_1928_;
}
}
}
else
{
lean_object* v___x_1962_; 
lean_dec(v___x_1951_);
v___x_1962_ = lean_box(0);
v___y_1929_ = v_docComment_x3f_1947_;
v_attributes_x3f_1930_ = v___x_1962_;
v___y_1931_ = v___y_1948_;
v___y_1932_ = v___y_1949_;
goto v___jp_1928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageFacetDecl___boxed(lean_object* v_x_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lake_Formatters_fmtPackageFacetDecl(v_x_1976_, v_a_1977_, v_a_1978_);
lean_dec_ref(v_a_1977_);
return v_res_1979_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1(){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1986_ = l_Lean_Fmt_fmtAttribute;
v___x_1987_ = ((lean_object*)(l_Lake_Formatters_fmtPackageFacetDecl___closed__1));
v___x_1988_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___closed__1));
v___x_1989_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPackageFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1986_, v___x_1987_, v___x_1988_, v___x_1989_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___boxed(lean_object* v_a_1992_){
_start:
{
lean_object* v_res_1993_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1();
v_res_1993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1993_, 0, _res.v0);
}
return v_res_1993_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryFacetDecl(lean_object* v_x_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_){
_start:
{
lean_object* v___x_2002_; uint8_t v___x_2003_; 
v___x_2002_ = ((lean_object*)(l_Lake_Formatters_fmtLibraryFacetDecl___closed__1));
lean_inc(v_x_1999_);
v___x_2003_ = l_Lean_Syntax_isOfKind(v_x_1999_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
lean_dec(v_x_1999_);
v___x_2004_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2005_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
lean_ctor_set(v___x_2005_, 1, v_a_2001_);
return v___x_2005_;
}
else
{
lean_object* v___x_2006_; lean_object* v___y_2008_; lean_object* v_attributes_x3f_2009_; lean_object* v___y_2010_; lean_object* v___y_2011_; lean_object* v_docComment_x3f_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2006_ = lean_unsigned_to_nat(0u);
v___x_2042_ = l_Lean_Syntax_getArg(v_x_1999_, v___x_2006_);
v___x_2043_ = l_Lean_Syntax_isNone(v___x_2042_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2042_);
v___x_2045_ = l_Lean_Syntax_matchesNull(v___x_2042_, v___x_2044_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; 
lean_dec(v___x_2042_);
lean_dec(v_x_1999_);
v___x_2046_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2046_);
lean_ctor_set(v___x_2047_, 1, v_a_2001_);
return v___x_2047_;
}
else
{
lean_object* v_docComment_x3f_2048_; lean_object* v___x_2049_; uint8_t v___x_2050_; 
v_docComment_x3f_2048_ = l_Lean_Syntax_getArg(v___x_2042_, v___x_2006_);
lean_dec(v___x_2042_);
v___x_2049_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_2048_);
v___x_2050_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2048_, v___x_2049_);
if (v___x_2050_ == 0)
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
lean_dec(v_docComment_x3f_2048_);
lean_dec(v_x_1999_);
v___x_2051_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
lean_ctor_set(v___x_2052_, 1, v_a_2001_);
return v___x_2052_;
}
else
{
lean_object* v___x_2053_; 
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v_docComment_x3f_2048_);
v_docComment_x3f_2026_ = v___x_2053_;
v___y_2027_ = v_a_2000_;
v___y_2028_ = v_a_2001_;
goto v___jp_2025_;
}
}
}
else
{
lean_object* v___x_2054_; 
lean_dec(v___x_2042_);
v___x_2054_ = lean_box(0);
v_docComment_x3f_2026_ = v___x_2054_;
v___y_2027_ = v_a_2000_;
v___y_2028_ = v_a_2001_;
goto v___jp_2025_;
}
v___jp_2007_:
{
lean_object* v___x_2012_; lean_object* v_sig_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_2012_ = lean_unsigned_to_nat(3u);
v_sig_2013_ = l_Lean_Syntax_getArg(v_x_1999_, v___x_2012_);
v___x_2014_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__1));
lean_inc(v_sig_2013_);
v___x_2015_ = l_Lean_Syntax_isOfKind(v_sig_2013_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_dec(v_sig_2013_);
lean_dec(v_attributes_x3f_2009_);
lean_dec(v___y_2008_);
lean_dec(v_x_1999_);
v___x_2016_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
lean_ctor_set(v___x_2017_, 1, v___y_2011_);
return v___x_2017_;
}
else
{
lean_object* v___x_2018_; lean_object* v_libraryFacetTk_2019_; lean_object* v___x_2020_; 
v___x_2018_ = lean_unsigned_to_nat(2u);
v_libraryFacetTk_2019_ = l_Lean_Syntax_getArg(v_x_1999_, v___x_2018_);
lean_dec(v_x_1999_);
v___x_2020_ = l_Lake_Formatters_fmtWithBuildDeclSig(v_libraryFacetTk_2019_, v_sig_2013_, v___y_2010_, v___y_2011_);
if (lean_ptr_tag(v___x_2020_) == 0)
{
lean_object* v_a_2021_; lean_object* v_a_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; 
v_a_2021_ = lean_ctor_get(v___x_2020_, 0);
lean_inc(v_a_2021_);
v_a_2022_ = lean_ctor_get(v___x_2020_, 1);
lean_inc(v_a_2022_);
lean_dec_ref_known(v___x_2020_, 2);
v___x_2023_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_2024_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2008_, v_attributes_x3f_2009_, v___x_2023_, v_a_2021_, v___y_2010_, v_a_2022_);
return v___x_2024_;
}
else
{
lean_dec(v_attributes_x3f_2009_);
lean_dec(v___y_2008_);
return v___x_2020_;
}
}
}
v___jp_2025_:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; uint8_t v___x_2031_; 
v___x_2029_ = lean_unsigned_to_nat(1u);
v___x_2030_ = l_Lean_Syntax_getArg(v_x_1999_, v___x_2029_);
v___x_2031_ = l_Lean_Syntax_isNone(v___x_2030_);
if (v___x_2031_ == 0)
{
uint8_t v___x_2032_; 
lean_inc(v___x_2030_);
v___x_2032_ = l_Lean_Syntax_matchesNull(v___x_2030_, v___x_2029_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
lean_dec(v___x_2030_);
lean_dec(v_docComment_x3f_2026_);
lean_dec(v_x_1999_);
v___x_2033_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2033_);
lean_ctor_set(v___x_2034_, 1, v___y_2028_);
return v___x_2034_;
}
else
{
lean_object* v_attributes_x3f_2035_; lean_object* v___x_2036_; uint8_t v___x_2037_; 
v_attributes_x3f_2035_ = l_Lean_Syntax_getArg(v___x_2030_, v___x_2006_);
lean_dec(v___x_2030_);
v___x_2036_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_2035_);
v___x_2037_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2035_, v___x_2036_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
lean_dec(v_attributes_x3f_2035_);
lean_dec(v_docComment_x3f_2026_);
lean_dec(v_x_1999_);
v___x_2038_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2038_);
lean_ctor_set(v___x_2039_, 1, v___y_2028_);
return v___x_2039_;
}
else
{
lean_object* v___x_2040_; 
v___x_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2040_, 0, v_attributes_x3f_2035_);
v___y_2008_ = v_docComment_x3f_2026_;
v_attributes_x3f_2009_ = v___x_2040_;
v___y_2010_ = v___y_2027_;
v___y_2011_ = v___y_2028_;
goto v___jp_2007_;
}
}
}
else
{
lean_object* v___x_2041_; 
lean_dec(v___x_2030_);
v___x_2041_ = lean_box(0);
v___y_2008_ = v_docComment_x3f_2026_;
v_attributes_x3f_2009_ = v___x_2041_;
v___y_2010_ = v___y_2027_;
v___y_2011_ = v___y_2028_;
goto v___jp_2007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryFacetDecl___boxed(lean_object* v_x_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_){
_start:
{
lean_object* v_res_2058_; 
v_res_2058_ = l_Lake_Formatters_fmtLibraryFacetDecl(v_x_2055_, v_a_2056_, v_a_2057_);
lean_dec_ref(v_a_2056_);
return v_res_2058_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1(){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2065_ = l_Lean_Fmt_fmtAttribute;
v___x_2066_ = ((lean_object*)(l_Lake_Formatters_fmtLibraryFacetDecl___closed__1));
v___x_2067_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___closed__1));
v___x_2068_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtLibraryFacetDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2065_, v___x_2066_, v___x_2067_, v___x_2068_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___boxed(lean_object* v_a_2071_){
_start:
{
lean_object* v_res_2072_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1();
v_res_2072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2072_, 0, _res.v0);
}
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtTargetCommand(lean_object* v_x_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v___x_2081_; uint8_t v___x_2082_; 
v___x_2081_ = ((lean_object*)(l_Lake_Formatters_fmtTargetCommand___closed__1));
lean_inc(v_x_2078_);
v___x_2082_ = l_Lean_Syntax_isOfKind(v_x_2078_, v___x_2081_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
lean_dec(v_x_2078_);
v___x_2083_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
lean_ctor_set(v___x_2084_, 1, v_a_2080_);
return v___x_2084_;
}
else
{
lean_object* v___x_2085_; lean_object* v___y_2087_; lean_object* v_attributes_x3f_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v_docComment_x3f_2105_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___x_2121_; uint8_t v___x_2122_; 
v___x_2085_ = lean_unsigned_to_nat(0u);
v___x_2121_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2085_);
v___x_2122_ = l_Lean_Syntax_isNone(v___x_2121_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2121_);
v___x_2124_ = l_Lean_Syntax_matchesNull(v___x_2121_, v___x_2123_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
lean_dec(v___x_2121_);
lean_dec(v_x_2078_);
v___x_2125_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2125_);
lean_ctor_set(v___x_2126_, 1, v_a_2080_);
return v___x_2126_;
}
else
{
lean_object* v_docComment_x3f_2127_; lean_object* v___x_2128_; uint8_t v___x_2129_; 
v_docComment_x3f_2127_ = l_Lean_Syntax_getArg(v___x_2121_, v___x_2085_);
lean_dec(v___x_2121_);
v___x_2128_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_2127_);
v___x_2129_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2127_, v___x_2128_);
if (v___x_2129_ == 0)
{
lean_object* v___x_2130_; lean_object* v___x_2131_; 
lean_dec(v_docComment_x3f_2127_);
lean_dec(v_x_2078_);
v___x_2130_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
lean_ctor_set(v___x_2131_, 1, v_a_2080_);
return v___x_2131_;
}
else
{
lean_object* v___x_2132_; 
v___x_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2132_, 0, v_docComment_x3f_2127_);
v_docComment_x3f_2105_ = v___x_2132_;
v___y_2106_ = v_a_2079_;
v___y_2107_ = v_a_2080_;
goto v___jp_2104_;
}
}
}
else
{
lean_object* v___x_2133_; 
lean_dec(v___x_2121_);
v___x_2133_ = lean_box(0);
v_docComment_x3f_2105_ = v___x_2133_;
v___y_2106_ = v_a_2079_;
v___y_2107_ = v_a_2080_;
goto v___jp_2104_;
}
v___jp_2086_:
{
lean_object* v___x_2091_; lean_object* v_sig_2092_; lean_object* v___x_2093_; uint8_t v___x_2094_; 
v___x_2091_ = lean_unsigned_to_nat(3u);
v_sig_2092_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2091_);
v___x_2093_ = ((lean_object*)(l_Lake_Formatters_fmtWithBuildDeclSig___closed__1));
lean_inc(v_sig_2092_);
v___x_2094_ = l_Lean_Syntax_isOfKind(v_sig_2092_, v___x_2093_);
if (v___x_2094_ == 0)
{
lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_dec(v_sig_2092_);
lean_dec(v_attributes_x3f_2088_);
lean_dec(v___y_2087_);
lean_dec(v_x_2078_);
v___x_2095_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2096_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2095_);
lean_ctor_set(v___x_2096_, 1, v___y_2090_);
return v___x_2096_;
}
else
{
lean_object* v___x_2097_; lean_object* v_targetTk_2098_; lean_object* v___x_2099_; 
v___x_2097_ = lean_unsigned_to_nat(2u);
v_targetTk_2098_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2097_);
lean_dec(v_x_2078_);
v___x_2099_ = l_Lake_Formatters_fmtWithBuildDeclSig(v_targetTk_2098_, v_sig_2092_, v___y_2089_, v___y_2090_);
if (lean_ptr_tag(v___x_2099_) == 0)
{
lean_object* v_a_2100_; lean_object* v_a_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v_a_2100_ = lean_ctor_get(v___x_2099_, 0);
lean_inc(v_a_2100_);
v_a_2101_ = lean_ctor_get(v___x_2099_, 1);
lean_inc(v_a_2101_);
lean_dec_ref_known(v___x_2099_, 2);
v___x_2102_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_2103_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2087_, v_attributes_x3f_2088_, v___x_2102_, v_a_2100_, v___y_2089_, v_a_2101_);
return v___x_2103_;
}
else
{
lean_dec(v_attributes_x3f_2088_);
lean_dec(v___y_2087_);
return v___x_2099_;
}
}
}
v___jp_2104_:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v___x_2110_; 
v___x_2108_ = lean_unsigned_to_nat(1u);
v___x_2109_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2108_);
v___x_2110_ = l_Lean_Syntax_isNone(v___x_2109_);
if (v___x_2110_ == 0)
{
uint8_t v___x_2111_; 
lean_inc(v___x_2109_);
v___x_2111_ = l_Lean_Syntax_matchesNull(v___x_2109_, v___x_2108_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2112_; lean_object* v___x_2113_; 
lean_dec(v___x_2109_);
lean_dec(v_docComment_x3f_2105_);
lean_dec(v_x_2078_);
v___x_2112_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2112_);
lean_ctor_set(v___x_2113_, 1, v___y_2107_);
return v___x_2113_;
}
else
{
lean_object* v_attributes_x3f_2114_; lean_object* v___x_2115_; uint8_t v___x_2116_; 
v_attributes_x3f_2114_ = l_Lean_Syntax_getArg(v___x_2109_, v___x_2085_);
lean_dec(v___x_2109_);
v___x_2115_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_2114_);
v___x_2116_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2114_, v___x_2115_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_dec(v_attributes_x3f_2114_);
lean_dec(v_docComment_x3f_2105_);
lean_dec(v_x_2078_);
v___x_2117_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
lean_ctor_set(v___x_2118_, 1, v___y_2107_);
return v___x_2118_;
}
else
{
lean_object* v___x_2119_; 
v___x_2119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2119_, 0, v_attributes_x3f_2114_);
v___y_2087_ = v_docComment_x3f_2105_;
v_attributes_x3f_2088_ = v___x_2119_;
v___y_2089_ = v___y_2106_;
v___y_2090_ = v___y_2107_;
goto v___jp_2086_;
}
}
}
else
{
lean_object* v___x_2120_; 
lean_dec(v___x_2109_);
v___x_2120_ = lean_box(0);
v___y_2087_ = v_docComment_x3f_2105_;
v_attributes_x3f_2088_ = v___x_2120_;
v___y_2089_ = v___y_2106_;
v___y_2090_ = v___y_2107_;
goto v___jp_2086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtTargetCommand___boxed(lean_object* v_x_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v_res_2137_; 
v_res_2137_ = l_Lake_Formatters_fmtTargetCommand(v_x_2134_, v_a_2135_, v_a_2136_);
lean_dec_ref(v_a_2135_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1(){
_start:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2144_ = l_Lean_Fmt_fmtAttribute;
v___x_2145_ = ((lean_object*)(l_Lake_Formatters_fmtTargetCommand___closed__1));
v___x_2146_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___closed__1));
v___x_2147_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtTargetCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2144_, v___x_2145_, v___x_2146_, v___x_2147_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___boxed(lean_object* v_a_2150_){
_start:
{
lean_object* v_res_2151_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1();
v_res_2151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2151_, 0, _res.v0);
}
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtExternLibCommand(lean_object* v_x_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_){
_start:
{
lean_object* v___x_2165_; uint8_t v___x_2166_; 
v___x_2165_ = ((lean_object*)(l_Lake_Formatters_fmtExternLibCommand___closed__1));
lean_inc(v_x_2162_);
v___x_2166_ = l_Lean_Syntax_isOfKind(v_x_2162_, v___x_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; lean_object* v___x_2168_; 
lean_dec(v_x_2162_);
v___x_2167_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2167_);
lean_ctor_set(v___x_2168_, 1, v_a_2164_);
return v___x_2168_;
}
else
{
lean_object* v___x_2169_; lean_object* v___y_2171_; lean_object* v___y_2172_; lean_object* v___y_2173_; lean_object* v___y_2174_; lean_object* v___y_2175_; lean_object* v___y_2176_; lean_object* v___y_2177_; lean_object* v___y_2178_; lean_object* v_whereDecls_x3f_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v_binder_x3f_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v_attributes_x3f_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v_docComment_x3f_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___x_2287_; uint8_t v___x_2288_; 
v___x_2169_ = lean_unsigned_to_nat(0u);
v___x_2287_ = l_Lean_Syntax_getArg(v_x_2162_, v___x_2169_);
v___x_2288_ = l_Lean_Syntax_isNone(v___x_2287_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2289_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2287_);
v___x_2290_ = l_Lean_Syntax_matchesNull(v___x_2287_, v___x_2289_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec(v___x_2287_);
lean_dec(v_x_2162_);
v___x_2291_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2292_, 0, v___x_2291_);
lean_ctor_set(v___x_2292_, 1, v_a_2164_);
return v___x_2292_;
}
else
{
lean_object* v_docComment_x3f_2293_; lean_object* v___x_2294_; uint8_t v___x_2295_; 
v_docComment_x3f_2293_ = l_Lean_Syntax_getArg(v___x_2287_, v___x_2169_);
lean_dec(v___x_2287_);
v___x_2294_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_2293_);
v___x_2295_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2293_, v___x_2294_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; lean_object* v___x_2297_; 
lean_dec(v_docComment_x3f_2293_);
lean_dec(v_x_2162_);
v___x_2296_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2296_);
lean_ctor_set(v___x_2297_, 1, v_a_2164_);
return v___x_2297_;
}
else
{
lean_object* v___x_2298_; 
v___x_2298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2298_, 0, v_docComment_x3f_2293_);
v_docComment_x3f_2271_ = v___x_2298_;
v___y_2272_ = v_a_2163_;
v___y_2273_ = v_a_2164_;
goto v___jp_2270_;
}
}
}
else
{
lean_object* v___x_2299_; 
lean_dec(v___x_2287_);
v___x_2299_ = lean_box(0);
v_docComment_x3f_2271_ = v___x_2299_;
v___y_2272_ = v_a_2163_;
v___y_2273_ = v_a_2164_;
goto v___jp_2270_;
}
v___jp_2170_:
{
lean_object* v___x_2182_; 
v___x_2182_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(v___y_2177_, v___y_2181_);
if (lean_ptr_tag(v___x_2182_) == 0)
{
lean_object* v_a_2183_; lean_object* v_a_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; 
v_a_2183_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_a_2183_);
v_a_2184_ = lean_ctor_get(v___x_2182_, 1);
lean_inc(v_a_2184_);
lean_dec_ref_known(v___x_2182_, 2);
v___x_2185_ = lean_box(0);
v___x_2186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2186_, 0, v___y_2172_);
v___x_2187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2187_, 0, v___y_2175_);
v___x_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2188_, 0, v___y_2171_);
v___x_2189_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_2174_, v___x_2185_, v___x_2186_, v_a_2183_, v___x_2185_, v___x_2185_, v___x_2187_, v___y_2173_, v___x_2188_, v_whereDecls_x3f_2179_, v___y_2180_, v_a_2184_);
if (lean_ptr_tag(v___x_2189_) == 0)
{
lean_object* v_a_2190_; lean_object* v_a_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v_a_2190_ = lean_ctor_get(v___x_2189_, 0);
lean_inc(v_a_2190_);
v_a_2191_ = lean_ctor_get(v___x_2189_, 1);
lean_inc(v_a_2191_);
lean_dec_ref_known(v___x_2189_, 2);
v___x_2192_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_2193_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2176_, v___y_2178_, v___x_2192_, v_a_2190_, v___y_2180_, v_a_2191_);
return v___x_2193_;
}
else
{
lean_dec(v___y_2178_);
lean_dec(v___y_2176_);
return v___x_2189_;
}
}
else
{
lean_object* v_a_2194_; lean_object* v_a_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2202_; 
lean_dec(v_whereDecls_x3f_2179_);
lean_dec(v___y_2178_);
lean_dec(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec(v___y_2171_);
v_a_2194_ = lean_ctor_get(v___x_2182_, 0);
v_a_2195_ = lean_ctor_get(v___x_2182_, 1);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___x_2182_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2197_ = v___x_2182_;
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_a_2195_);
lean_inc(v_a_2194_);
lean_dec(v___x_2182_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2200_; 
if (v_isShared_2198_ == 0)
{
v___x_2200_ = v___x_2197_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v_a_2194_);
lean_ctor_set(v_reuseFailAlloc_2201_, 1, v_a_2195_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
v___jp_2203_:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; uint8_t v___x_2217_; 
v___x_2215_ = l_Lean_Syntax_getArg(v___y_2207_, v___y_2205_);
lean_dec(v___y_2207_);
v___x_2216_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__5));
lean_inc(v___x_2215_);
v___x_2217_ = l_Lean_Syntax_isOfKind(v___x_2215_, v___x_2216_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
lean_dec(v___x_2215_);
lean_dec(v_binder_x3f_2212_);
lean_dec(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec(v___y_2206_);
lean_dec(v___y_2204_);
v___x_2218_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
lean_ctor_set(v___x_2219_, 1, v___y_2214_);
return v___x_2219_;
}
else
{
lean_object* v_terminationSuffix_2220_; lean_object* v___x_2221_; uint8_t v___x_2222_; 
v_terminationSuffix_2220_ = l_Lean_Syntax_getArg(v___x_2215_, v___y_2205_);
v___x_2221_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_2220_);
v___x_2222_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_2220_, v___x_2221_);
if (v___x_2222_ == 0)
{
lean_object* v___x_2223_; lean_object* v___x_2224_; 
lean_dec(v_terminationSuffix_2220_);
lean_dec(v___x_2215_);
lean_dec(v_binder_x3f_2212_);
lean_dec(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec(v___y_2206_);
lean_dec(v___y_2204_);
v___x_2223_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2223_);
lean_ctor_set(v___x_2224_, 1, v___y_2214_);
return v___x_2224_;
}
else
{
lean_object* v_colonEqTk_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v_colonEqTk_2225_ = l_Lean_Syntax_getArg(v___x_2215_, v___x_2169_);
v___x_2226_ = l_Lean_Syntax_getArg(v___x_2215_, v___y_2208_);
v___x_2227_ = l_Lean_Syntax_getArg(v___x_2215_, v___y_2211_);
lean_dec(v___x_2215_);
v___x_2228_ = l_Lean_Syntax_isNone(v___x_2227_);
if (v___x_2228_ == 0)
{
uint8_t v___x_2229_; 
lean_inc(v___x_2227_);
v___x_2229_ = l_Lean_Syntax_matchesNull(v___x_2227_, v___y_2208_);
if (v___x_2229_ == 0)
{
lean_object* v___x_2230_; lean_object* v___x_2231_; 
lean_dec(v___x_2227_);
lean_dec(v___x_2226_);
lean_dec(v_colonEqTk_2225_);
lean_dec(v_terminationSuffix_2220_);
lean_dec(v_binder_x3f_2212_);
lean_dec(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec(v___y_2206_);
lean_dec(v___y_2204_);
v___x_2230_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2230_);
lean_ctor_set(v___x_2231_, 1, v___y_2214_);
return v___x_2231_;
}
else
{
lean_object* v_whereDecls_x3f_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; 
v_whereDecls_x3f_2232_ = l_Lean_Syntax_getArg(v___x_2227_, v___x_2169_);
lean_dec(v___x_2227_);
v___x_2233_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2232_);
v___x_2234_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2232_, v___x_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec(v_whereDecls_x3f_2232_);
lean_dec(v___x_2226_);
lean_dec(v_colonEqTk_2225_);
lean_dec(v_terminationSuffix_2220_);
lean_dec(v_binder_x3f_2212_);
lean_dec(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec(v___y_2206_);
lean_dec(v___y_2204_);
v___x_2235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_ctor_set(v___x_2236_, 1, v___y_2214_);
return v___x_2236_;
}
else
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2237_, 0, v_whereDecls_x3f_2232_);
v___y_2171_ = v_terminationSuffix_2220_;
v___y_2172_ = v___y_2204_;
v___y_2173_ = v___x_2226_;
v___y_2174_ = v___y_2206_;
v___y_2175_ = v_colonEqTk_2225_;
v___y_2176_ = v___y_2209_;
v___y_2177_ = v_binder_x3f_2212_;
v___y_2178_ = v___y_2210_;
v_whereDecls_x3f_2179_ = v___x_2237_;
v___y_2180_ = v___y_2213_;
v___y_2181_ = v___y_2214_;
goto v___jp_2170_;
}
}
}
else
{
lean_object* v___x_2238_; 
lean_dec(v___x_2227_);
v___x_2238_ = lean_box(0);
v___y_2171_ = v_terminationSuffix_2220_;
v___y_2172_ = v___y_2204_;
v___y_2173_ = v___x_2226_;
v___y_2174_ = v___y_2206_;
v___y_2175_ = v_colonEqTk_2225_;
v___y_2176_ = v___y_2209_;
v___y_2177_ = v_binder_x3f_2212_;
v___y_2178_ = v___y_2210_;
v_whereDecls_x3f_2179_ = v___x_2238_;
v___y_2180_ = v___y_2213_;
v___y_2181_ = v___y_2214_;
goto v___jp_2170_;
}
}
}
}
v___jp_2239_:
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; uint8_t v___x_2248_; 
v___x_2245_ = lean_unsigned_to_nat(3u);
v___x_2246_ = l_Lean_Syntax_getArg(v_x_2162_, v___x_2245_);
v___x_2247_ = ((lean_object*)(l_Lake_Formatters_fmtExternLibCommand___closed__3));
lean_inc(v___x_2246_);
v___x_2248_ = l_Lean_Syntax_isOfKind(v___x_2246_, v___x_2247_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_dec(v___x_2246_);
lean_dec(v_attributes_x3f_2242_);
lean_dec(v___y_2241_);
lean_dec(v_x_2162_);
v___x_2249_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2249_);
lean_ctor_set(v___x_2250_, 1, v___y_2244_);
return v___x_2250_;
}
else
{
lean_object* v___x_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v___x_2251_ = l_Lean_Syntax_getArg(v___x_2246_, v___x_2169_);
v___x_2252_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v___x_2251_);
v___x_2253_ = l_Lean_Syntax_isOfKind(v___x_2251_, v___x_2252_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2255_; 
lean_dec(v___x_2251_);
lean_dec(v___x_2246_);
lean_dec(v_attributes_x3f_2242_);
lean_dec(v___y_2241_);
lean_dec(v_x_2162_);
v___x_2254_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
lean_ctor_set(v___x_2255_, 1, v___y_2244_);
return v___x_2255_;
}
else
{
lean_object* v___x_2256_; lean_object* v_externLibTk_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; 
v___x_2256_ = lean_unsigned_to_nat(2u);
v_externLibTk_2257_ = l_Lean_Syntax_getArg(v_x_2162_, v___x_2256_);
lean_dec(v_x_2162_);
v___x_2258_ = l_Lean_Syntax_getArg(v___x_2246_, v___y_2240_);
v___x_2259_ = l_Lean_Syntax_isNone(v___x_2258_);
if (v___x_2259_ == 0)
{
uint8_t v___x_2260_; 
lean_inc(v___x_2258_);
v___x_2260_ = l_Lean_Syntax_matchesNull(v___x_2258_, v___y_2240_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; lean_object* v___x_2262_; 
lean_dec(v___x_2258_);
lean_dec(v_externLibTk_2257_);
lean_dec(v___x_2251_);
lean_dec(v___x_2246_);
lean_dec(v_attributes_x3f_2242_);
lean_dec(v___y_2241_);
v___x_2261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
lean_ctor_set(v___x_2262_, 1, v___y_2244_);
return v___x_2262_;
}
else
{
lean_object* v_binder_x3f_2263_; lean_object* v___x_2264_; uint8_t v___x_2265_; 
v_binder_x3f_2263_ = l_Lean_Syntax_getArg(v___x_2258_, v___x_2169_);
lean_dec(v___x_2258_);
v___x_2264_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__13));
lean_inc(v_binder_x3f_2263_);
v___x_2265_ = l_Lean_Syntax_isOfKind(v_binder_x3f_2263_, v___x_2264_);
if (v___x_2265_ == 0)
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
lean_dec(v_binder_x3f_2263_);
lean_dec(v_externLibTk_2257_);
lean_dec(v___x_2251_);
lean_dec(v___x_2246_);
lean_dec(v_attributes_x3f_2242_);
lean_dec(v___y_2241_);
v___x_2266_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2266_);
lean_ctor_set(v___x_2267_, 1, v___y_2244_);
return v___x_2267_;
}
else
{
lean_object* v___x_2268_; 
v___x_2268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2268_, 0, v_binder_x3f_2263_);
v___y_2204_ = v___x_2251_;
v___y_2205_ = v___x_2256_;
v___y_2206_ = v_externLibTk_2257_;
v___y_2207_ = v___x_2246_;
v___y_2208_ = v___y_2240_;
v___y_2209_ = v___y_2241_;
v___y_2210_ = v_attributes_x3f_2242_;
v___y_2211_ = v___x_2245_;
v_binder_x3f_2212_ = v___x_2268_;
v___y_2213_ = v___y_2243_;
v___y_2214_ = v___y_2244_;
goto v___jp_2203_;
}
}
}
else
{
lean_object* v___x_2269_; 
lean_dec(v___x_2258_);
v___x_2269_ = lean_box(0);
v___y_2204_ = v___x_2251_;
v___y_2205_ = v___x_2256_;
v___y_2206_ = v_externLibTk_2257_;
v___y_2207_ = v___x_2246_;
v___y_2208_ = v___y_2240_;
v___y_2209_ = v___y_2241_;
v___y_2210_ = v_attributes_x3f_2242_;
v___y_2211_ = v___x_2245_;
v_binder_x3f_2212_ = v___x_2269_;
v___y_2213_ = v___y_2243_;
v___y_2214_ = v___y_2244_;
goto v___jp_2203_;
}
}
}
}
v___jp_2270_:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2274_ = lean_unsigned_to_nat(1u);
v___x_2275_ = l_Lean_Syntax_getArg(v_x_2162_, v___x_2274_);
v___x_2276_ = l_Lean_Syntax_isNone(v___x_2275_);
if (v___x_2276_ == 0)
{
uint8_t v___x_2277_; 
lean_inc(v___x_2275_);
v___x_2277_ = l_Lean_Syntax_matchesNull(v___x_2275_, v___x_2274_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v___x_2279_; 
lean_dec(v___x_2275_);
lean_dec(v_docComment_x3f_2271_);
lean_dec(v_x_2162_);
v___x_2278_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
lean_ctor_set(v___x_2279_, 1, v___y_2273_);
return v___x_2279_;
}
else
{
lean_object* v_attributes_x3f_2280_; lean_object* v___x_2281_; uint8_t v___x_2282_; 
v_attributes_x3f_2280_ = l_Lean_Syntax_getArg(v___x_2275_, v___x_2169_);
lean_dec(v___x_2275_);
v___x_2281_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_2280_);
v___x_2282_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2280_, v___x_2281_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; lean_object* v___x_2284_; 
lean_dec(v_attributes_x3f_2280_);
lean_dec(v_docComment_x3f_2271_);
lean_dec(v_x_2162_);
v___x_2283_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
lean_ctor_set(v___x_2284_, 1, v___y_2273_);
return v___x_2284_;
}
else
{
lean_object* v___x_2285_; 
v___x_2285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2285_, 0, v_attributes_x3f_2280_);
v___y_2240_ = v___x_2274_;
v___y_2241_ = v_docComment_x3f_2271_;
v_attributes_x3f_2242_ = v___x_2285_;
v___y_2243_ = v___y_2272_;
v___y_2244_ = v___y_2273_;
goto v___jp_2239_;
}
}
}
else
{
lean_object* v___x_2286_; 
lean_dec(v___x_2275_);
v___x_2286_ = lean_box(0);
v___y_2240_ = v___x_2274_;
v___y_2241_ = v_docComment_x3f_2271_;
v_attributes_x3f_2242_ = v___x_2286_;
v___y_2243_ = v___y_2272_;
v___y_2244_ = v___y_2273_;
goto v___jp_2239_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtExternLibCommand___boxed(lean_object* v_x_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l_Lake_Formatters_fmtExternLibCommand(v_x_2300_, v_a_2301_, v_a_2302_);
lean_dec_ref(v_a_2301_);
return v_res_2303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1(){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; 
v___x_2310_ = l_Lean_Fmt_fmtAttribute;
v___x_2311_ = ((lean_object*)(l_Lake_Formatters_fmtExternLibCommand___closed__1));
v___x_2312_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___closed__1));
v___x_2313_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtExternLibCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2310_, v___x_2311_, v___x_2312_, v___x_2313_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___boxed(lean_object* v_a_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1();
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCacheServiceCommand(lean_object* v_x_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2356_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__1));
lean_inc(v_x_2353_);
v___x_2357_ = l_Lean_Syntax_isOfKind(v_x_2353_, v___x_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; lean_object* v___x_2359_; 
lean_dec(v_x_2353_);
v___x_2358_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2358_);
lean_ctor_set(v___x_2359_, 1, v_a_2355_);
return v___x_2359_;
}
else
{
lean_object* v___x_2360_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2378_; lean_object* v___y_2379_; lean_object* v___y_2380_; lean_object* v___y_2381_; lean_object* v___y_2382_; lean_object* v___y_2383_; lean_object* v_whereDecls_x3f_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v_whereDecls_x3f_2421_; lean_object* v___y_2422_; lean_object* v___y_2423_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v_whereDecls_x3f_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2473_; lean_object* v___y_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v___y_2478_; lean_object* v_name_x3f_2479_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v_attributes_x3f_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v_docComment_x3f_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___x_2595_; uint8_t v___x_2596_; 
v___x_2360_ = lean_unsigned_to_nat(0u);
v___x_2595_ = l_Lean_Syntax_getArg(v_x_2353_, v___x_2360_);
v___x_2596_ = l_Lean_Syntax_isNone(v___x_2595_);
if (v___x_2596_ == 0)
{
lean_object* v___x_2597_; uint8_t v___x_2598_; 
v___x_2597_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2595_);
v___x_2598_ = l_Lean_Syntax_matchesNull(v___x_2595_, v___x_2597_);
if (v___x_2598_ == 0)
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
lean_dec(v___x_2595_);
lean_dec(v_x_2353_);
v___x_2599_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
lean_ctor_set(v___x_2600_, 1, v_a_2355_);
return v___x_2600_;
}
else
{
lean_object* v_docComment_x3f_2601_; lean_object* v___x_2602_; uint8_t v___x_2603_; 
v_docComment_x3f_2601_ = l_Lean_Syntax_getArg(v___x_2595_, v___x_2360_);
lean_dec(v___x_2595_);
v___x_2602_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_2601_);
v___x_2603_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2601_, v___x_2602_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
lean_dec(v_docComment_x3f_2601_);
lean_dec(v_x_2353_);
v___x_2604_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2604_);
lean_ctor_set(v___x_2605_, 1, v_a_2355_);
return v___x_2605_;
}
else
{
lean_object* v___x_2606_; 
v___x_2606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2606_, 0, v_docComment_x3f_2601_);
v_docComment_x3f_2579_ = v___x_2606_;
v___y_2580_ = v_a_2354_;
v___y_2581_ = v_a_2355_;
goto v___jp_2578_;
}
}
}
else
{
lean_object* v___x_2607_; 
lean_dec(v___x_2595_);
v___x_2607_ = lean_box(0);
v_docComment_x3f_2579_ = v___x_2607_;
v___y_2580_ = v_a_2354_;
v___y_2581_ = v_a_2355_;
goto v___jp_2578_;
}
v___jp_2361_:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
lean_inc_n(v___y_2367_, 2);
v___x_2373_ = l_Lean_Fmt_fmtWhereDeclaration(v___y_2363_, v___y_2367_, v___y_2371_, v___x_2372_, v___y_2367_, v___y_2367_, v___y_2369_, v___y_2362_, v___y_2366_, v___y_2370_, v___y_2368_);
if (lean_ptr_tag(v___x_2373_) == 0)
{
lean_object* v_a_2374_; lean_object* v_a_2375_; lean_object* v___x_2376_; 
v_a_2374_ = lean_ctor_get(v___x_2373_, 0);
lean_inc(v_a_2374_);
v_a_2375_ = lean_ctor_get(v___x_2373_, 1);
lean_inc(v_a_2375_);
lean_dec_ref_known(v___x_2373_, 2);
v___x_2376_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2364_, v___y_2365_, v___x_2372_, v_a_2374_, v___y_2370_, v_a_2375_);
return v___x_2376_;
}
else
{
lean_dec(v___y_2365_);
lean_dec(v___y_2364_);
return v___x_2373_;
}
}
v___jp_2377_:
{
lean_object* v_fields_2387_; lean_object* v___x_2388_; 
v_fields_2387_ = l_Lean_Syntax_getArgs(v___y_2379_);
lean_dec(v___y_2379_);
v___x_2388_ = lean_box(0);
if (!lean_is_scalar(v___y_2378_))
{
lean_object* v_val_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2396_; 
v_val_2389_ = lean_ctor_get(v___y_2378_, 0);
v_isSharedCheck_2396_ = !lean_is_exclusive(v___y_2378_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2391_ = v___y_2378_;
v_isShared_2392_ = v_isSharedCheck_2396_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_val_2389_);
lean_dec(v___y_2378_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2396_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2394_; 
if (v_isShared_2392_ == 0)
{
v___x_2394_ = v___x_2391_;
goto v_reusejp_2393_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v_val_2389_);
v___x_2394_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2393_;
}
v_reusejp_2393_:
{
v___y_2362_ = v_fields_2387_;
v___y_2363_ = v___y_2380_;
v___y_2364_ = v___y_2381_;
v___y_2365_ = v___y_2382_;
v___y_2366_ = v_whereDecls_x3f_2384_;
v___y_2367_ = v___x_2388_;
v___y_2368_ = v___y_2386_;
v___y_2369_ = v___y_2383_;
v___y_2370_ = v___y_2385_;
v___y_2371_ = v___x_2394_;
goto v___jp_2361_;
}
}
}
else
{
v___y_2362_ = v_fields_2387_;
v___y_2363_ = v___y_2380_;
v___y_2364_ = v___y_2381_;
v___y_2365_ = v___y_2382_;
v___y_2366_ = v_whereDecls_x3f_2384_;
v___y_2367_ = v___x_2388_;
v___y_2368_ = v___y_2386_;
v___y_2369_ = v___y_2383_;
v___y_2370_ = v___y_2385_;
v___y_2371_ = v___x_2388_;
goto v___jp_2361_;
}
}
v___jp_2397_:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2408_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
v___x_2409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___y_2406_);
lean_inc_n(v___y_2405_, 2);
v___x_2410_ = l_Lean_Fmt_fmtMatchDeclaration(v___y_2402_, v___y_2405_, v___y_2407_, v___x_2408_, v___y_2405_, v___y_2405_, v___y_2398_, v___x_2409_, v___y_2399_, v___y_2401_, v___y_2400_);
if (lean_ptr_tag(v___x_2410_) == 0)
{
lean_object* v_a_2411_; lean_object* v_a_2412_; lean_object* v___x_2413_; 
v_a_2411_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_a_2411_);
v_a_2412_ = lean_ctor_get(v___x_2410_, 1);
lean_inc(v_a_2412_);
lean_dec_ref_known(v___x_2410_, 2);
v___x_2413_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2403_, v___y_2404_, v___x_2408_, v_a_2411_, v___y_2401_, v_a_2412_);
return v___x_2413_;
}
else
{
lean_dec(v___y_2404_);
lean_dec(v___y_2403_);
return v___x_2410_;
}
}
v___jp_2414_:
{
lean_object* v___x_2424_; 
v___x_2424_ = lean_box(0);
if (!lean_is_scalar(v___y_2415_))
{
lean_object* v_val_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2432_; 
v_val_2425_ = lean_ctor_get(v___y_2415_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___y_2415_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2427_ = v___y_2415_;
v_isShared_2428_ = v_isSharedCheck_2432_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_val_2425_);
lean_dec(v___y_2415_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2432_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v___x_2430_; 
if (v_isShared_2428_ == 0)
{
v___x_2430_ = v___x_2427_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_val_2425_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
v___y_2398_ = v___y_2416_;
v___y_2399_ = v_whereDecls_x3f_2421_;
v___y_2400_ = v___y_2423_;
v___y_2401_ = v___y_2422_;
v___y_2402_ = v___y_2417_;
v___y_2403_ = v___y_2418_;
v___y_2404_ = v___y_2419_;
v___y_2405_ = v___x_2424_;
v___y_2406_ = v___y_2420_;
v___y_2407_ = v___x_2430_;
goto v___jp_2397_;
}
}
}
else
{
v___y_2398_ = v___y_2416_;
v___y_2399_ = v_whereDecls_x3f_2421_;
v___y_2400_ = v___y_2423_;
v___y_2401_ = v___y_2422_;
v___y_2402_ = v___y_2417_;
v___y_2403_ = v___y_2418_;
v___y_2404_ = v___y_2419_;
v___y_2405_ = v___x_2424_;
v___y_2406_ = v___y_2420_;
v___y_2407_ = v___x_2424_;
goto v___jp_2397_;
}
}
v___jp_2433_:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2445_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__2));
v___x_2446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2446_, 0, v___y_2442_);
v___x_2447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2447_, 0, v___y_2436_);
lean_inc_n(v___y_2441_, 2);
v___x_2448_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_2438_, v___y_2441_, v___y_2444_, v___x_2445_, v___y_2441_, v___y_2441_, v___x_2446_, v___y_2435_, v___x_2447_, v___y_2437_, v___y_2443_, v___y_2434_);
if (lean_ptr_tag(v___x_2448_) == 0)
{
lean_object* v_a_2449_; lean_object* v_a_2450_; lean_object* v___x_2451_; 
v_a_2449_ = lean_ctor_get(v___x_2448_, 0);
lean_inc(v_a_2449_);
v_a_2450_ = lean_ctor_get(v___x_2448_, 1);
lean_inc(v_a_2450_);
lean_dec_ref_known(v___x_2448_, 2);
v___x_2451_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2439_, v___y_2440_, v___x_2445_, v_a_2449_, v___y_2443_, v_a_2450_);
return v___x_2451_;
}
else
{
lean_dec(v___y_2440_);
lean_dec(v___y_2439_);
return v___x_2448_;
}
}
v___jp_2452_:
{
lean_object* v___x_2463_; 
v___x_2463_ = lean_box(0);
if (!lean_is_scalar(v___y_2453_))
{
lean_object* v_val_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2471_; 
v_val_2464_ = lean_ctor_get(v___y_2453_, 0);
v_isSharedCheck_2471_ = !lean_is_exclusive(v___y_2453_);
if (v_isSharedCheck_2471_ == 0)
{
v___x_2466_ = v___y_2453_;
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_val_2464_);
lean_dec(v___y_2453_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___x_2469_; 
if (v_isShared_2467_ == 0)
{
v___x_2469_ = v___x_2466_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_val_2464_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
v___y_2434_ = v___y_2462_;
v___y_2435_ = v___y_2455_;
v___y_2436_ = v___y_2454_;
v___y_2437_ = v_whereDecls_x3f_2460_;
v___y_2438_ = v___y_2456_;
v___y_2439_ = v___y_2457_;
v___y_2440_ = v___y_2458_;
v___y_2441_ = v___x_2463_;
v___y_2442_ = v___y_2459_;
v___y_2443_ = v___y_2461_;
v___y_2444_ = v___x_2469_;
goto v___jp_2433_;
}
}
}
else
{
v___y_2434_ = v___y_2462_;
v___y_2435_ = v___y_2455_;
v___y_2436_ = v___y_2454_;
v___y_2437_ = v_whereDecls_x3f_2460_;
v___y_2438_ = v___y_2456_;
v___y_2439_ = v___y_2457_;
v___y_2440_ = v___y_2458_;
v___y_2441_ = v___x_2463_;
v___y_2442_ = v___y_2459_;
v___y_2443_ = v___y_2461_;
v___y_2444_ = v___x_2463_;
goto v___jp_2433_;
}
}
v___jp_2472_:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v___x_2482_ = lean_unsigned_to_nat(4u);
v___x_2483_ = l_Lean_Syntax_getArg(v_x_2353_, v___x_2482_);
lean_dec(v_x_2353_);
v___x_2484_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__5));
lean_inc(v___x_2483_);
v___x_2485_ = l_Lean_Syntax_isOfKind(v___x_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; uint8_t v___x_2487_; 
v___x_2486_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__3));
lean_inc(v___x_2483_);
v___x_2487_ = l_Lean_Syntax_isOfKind(v___x_2483_, v___x_2486_);
if (v___x_2487_ == 0)
{
lean_object* v___x_2488_; uint8_t v___x_2489_; 
v___x_2488_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__5));
lean_inc(v___x_2483_);
v___x_2489_ = l_Lean_Syntax_isOfKind(v___x_2483_, v___x_2488_);
if (v___x_2489_ == 0)
{
lean_object* v___x_2490_; lean_object* v___x_2491_; 
lean_dec(v___x_2483_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2490_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2490_);
lean_ctor_set(v___x_2491_, 1, v___y_2481_);
return v___x_2491_;
}
else
{
lean_object* v___x_2492_; lean_object* v___x_2493_; uint8_t v___x_2494_; 
v___x_2492_ = l_Lean_Syntax_getArg(v___x_2483_, v___y_2474_);
v___x_2493_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__7));
lean_inc(v___x_2492_);
v___x_2494_ = l_Lean_Syntax_isOfKind(v___x_2492_, v___x_2493_);
if (v___x_2494_ == 0)
{
lean_object* v___x_2495_; lean_object* v___x_2496_; 
lean_dec(v___x_2492_);
lean_dec(v___x_2483_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2495_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
lean_ctor_set(v___x_2496_, 1, v___y_2481_);
return v___x_2496_;
}
else
{
lean_object* v_whereTk_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v_whereTk_2497_ = l_Lean_Syntax_getArg(v___x_2483_, v___x_2360_);
v___x_2498_ = l_Lean_Syntax_getArg(v___x_2492_, v___x_2360_);
lean_dec(v___x_2492_);
v___x_2499_ = l_Lean_Syntax_getArg(v___x_2483_, v___y_2478_);
lean_dec(v___x_2483_);
v___x_2500_ = l_Lean_Syntax_isNone(v___x_2499_);
if (v___x_2500_ == 0)
{
uint8_t v___x_2501_; 
lean_inc(v___x_2499_);
v___x_2501_ = l_Lean_Syntax_matchesNull(v___x_2499_, v___y_2474_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_whereTk_2497_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2502_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v___y_2481_);
return v___x_2503_;
}
else
{
lean_object* v_whereDecls_x3f_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v_whereDecls_x3f_2504_ = l_Lean_Syntax_getArg(v___x_2499_, v___x_2360_);
lean_dec(v___x_2499_);
v___x_2505_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2504_);
v___x_2506_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2504_, v___x_2505_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
lean_dec(v_whereDecls_x3f_2504_);
lean_dec(v___x_2498_);
lean_dec(v_whereTk_2497_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2507_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2508_, 0, v___x_2507_);
lean_ctor_set(v___x_2508_, 1, v___y_2481_);
return v___x_2508_;
}
else
{
lean_object* v___x_2509_; 
v___x_2509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2509_, 0, v_whereDecls_x3f_2504_);
v___y_2378_ = v_name_x3f_2479_;
v___y_2379_ = v___x_2498_;
v___y_2380_ = v___y_2475_;
v___y_2381_ = v___y_2476_;
v___y_2382_ = v___y_2477_;
v___y_2383_ = v_whereTk_2497_;
v_whereDecls_x3f_2384_ = v___x_2509_;
v___y_2385_ = v___y_2480_;
v___y_2386_ = v___y_2481_;
goto v___jp_2377_;
}
}
}
else
{
lean_object* v___x_2510_; 
lean_dec(v___x_2499_);
v___x_2510_ = lean_box(0);
v___y_2378_ = v_name_x3f_2479_;
v___y_2379_ = v___x_2498_;
v___y_2380_ = v___y_2475_;
v___y_2381_ = v___y_2476_;
v___y_2382_ = v___y_2477_;
v___y_2383_ = v_whereTk_2497_;
v_whereDecls_x3f_2384_ = v___x_2510_;
v___y_2385_ = v___y_2480_;
v___y_2386_ = v___y_2481_;
goto v___jp_2377_;
}
}
}
}
else
{
lean_object* v___x_2511_; lean_object* v___x_2512_; uint8_t v___x_2513_; 
v___x_2511_ = l_Lean_Syntax_getArg(v___x_2483_, v___x_2360_);
lean_dec(v___x_2483_);
v___x_2512_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__9));
lean_inc(v___x_2511_);
v___x_2513_ = l_Lean_Syntax_isOfKind(v___x_2511_, v___x_2512_);
if (v___x_2513_ == 0)
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
lean_dec(v___x_2511_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2514_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2514_);
lean_ctor_set(v___x_2515_, 1, v___y_2481_);
return v___x_2515_;
}
else
{
lean_object* v_matchAlts_2516_; lean_object* v___x_2517_; uint8_t v___x_2518_; 
v_matchAlts_2516_ = l_Lean_Syntax_getArg(v___x_2511_, v___x_2360_);
v___x_2517_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__11));
lean_inc(v_matchAlts_2516_);
v___x_2518_ = l_Lean_Syntax_isOfKind(v_matchAlts_2516_, v___x_2517_);
if (v___x_2518_ == 0)
{
lean_object* v___x_2519_; lean_object* v___x_2520_; 
lean_dec(v_matchAlts_2516_);
lean_dec(v___x_2511_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2519_);
lean_ctor_set(v___x_2520_, 1, v___y_2481_);
return v___x_2520_;
}
else
{
lean_object* v_terminationSuffix_2521_; lean_object* v___x_2522_; uint8_t v___x_2523_; 
v_terminationSuffix_2521_ = l_Lean_Syntax_getArg(v___x_2511_, v___y_2474_);
v___x_2522_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_2521_);
v___x_2523_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_2521_, v___x_2522_);
if (v___x_2523_ == 0)
{
lean_object* v___x_2524_; lean_object* v___x_2525_; 
lean_dec(v_terminationSuffix_2521_);
lean_dec(v_matchAlts_2516_);
lean_dec(v___x_2511_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2524_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
lean_ctor_set(v___x_2525_, 1, v___y_2481_);
return v___x_2525_;
}
else
{
lean_object* v___x_2526_; uint8_t v___x_2527_; 
v___x_2526_ = l_Lean_Syntax_getArg(v___x_2511_, v___y_2478_);
lean_dec(v___x_2511_);
v___x_2527_ = l_Lean_Syntax_isNone(v___x_2526_);
if (v___x_2527_ == 0)
{
uint8_t v___x_2528_; 
lean_inc(v___x_2526_);
v___x_2528_ = l_Lean_Syntax_matchesNull(v___x_2526_, v___y_2474_);
if (v___x_2528_ == 0)
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
lean_dec(v___x_2526_);
lean_dec(v_terminationSuffix_2521_);
lean_dec(v_matchAlts_2516_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2529_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_ctor_set(v___x_2530_, 1, v___y_2481_);
return v___x_2530_;
}
else
{
lean_object* v_whereDecls_x3f_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v_whereDecls_x3f_2531_ = l_Lean_Syntax_getArg(v___x_2526_, v___x_2360_);
lean_dec(v___x_2526_);
v___x_2532_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2531_);
v___x_2533_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2531_, v___x_2532_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
lean_dec(v_whereDecls_x3f_2531_);
lean_dec(v_terminationSuffix_2521_);
lean_dec(v_matchAlts_2516_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2534_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
lean_ctor_set(v___x_2535_, 1, v___y_2481_);
return v___x_2535_;
}
else
{
lean_object* v___x_2536_; 
v___x_2536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2536_, 0, v_whereDecls_x3f_2531_);
v___y_2415_ = v_name_x3f_2479_;
v___y_2416_ = v_matchAlts_2516_;
v___y_2417_ = v___y_2475_;
v___y_2418_ = v___y_2476_;
v___y_2419_ = v___y_2477_;
v___y_2420_ = v_terminationSuffix_2521_;
v_whereDecls_x3f_2421_ = v___x_2536_;
v___y_2422_ = v___y_2480_;
v___y_2423_ = v___y_2481_;
goto v___jp_2414_;
}
}
}
else
{
lean_object* v___x_2537_; 
lean_dec(v___x_2526_);
v___x_2537_ = lean_box(0);
v___y_2415_ = v_name_x3f_2479_;
v___y_2416_ = v_matchAlts_2516_;
v___y_2417_ = v___y_2475_;
v___y_2418_ = v___y_2476_;
v___y_2419_ = v___y_2477_;
v___y_2420_ = v_terminationSuffix_2521_;
v_whereDecls_x3f_2421_ = v___x_2537_;
v___y_2422_ = v___y_2480_;
v___y_2423_ = v___y_2481_;
goto v___jp_2414_;
}
}
}
}
}
}
else
{
lean_object* v_terminationSuffix_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v_terminationSuffix_2538_ = l_Lean_Syntax_getArg(v___x_2483_, v___y_2478_);
v___x_2539_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_2538_);
v___x_2540_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2542_; 
lean_dec(v_terminationSuffix_2538_);
lean_dec(v___x_2483_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2541_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2541_);
lean_ctor_set(v___x_2542_, 1, v___y_2481_);
return v___x_2542_;
}
else
{
lean_object* v_colonEqTk_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; uint8_t v___x_2546_; 
v_colonEqTk_2543_ = l_Lean_Syntax_getArg(v___x_2483_, v___x_2360_);
v___x_2544_ = l_Lean_Syntax_getArg(v___x_2483_, v___y_2474_);
v___x_2545_ = l_Lean_Syntax_getArg(v___x_2483_, v___y_2473_);
lean_dec(v___x_2483_);
v___x_2546_ = l_Lean_Syntax_isNone(v___x_2545_);
if (v___x_2546_ == 0)
{
uint8_t v___x_2547_; 
lean_inc(v___x_2545_);
v___x_2547_ = l_Lean_Syntax_matchesNull(v___x_2545_, v___y_2474_);
if (v___x_2547_ == 0)
{
lean_object* v___x_2548_; lean_object* v___x_2549_; 
lean_dec(v___x_2545_);
lean_dec(v___x_2544_);
lean_dec(v_colonEqTk_2543_);
lean_dec(v_terminationSuffix_2538_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2548_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
lean_ctor_set(v___x_2549_, 1, v___y_2481_);
return v___x_2549_;
}
else
{
lean_object* v_whereDecls_x3f_2550_; lean_object* v___x_2551_; uint8_t v___x_2552_; 
v_whereDecls_x3f_2550_ = l_Lean_Syntax_getArg(v___x_2545_, v___x_2360_);
lean_dec(v___x_2545_);
v___x_2551_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2550_);
v___x_2552_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2550_, v___x_2551_);
if (v___x_2552_ == 0)
{
lean_object* v___x_2553_; lean_object* v___x_2554_; 
lean_dec(v_whereDecls_x3f_2550_);
lean_dec(v___x_2544_);
lean_dec(v_colonEqTk_2543_);
lean_dec(v_terminationSuffix_2538_);
lean_dec(v_name_x3f_2479_);
lean_dec(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec(v___y_2475_);
v___x_2553_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2553_);
lean_ctor_set(v___x_2554_, 1, v___y_2481_);
return v___x_2554_;
}
else
{
lean_object* v___x_2555_; 
v___x_2555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2555_, 0, v_whereDecls_x3f_2550_);
v___y_2453_ = v_name_x3f_2479_;
v___y_2454_ = v_terminationSuffix_2538_;
v___y_2455_ = v___x_2544_;
v___y_2456_ = v___y_2475_;
v___y_2457_ = v___y_2476_;
v___y_2458_ = v___y_2477_;
v___y_2459_ = v_colonEqTk_2543_;
v_whereDecls_x3f_2460_ = v___x_2555_;
v___y_2461_ = v___y_2480_;
v___y_2462_ = v___y_2481_;
goto v___jp_2452_;
}
}
}
else
{
lean_object* v___x_2556_; 
lean_dec(v___x_2545_);
v___x_2556_ = lean_box(0);
v___y_2453_ = v_name_x3f_2479_;
v___y_2454_ = v_terminationSuffix_2538_;
v___y_2455_ = v___x_2544_;
v___y_2456_ = v___y_2475_;
v___y_2457_ = v___y_2476_;
v___y_2458_ = v___y_2477_;
v___y_2459_ = v_colonEqTk_2543_;
v_whereDecls_x3f_2460_ = v___x_2556_;
v___y_2461_ = v___y_2480_;
v___y_2462_ = v___y_2481_;
goto v___jp_2452_;
}
}
}
}
v___jp_2557_:
{
lean_object* v___x_2563_; lean_object* v_cacheServiceTk_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; 
v___x_2563_ = lean_unsigned_to_nat(2u);
v_cacheServiceTk_2564_ = l_Lean_Syntax_getArg(v_x_2353_, v___x_2563_);
v___x_2565_ = lean_unsigned_to_nat(3u);
v___x_2566_ = l_Lean_Syntax_getArg(v_x_2353_, v___x_2565_);
v___x_2567_ = l_Lean_Syntax_isNone(v___x_2566_);
if (v___x_2567_ == 0)
{
uint8_t v___x_2568_; 
lean_inc(v___x_2566_);
v___x_2568_ = l_Lean_Syntax_matchesNull(v___x_2566_, v___y_2558_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
lean_dec(v___x_2566_);
lean_dec(v_cacheServiceTk_2564_);
lean_dec(v_attributes_x3f_2560_);
lean_dec(v___y_2559_);
lean_dec(v_x_2353_);
v___x_2569_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2569_);
lean_ctor_set(v___x_2570_, 1, v___y_2562_);
return v___x_2570_;
}
else
{
lean_object* v_name_x3f_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v_name_x3f_2571_ = l_Lean_Syntax_getArg(v___x_2566_, v___x_2360_);
lean_dec(v___x_2566_);
v___x_2572_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v_name_x3f_2571_);
v___x_2573_ = l_Lean_Syntax_isOfKind(v_name_x3f_2571_, v___x_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; 
lean_dec(v_name_x3f_2571_);
lean_dec(v_cacheServiceTk_2564_);
lean_dec(v_attributes_x3f_2560_);
lean_dec(v___y_2559_);
lean_dec(v_x_2353_);
v___x_2574_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___x_2574_);
lean_ctor_set(v___x_2575_, 1, v___y_2562_);
return v___x_2575_;
}
else
{
lean_object* v___x_2576_; 
v___x_2576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2576_, 0, v_name_x3f_2571_);
v___y_2473_ = v___x_2565_;
v___y_2474_ = v___y_2558_;
v___y_2475_ = v_cacheServiceTk_2564_;
v___y_2476_ = v___y_2559_;
v___y_2477_ = v_attributes_x3f_2560_;
v___y_2478_ = v___x_2563_;
v_name_x3f_2479_ = v___x_2576_;
v___y_2480_ = v___y_2561_;
v___y_2481_ = v___y_2562_;
goto v___jp_2472_;
}
}
}
else
{
lean_object* v___x_2577_; 
lean_dec(v___x_2566_);
v___x_2577_ = lean_box(0);
v___y_2473_ = v___x_2565_;
v___y_2474_ = v___y_2558_;
v___y_2475_ = v_cacheServiceTk_2564_;
v___y_2476_ = v___y_2559_;
v___y_2477_ = v_attributes_x3f_2560_;
v___y_2478_ = v___x_2563_;
v_name_x3f_2479_ = v___x_2577_;
v___y_2480_ = v___y_2561_;
v___y_2481_ = v___y_2562_;
goto v___jp_2472_;
}
}
v___jp_2578_:
{
lean_object* v___x_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
v___x_2582_ = lean_unsigned_to_nat(1u);
v___x_2583_ = l_Lean_Syntax_getArg(v_x_2353_, v___x_2582_);
v___x_2584_ = l_Lean_Syntax_isNone(v___x_2583_);
if (v___x_2584_ == 0)
{
uint8_t v___x_2585_; 
lean_inc(v___x_2583_);
v___x_2585_ = l_Lean_Syntax_matchesNull(v___x_2583_, v___x_2582_);
if (v___x_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v___x_2587_; 
lean_dec(v___x_2583_);
lean_dec(v_docComment_x3f_2579_);
lean_dec(v_x_2353_);
v___x_2586_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
lean_ctor_set(v___x_2587_, 1, v___y_2581_);
return v___x_2587_;
}
else
{
lean_object* v_attributes_x3f_2588_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
v_attributes_x3f_2588_ = l_Lean_Syntax_getArg(v___x_2583_, v___x_2360_);
lean_dec(v___x_2583_);
v___x_2589_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_2588_);
v___x_2590_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2588_, v___x_2589_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2591_; lean_object* v___x_2592_; 
lean_dec(v_attributes_x3f_2588_);
lean_dec(v_docComment_x3f_2579_);
lean_dec(v_x_2353_);
v___x_2591_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
lean_ctor_set(v___x_2592_, 1, v___y_2581_);
return v___x_2592_;
}
else
{
lean_object* v___x_2593_; 
v___x_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2593_, 0, v_attributes_x3f_2588_);
v___y_2558_ = v___x_2582_;
v___y_2559_ = v_docComment_x3f_2579_;
v_attributes_x3f_2560_ = v___x_2593_;
v___y_2561_ = v___y_2580_;
v___y_2562_ = v___y_2581_;
goto v___jp_2557_;
}
}
}
else
{
lean_object* v___x_2594_; 
lean_dec(v___x_2583_);
v___x_2594_ = lean_box(0);
v___y_2558_ = v___x_2582_;
v___y_2559_ = v_docComment_x3f_2579_;
v_attributes_x3f_2560_ = v___x_2594_;
v___y_2561_ = v___y_2580_;
v___y_2562_ = v___y_2581_;
goto v___jp_2557_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCacheServiceCommand___boxed(lean_object* v_x_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_){
_start:
{
lean_object* v_res_2611_; 
v_res_2611_ = l_Lake_Formatters_fmtCacheServiceCommand(v_x_2608_, v_a_2609_, v_a_2610_);
lean_dec_ref(v_a_2609_);
return v_res_2611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1(){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2618_ = l_Lean_Fmt_fmtAttribute;
v___x_2619_ = ((lean_object*)(l_Lake_Formatters_fmtCacheServiceCommand___closed__1));
v___x_2620_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___closed__1));
v___x_2621_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtCacheServiceCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2618_, v___x_2619_, v___x_2620_, v___x_2621_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___boxed(lean_object* v_a_2624_){
_start:
{
lean_object* v_res_2625_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1();
v_res_2625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2625_, 0, _res.v0);
}
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtScriptDecl(lean_object* v_x_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
lean_object* v___x_2639_; uint8_t v___x_2640_; 
v___x_2639_ = ((lean_object*)(l_Lake_Formatters_fmtScriptDecl___closed__1));
lean_inc(v_x_2636_);
v___x_2640_ = l_Lean_Syntax_isOfKind(v_x_2636_, v___x_2639_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; 
lean_dec(v_x_2636_);
v___x_2641_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
lean_ctor_set(v___x_2642_, 1, v_a_2638_);
return v___x_2642_;
}
else
{
lean_object* v___x_2643_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v_whereDecls_x3f_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v_whereDecls_x3f_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v_binder_x3f_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v_attributes_x3f_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v_docComment_x3f_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2643_ = lean_unsigned_to_nat(0u);
v___x_2810_ = l_Lean_Syntax_getArg(v_x_2636_, v___x_2643_);
v___x_2811_ = l_Lean_Syntax_isNone(v___x_2810_);
if (v___x_2811_ == 0)
{
lean_object* v___x_2812_; uint8_t v___x_2813_; 
v___x_2812_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_2810_);
v___x_2813_ = l_Lean_Syntax_matchesNull(v___x_2810_, v___x_2812_);
if (v___x_2813_ == 0)
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
lean_dec(v___x_2810_);
lean_dec(v_x_2636_);
v___x_2814_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2815_, 0, v___x_2814_);
lean_ctor_set(v___x_2815_, 1, v_a_2638_);
return v___x_2815_;
}
else
{
lean_object* v_docComment_x3f_2816_; lean_object* v___x_2817_; uint8_t v___x_2818_; 
v_docComment_x3f_2816_ = l_Lean_Syntax_getArg(v___x_2810_, v___x_2643_);
lean_dec(v___x_2810_);
v___x_2817_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__14));
lean_inc(v_docComment_x3f_2816_);
v___x_2818_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_2816_, v___x_2817_);
if (v___x_2818_ == 0)
{
lean_object* v___x_2819_; lean_object* v___x_2820_; 
lean_dec(v_docComment_x3f_2816_);
lean_dec(v_x_2636_);
v___x_2819_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2820_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2820_, 0, v___x_2819_);
lean_ctor_set(v___x_2820_, 1, v_a_2638_);
return v___x_2820_;
}
else
{
lean_object* v___x_2821_; 
v___x_2821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2821_, 0, v_docComment_x3f_2816_);
v_docComment_x3f_2794_ = v___x_2821_;
v___y_2795_ = v_a_2637_;
v___y_2796_ = v_a_2638_;
goto v___jp_2793_;
}
}
}
else
{
lean_object* v___x_2822_; 
lean_dec(v___x_2810_);
v___x_2822_ = lean_box(0);
v_docComment_x3f_2794_ = v___x_2822_;
v___y_2795_ = v_a_2637_;
v___y_2796_ = v_a_2638_;
goto v___jp_2793_;
}
v___jp_2644_:
{
lean_object* v___x_2654_; 
v___x_2654_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(v___y_2650_, v___y_2653_);
if (lean_ptr_tag(v___x_2654_) == 0)
{
lean_object* v_a_2655_; lean_object* v_a_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; 
v_a_2655_ = lean_ctor_get(v___x_2654_, 0);
lean_inc(v_a_2655_);
v_a_2656_ = lean_ctor_get(v___x_2654_, 1);
lean_inc(v_a_2656_);
lean_dec_ref_known(v___x_2654_, 2);
v___x_2657_ = lean_box(0);
v___x_2658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2658_, 0, v___y_2648_);
v___x_2659_ = lean_obj_once(&l_Lake_Formatters_fmtPostUpdateDecl___closed__3, &l_Lake_Formatters_fmtPostUpdateDecl___closed__3_once, _init_l_Lake_Formatters_fmtPostUpdateDecl___closed__3);
v___x_2660_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_2649_, v___x_2657_, v___x_2658_, v_a_2655_, v___x_2657_, v___x_2657_, v___x_2657_, v___y_2647_, v___x_2659_, v_whereDecls_x3f_2651_, v___y_2652_, v_a_2656_);
if (lean_ptr_tag(v___x_2660_) == 0)
{
lean_object* v_a_2661_; lean_object* v_a_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v_a_2661_ = lean_ctor_get(v___x_2660_, 0);
lean_inc(v_a_2661_);
v_a_2662_ = lean_ctor_get(v___x_2660_, 1);
lean_inc(v_a_2662_);
lean_dec_ref_known(v___x_2660_, 2);
v___x_2663_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_2664_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2646_, v___y_2645_, v___x_2663_, v_a_2661_, v___y_2652_, v_a_2662_);
return v___x_2664_;
}
else
{
lean_dec(v___y_2646_);
lean_dec(v___y_2645_);
return v___x_2660_;
}
}
else
{
lean_object* v_a_2665_; lean_object* v_a_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2673_; 
lean_dec(v_whereDecls_x3f_2651_);
lean_dec(v___y_2649_);
lean_dec(v___y_2648_);
lean_dec(v___y_2647_);
lean_dec(v___y_2646_);
lean_dec(v___y_2645_);
v_a_2665_ = lean_ctor_get(v___x_2654_, 0);
v_a_2666_ = lean_ctor_get(v___x_2654_, 1);
v_isSharedCheck_2673_ = !lean_is_exclusive(v___x_2654_);
if (v_isSharedCheck_2673_ == 0)
{
v___x_2668_ = v___x_2654_;
v_isShared_2669_ = v_isSharedCheck_2673_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_a_2666_);
lean_inc(v_a_2665_);
lean_dec(v___x_2654_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2673_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2671_; 
if (v_isShared_2669_ == 0)
{
v___x_2671_ = v___x_2668_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v_a_2665_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_a_2666_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
}
}
v___jp_2674_:
{
lean_object* v___x_2686_; 
v___x_2686_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_toDeclarationBinders___redArg(v___y_2682_, v___y_2685_);
if (lean_ptr_tag(v___x_2686_) == 0)
{
lean_object* v_a_2687_; lean_object* v_a_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
v_a_2687_ = lean_ctor_get(v___x_2686_, 0);
lean_inc(v_a_2687_);
v_a_2688_ = lean_ctor_get(v___x_2686_, 1);
lean_inc(v_a_2688_);
lean_dec_ref_known(v___x_2686_, 2);
v___x_2689_ = lean_box(0);
v___x_2690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2690_, 0, v___y_2679_);
v___x_2691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___y_2678_);
v___x_2692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2692_, 0, v___y_2677_);
v___x_2693_ = l_Lean_Fmt_fmtAssignmentDeclaration(v___y_2680_, v___x_2689_, v___x_2690_, v_a_2687_, v___x_2689_, v___x_2689_, v___x_2691_, v___y_2681_, v___x_2692_, v_whereDecls_x3f_2683_, v___y_2684_, v_a_2688_);
if (lean_ptr_tag(v___x_2693_) == 0)
{
lean_object* v_a_2694_; lean_object* v_a_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v_a_2694_ = lean_ctor_get(v___x_2693_, 0);
lean_inc(v_a_2694_);
v_a_2695_ = lean_ctor_get(v___x_2693_, 1);
lean_inc(v_a_2695_);
lean_dec_ref_known(v___x_2693_, 2);
v___x_2696_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__4));
v___x_2697_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_2676_, v___y_2675_, v___x_2696_, v_a_2694_, v___y_2684_, v_a_2695_);
return v___x_2697_;
}
else
{
lean_dec(v___y_2676_);
lean_dec(v___y_2675_);
return v___x_2693_;
}
}
else
{
lean_object* v_a_2698_; lean_object* v_a_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2706_; 
lean_dec(v_whereDecls_x3f_2683_);
lean_dec(v___y_2681_);
lean_dec(v___y_2680_);
lean_dec(v___y_2679_);
lean_dec(v___y_2678_);
lean_dec(v___y_2677_);
lean_dec(v___y_2676_);
lean_dec(v___y_2675_);
v_a_2698_ = lean_ctor_get(v___x_2686_, 0);
v_a_2699_ = lean_ctor_get(v___x_2686_, 1);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2686_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2701_ = v___x_2686_;
v_isShared_2702_ = v_isSharedCheck_2706_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_a_2699_);
lean_inc(v_a_2698_);
lean_dec(v___x_2686_);
v___x_2701_ = lean_box(0);
v_isShared_2702_ = v_isSharedCheck_2706_;
goto v_resetjp_2700_;
}
v_resetjp_2700_:
{
lean_object* v___x_2704_; 
if (v_isShared_2702_ == 0)
{
v___x_2704_ = v___x_2701_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v_a_2698_);
lean_ctor_set(v_reuseFailAlloc_2705_, 1, v_a_2699_);
v___x_2704_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
return v___x_2704_;
}
}
}
}
v___jp_2707_:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; uint8_t v___x_2721_; 
v___x_2719_ = l_Lean_Syntax_getArg(v___y_2714_, v___y_2710_);
lean_dec(v___y_2714_);
v___x_2720_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__5));
lean_inc(v___x_2719_);
v___x_2721_ = l_Lean_Syntax_isOfKind(v___x_2719_, v___x_2720_);
if (v___x_2721_ == 0)
{
lean_object* v___x_2722_; uint8_t v___x_2723_; 
v___x_2722_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__7));
lean_inc(v___x_2719_);
v___x_2723_ = l_Lean_Syntax_isOfKind(v___x_2719_, v___x_2722_);
if (v___x_2723_ == 0)
{
lean_object* v___x_2724_; lean_object* v___x_2725_; 
lean_dec(v___x_2719_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2724_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2724_);
lean_ctor_set(v___x_2725_, 1, v___y_2718_);
return v___x_2725_;
}
else
{
lean_object* v___x_2726_; lean_object* v___x_2727_; uint8_t v___x_2728_; 
v___x_2726_ = l_Lean_Syntax_getArg(v___x_2719_, v___x_2643_);
v___x_2727_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__9));
lean_inc(v___x_2726_);
v___x_2728_ = l_Lean_Syntax_isOfKind(v___x_2726_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_object* v___x_2729_; lean_object* v___x_2730_; 
lean_dec(v___x_2726_);
lean_dec(v___x_2719_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2729_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2730_, 0, v___x_2729_);
lean_ctor_set(v___x_2730_, 1, v___y_2718_);
return v___x_2730_;
}
else
{
lean_object* v___x_2731_; uint8_t v___x_2732_; 
v___x_2731_ = l_Lean_Syntax_getArg(v___x_2719_, v___y_2713_);
lean_dec(v___x_2719_);
v___x_2732_ = l_Lean_Syntax_isNone(v___x_2731_);
if (v___x_2732_ == 0)
{
uint8_t v___x_2733_; 
lean_inc(v___x_2731_);
v___x_2733_ = l_Lean_Syntax_matchesNull(v___x_2731_, v___y_2713_);
if (v___x_2733_ == 0)
{
lean_object* v___x_2734_; lean_object* v___x_2735_; 
lean_dec(v___x_2731_);
lean_dec(v___x_2726_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2734_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
lean_ctor_set(v___x_2735_, 1, v___y_2718_);
return v___x_2735_;
}
else
{
lean_object* v_whereDecls_x3f_2736_; lean_object* v___x_2737_; uint8_t v___x_2738_; 
v_whereDecls_x3f_2736_ = l_Lean_Syntax_getArg(v___x_2731_, v___x_2643_);
lean_dec(v___x_2731_);
v___x_2737_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2736_);
v___x_2738_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2736_, v___x_2737_);
if (v___x_2738_ == 0)
{
lean_object* v___x_2739_; lean_object* v___x_2740_; 
lean_dec(v_whereDecls_x3f_2736_);
lean_dec(v___x_2726_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2739_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2739_);
lean_ctor_set(v___x_2740_, 1, v___y_2718_);
return v___x_2740_;
}
else
{
lean_object* v___x_2741_; 
v___x_2741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2741_, 0, v_whereDecls_x3f_2736_);
v___y_2645_ = v___y_2708_;
v___y_2646_ = v___y_2709_;
v___y_2647_ = v___x_2726_;
v___y_2648_ = v___y_2711_;
v___y_2649_ = v___y_2712_;
v___y_2650_ = v_binder_x3f_2716_;
v_whereDecls_x3f_2651_ = v___x_2741_;
v___y_2652_ = v___y_2717_;
v___y_2653_ = v___y_2718_;
goto v___jp_2644_;
}
}
}
else
{
lean_object* v___x_2742_; 
lean_dec(v___x_2731_);
v___x_2742_ = lean_box(0);
v___y_2645_ = v___y_2708_;
v___y_2646_ = v___y_2709_;
v___y_2647_ = v___x_2726_;
v___y_2648_ = v___y_2711_;
v___y_2649_ = v___y_2712_;
v___y_2650_ = v_binder_x3f_2716_;
v_whereDecls_x3f_2651_ = v___x_2742_;
v___y_2652_ = v___y_2717_;
v___y_2653_ = v___y_2718_;
goto v___jp_2644_;
}
}
}
}
else
{
lean_object* v_terminationSuffix_2743_; lean_object* v___x_2744_; uint8_t v___x_2745_; 
v_terminationSuffix_2743_ = l_Lean_Syntax_getArg(v___x_2719_, v___y_2710_);
v___x_2744_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix___closed__3));
lean_inc(v_terminationSuffix_2743_);
v___x_2745_ = l_Lean_Syntax_isOfKind(v_terminationSuffix_2743_, v___x_2744_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v___x_2747_; 
lean_dec(v_terminationSuffix_2743_);
lean_dec(v___x_2719_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2746_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v___y_2718_);
return v___x_2747_;
}
else
{
lean_object* v_colonEqTk_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; 
v_colonEqTk_2748_ = l_Lean_Syntax_getArg(v___x_2719_, v___x_2643_);
v___x_2749_ = l_Lean_Syntax_getArg(v___x_2719_, v___y_2713_);
v___x_2750_ = l_Lean_Syntax_getArg(v___x_2719_, v___y_2715_);
lean_dec(v___x_2719_);
v___x_2751_ = l_Lean_Syntax_isNone(v___x_2750_);
if (v___x_2751_ == 0)
{
uint8_t v___x_2752_; 
lean_inc(v___x_2750_);
v___x_2752_ = l_Lean_Syntax_matchesNull(v___x_2750_, v___y_2713_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; lean_object* v___x_2754_; 
lean_dec(v___x_2750_);
lean_dec(v___x_2749_);
lean_dec(v_colonEqTk_2748_);
lean_dec(v_terminationSuffix_2743_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2753_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2753_);
lean_ctor_set(v___x_2754_, 1, v___y_2718_);
return v___x_2754_;
}
else
{
lean_object* v_whereDecls_x3f_2755_; lean_object* v___x_2756_; uint8_t v___x_2757_; 
v_whereDecls_x3f_2755_ = l_Lean_Syntax_getArg(v___x_2750_, v___x_2643_);
lean_dec(v___x_2750_);
v___x_2756_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__11));
lean_inc(v_whereDecls_x3f_2755_);
v___x_2757_ = l_Lean_Syntax_isOfKind(v_whereDecls_x3f_2755_, v___x_2756_);
if (v___x_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
lean_dec(v_whereDecls_x3f_2755_);
lean_dec(v___x_2749_);
lean_dec(v_colonEqTk_2748_);
lean_dec(v_terminationSuffix_2743_);
lean_dec(v_binder_x3f_2716_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
v___x_2758_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
lean_ctor_set(v___x_2759_, 1, v___y_2718_);
return v___x_2759_;
}
else
{
lean_object* v___x_2760_; 
v___x_2760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2760_, 0, v_whereDecls_x3f_2755_);
v___y_2675_ = v___y_2708_;
v___y_2676_ = v___y_2709_;
v___y_2677_ = v_terminationSuffix_2743_;
v___y_2678_ = v_colonEqTk_2748_;
v___y_2679_ = v___y_2711_;
v___y_2680_ = v___y_2712_;
v___y_2681_ = v___x_2749_;
v___y_2682_ = v_binder_x3f_2716_;
v_whereDecls_x3f_2683_ = v___x_2760_;
v___y_2684_ = v___y_2717_;
v___y_2685_ = v___y_2718_;
goto v___jp_2674_;
}
}
}
else
{
lean_object* v___x_2761_; 
lean_dec(v___x_2750_);
v___x_2761_ = lean_box(0);
v___y_2675_ = v___y_2708_;
v___y_2676_ = v___y_2709_;
v___y_2677_ = v_terminationSuffix_2743_;
v___y_2678_ = v_colonEqTk_2748_;
v___y_2679_ = v___y_2711_;
v___y_2680_ = v___y_2712_;
v___y_2681_ = v___x_2749_;
v___y_2682_ = v_binder_x3f_2716_;
v_whereDecls_x3f_2683_ = v___x_2761_;
v___y_2684_ = v___y_2717_;
v___y_2685_ = v___y_2718_;
goto v___jp_2674_;
}
}
}
}
v___jp_2762_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; uint8_t v___x_2771_; 
v___x_2768_ = lean_unsigned_to_nat(3u);
v___x_2769_ = l_Lean_Syntax_getArg(v_x_2636_, v___x_2768_);
v___x_2770_ = ((lean_object*)(l_Lake_Formatters_fmtScriptDecl___closed__3));
lean_inc(v___x_2769_);
v___x_2771_ = l_Lean_Syntax_isOfKind(v___x_2769_, v___x_2770_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; lean_object* v___x_2773_; 
lean_dec(v___x_2769_);
lean_dec(v_attributes_x3f_2765_);
lean_dec(v___y_2763_);
lean_dec(v_x_2636_);
v___x_2772_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2772_);
lean_ctor_set(v___x_2773_, 1, v___y_2767_);
return v___x_2773_;
}
else
{
lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2774_ = l_Lean_Syntax_getArg(v___x_2769_, v___x_2643_);
v___x_2775_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__6));
lean_inc(v___x_2774_);
v___x_2776_ = l_Lean_Syntax_isOfKind(v___x_2774_, v___x_2775_);
if (v___x_2776_ == 0)
{
lean_object* v___x_2777_; lean_object* v___x_2778_; 
lean_dec(v___x_2774_);
lean_dec(v___x_2769_);
lean_dec(v_attributes_x3f_2765_);
lean_dec(v___y_2763_);
lean_dec(v_x_2636_);
v___x_2777_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2777_);
lean_ctor_set(v___x_2778_, 1, v___y_2767_);
return v___x_2778_;
}
else
{
lean_object* v___x_2779_; lean_object* v_scriptTk_2780_; lean_object* v___x_2781_; uint8_t v___x_2782_; 
v___x_2779_ = lean_unsigned_to_nat(2u);
v_scriptTk_2780_ = l_Lean_Syntax_getArg(v_x_2636_, v___x_2779_);
lean_dec(v_x_2636_);
v___x_2781_ = l_Lean_Syntax_getArg(v___x_2769_, v___y_2764_);
v___x_2782_ = l_Lean_Syntax_isNone(v___x_2781_);
if (v___x_2782_ == 0)
{
uint8_t v___x_2783_; 
lean_inc(v___x_2781_);
v___x_2783_ = l_Lean_Syntax_matchesNull(v___x_2781_, v___y_2764_);
if (v___x_2783_ == 0)
{
lean_object* v___x_2784_; lean_object* v___x_2785_; 
lean_dec(v___x_2781_);
lean_dec(v_scriptTk_2780_);
lean_dec(v___x_2774_);
lean_dec(v___x_2769_);
lean_dec(v_attributes_x3f_2765_);
lean_dec(v___y_2763_);
v___x_2784_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2784_);
lean_ctor_set(v___x_2785_, 1, v___y_2767_);
return v___x_2785_;
}
else
{
lean_object* v_binder_x3f_2786_; lean_object* v___x_2787_; uint8_t v___x_2788_; 
v_binder_x3f_2786_ = l_Lean_Syntax_getArg(v___x_2781_, v___x_2643_);
lean_dec(v___x_2781_);
v___x_2787_ = ((lean_object*)(l_Lake_Formatters_fmtPostUpdateDecl___closed__13));
lean_inc(v_binder_x3f_2786_);
v___x_2788_ = l_Lean_Syntax_isOfKind(v_binder_x3f_2786_, v___x_2787_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
lean_dec(v_binder_x3f_2786_);
lean_dec(v_scriptTk_2780_);
lean_dec(v___x_2774_);
lean_dec(v___x_2769_);
lean_dec(v_attributes_x3f_2765_);
lean_dec(v___y_2763_);
v___x_2789_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2790_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
lean_ctor_set(v___x_2790_, 1, v___y_2767_);
return v___x_2790_;
}
else
{
lean_object* v___x_2791_; 
v___x_2791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2791_, 0, v_binder_x3f_2786_);
v___y_2708_ = v_attributes_x3f_2765_;
v___y_2709_ = v___y_2763_;
v___y_2710_ = v___x_2779_;
v___y_2711_ = v___x_2774_;
v___y_2712_ = v_scriptTk_2780_;
v___y_2713_ = v___y_2764_;
v___y_2714_ = v___x_2769_;
v___y_2715_ = v___x_2768_;
v_binder_x3f_2716_ = v___x_2791_;
v___y_2717_ = v___y_2766_;
v___y_2718_ = v___y_2767_;
goto v___jp_2707_;
}
}
}
else
{
lean_object* v___x_2792_; 
lean_dec(v___x_2781_);
v___x_2792_ = lean_box(0);
v___y_2708_ = v_attributes_x3f_2765_;
v___y_2709_ = v___y_2763_;
v___y_2710_ = v___x_2779_;
v___y_2711_ = v___x_2774_;
v___y_2712_ = v_scriptTk_2780_;
v___y_2713_ = v___y_2764_;
v___y_2714_ = v___x_2769_;
v___y_2715_ = v___x_2768_;
v_binder_x3f_2716_ = v___x_2792_;
v___y_2717_ = v___y_2766_;
v___y_2718_ = v___y_2767_;
goto v___jp_2707_;
}
}
}
}
v___jp_2793_:
{
lean_object* v___x_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; 
v___x_2797_ = lean_unsigned_to_nat(1u);
v___x_2798_ = l_Lean_Syntax_getArg(v_x_2636_, v___x_2797_);
v___x_2799_ = l_Lean_Syntax_isNone(v___x_2798_);
if (v___x_2799_ == 0)
{
uint8_t v___x_2800_; 
lean_inc(v___x_2798_);
v___x_2800_ = l_Lean_Syntax_matchesNull(v___x_2798_, v___x_2797_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; lean_object* v___x_2802_; 
lean_dec(v___x_2798_);
lean_dec(v_docComment_x3f_2794_);
lean_dec(v_x_2636_);
v___x_2801_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2801_);
lean_ctor_set(v___x_2802_, 1, v___y_2796_);
return v___x_2802_;
}
else
{
lean_object* v_attributes_x3f_2803_; lean_object* v___x_2804_; uint8_t v___x_2805_; 
v_attributes_x3f_2803_ = l_Lean_Syntax_getArg(v___x_2798_, v___x_2643_);
lean_dec(v___x_2798_);
v___x_2804_ = ((lean_object*)(l_Lake_Formatters_fmtPackageCommand___closed__11));
lean_inc(v_attributes_x3f_2803_);
v___x_2805_ = l_Lean_Syntax_isOfKind(v_attributes_x3f_2803_, v___x_2804_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; lean_object* v___x_2807_; 
lean_dec(v_attributes_x3f_2803_);
lean_dec(v_docComment_x3f_2794_);
lean_dec(v_x_2636_);
v___x_2806_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___x_2806_);
lean_ctor_set(v___x_2807_, 1, v___y_2796_);
return v___x_2807_;
}
else
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2808_, 0, v_attributes_x3f_2803_);
v___y_2763_ = v_docComment_x3f_2794_;
v___y_2764_ = v___x_2797_;
v_attributes_x3f_2765_ = v___x_2808_;
v___y_2766_ = v___y_2795_;
v___y_2767_ = v___y_2796_;
goto v___jp_2762_;
}
}
}
else
{
lean_object* v___x_2809_; 
lean_dec(v___x_2798_);
v___x_2809_ = lean_box(0);
v___y_2763_ = v_docComment_x3f_2794_;
v___y_2764_ = v___x_2797_;
v_attributes_x3f_2765_ = v___x_2809_;
v___y_2766_ = v___y_2795_;
v___y_2767_ = v___y_2796_;
goto v___jp_2762_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtScriptDecl___boxed(lean_object* v_x_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l_Lake_Formatters_fmtScriptDecl(v_x_2823_, v_a_2824_, v_a_2825_);
lean_dec_ref(v_a_2824_);
return v_res_2826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1(){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2833_ = l_Lean_Fmt_fmtAttribute;
v___x_2834_ = ((lean_object*)(l_Lake_Formatters_fmtScriptDecl___closed__1));
v___x_2835_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___closed__1));
v___x_2836_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtScriptDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2833_, v___x_2834_, v___x_2835_, v___x_2836_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___boxed(lean_object* v_a_2839_){
_start:
{
lean_object* v_res_2840_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1();
v_res_2840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2840_, 0, _res.v0);
}
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtEvalVer(lean_object* v_x_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_){
_start:
{
lean_object* v___x_2849_; uint8_t v___x_2850_; 
v___x_2849_ = ((lean_object*)(l_Lake_Formatters_fmtEvalVer___closed__1));
lean_inc(v_x_2846_);
v___x_2850_ = l_Lean_Syntax_isOfKind(v_x_2846_, v___x_2849_);
if (v___x_2850_ == 0)
{
lean_object* v___x_2851_; lean_object* v___x_2852_; 
lean_dec(v_x_2846_);
v___x_2851_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2851_);
lean_ctor_set(v___x_2852_, 1, v_a_2848_);
return v___x_2852_;
}
else
{
lean_object* v___x_2853_; lean_object* v_evalVerTk_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
v___x_2853_ = lean_unsigned_to_nat(0u);
v_evalVerTk_2854_ = l_Lean_Syntax_getArg(v_x_2846_, v___x_2853_);
v___x_2855_ = lean_unsigned_to_nat(1u);
v___x_2856_ = l_Lean_Syntax_getArg(v_x_2846_, v___x_2855_);
lean_dec(v_x_2846_);
v___x_2857_ = lean_unsigned_to_nat(2u);
v___x_2858_ = lean_mk_empty_array_with_capacity(v___x_2857_);
v___x_2859_ = lean_array_push(v___x_2858_, v_evalVerTk_2854_);
v___x_2860_ = lean_array_push(v___x_2859_, v___x_2856_);
v___x_2861_ = l_Lean_Fmt_fmtAppLike(v___x_2860_, v_a_2847_, v_a_2848_);
return v___x_2861_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtEvalVer___boxed(lean_object* v_x_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l_Lake_Formatters_fmtEvalVer(v_x_2862_, v_a_2863_, v_a_2864_);
lean_dec_ref(v_a_2863_);
return v_res_2865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1(){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2872_ = l_Lean_Fmt_fmtAttribute;
v___x_2873_ = ((lean_object*)(l_Lake_Formatters_fmtEvalVer___closed__1));
v___x_2874_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___closed__1));
v___x_2875_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtEvalVer___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2872_, v___x_2873_, v___x_2874_, v___x_2875_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___boxed(lean_object* v_a_2878_){
_start:
{
lean_object* v_res_2879_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1();
v_res_2879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2879_, 0, _res.v0);
}
return v_res_2879_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerLit(lean_object* v_x_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_){
_start:
{
lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2891_ = ((lean_object*)(l_Lake_Formatters_fmtVerLit___closed__1));
lean_inc(v_x_2888_);
v___x_2892_ = l_Lean_Syntax_isOfKind(v_x_2888_, v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
lean_dec(v_x_2888_);
v___x_2893_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2894_, 0, v___x_2893_);
lean_ctor_set(v___x_2894_, 1, v_a_2890_);
return v___x_2894_;
}
else
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; uint8_t v___x_2898_; 
v___x_2895_ = lean_unsigned_to_nat(1u);
v___x_2896_ = l_Lean_Syntax_getArg(v_x_2888_, v___x_2895_);
v___x_2897_ = ((lean_object*)(l_Lake_Formatters_fmtVerLit___closed__3));
lean_inc(v___x_2896_);
v___x_2898_ = l_Lean_Syntax_isOfKind(v___x_2896_, v___x_2897_);
if (v___x_2898_ == 0)
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
lean_dec(v___x_2896_);
lean_dec(v_x_2888_);
v___x_2899_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
lean_ctor_set(v___x_2900_, 1, v_a_2890_);
return v___x_2900_;
}
else
{
lean_object* v___x_2901_; lean_object* v_verTk_2902_; lean_object* v___x_2903_; 
v___x_2901_ = lean_unsigned_to_nat(0u);
v_verTk_2902_ = l_Lean_Syntax_getArg(v_x_2888_, v___x_2901_);
lean_dec(v_x_2888_);
v___x_2903_ = l_Lean_Fmt_fmt(v_verTk_2902_, v_a_2889_, v_a_2890_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v_a_2905_; lean_object* v___x_2906_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
lean_inc(v_a_2904_);
v_a_2905_ = lean_ctor_get(v___x_2903_, 1);
lean_inc(v_a_2905_);
lean_dec_ref_known(v___x_2903_, 2);
v___x_2906_ = l_Lean_Fmt_fmt(v___x_2896_, v_a_2889_, v_a_2905_);
if (lean_ptr_tag(v___x_2906_) == 0)
{
lean_object* v_a_2907_; lean_object* v_a_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2916_; 
v_a_2907_ = lean_ctor_get(v___x_2906_, 0);
v_a_2908_ = lean_ctor_get(v___x_2906_, 1);
v_isSharedCheck_2916_ = !lean_is_exclusive(v___x_2906_);
if (v_isSharedCheck_2916_ == 0)
{
v___x_2910_ = v___x_2906_;
v_isShared_2911_ = v_isSharedCheck_2916_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_a_2908_);
lean_inc(v_a_2907_);
lean_dec(v___x_2906_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2916_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2912_; lean_object* v___x_2914_; 
v___x_2912_ = l_Lean_Fmt_Layouts_strLit(v_a_2904_, v_a_2907_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 0, v___x_2912_);
v___x_2914_ = v___x_2910_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v___x_2912_);
lean_ctor_set(v_reuseFailAlloc_2915_, 1, v_a_2908_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
return v___x_2914_;
}
}
}
else
{
lean_dec(v_a_2904_);
return v___x_2906_;
}
}
else
{
lean_dec(v___x_2896_);
return v___x_2903_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtVerLit___boxed(lean_object* v_x_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_){
_start:
{
lean_object* v_res_2920_; 
v_res_2920_ = l_Lake_Formatters_fmtVerLit(v_x_2917_, v_a_2918_, v_a_2919_);
lean_dec_ref(v_a_2918_);
return v_res_2920_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1(){
_start:
{
lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v___x_2927_ = l_Lean_Fmt_fmtAttribute;
v___x_2928_ = ((lean_object*)(l_Lake_Formatters_fmtVerLit___closed__1));
v___x_2929_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___closed__1));
v___x_2930_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtVerLit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2927_, v___x_2928_, v___x_2929_, v___x_2930_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___boxed(lean_object* v_a_2933_){
_start:
{
lean_object* v_res_2934_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1();
v_res_2934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2934_, 0, _res.v0);
}
return v_res_2934_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetSuffix(lean_object* v_x_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_){
_start:
{
lean_object* v___x_2943_; uint8_t v___x_2944_; 
v___x_2943_ = ((lean_object*)(l_Lake_Formatters_fmtFacetSuffix___closed__1));
lean_inc(v_x_2940_);
v___x_2944_ = l_Lean_Syntax_isOfKind(v_x_2940_, v___x_2943_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; lean_object* v___x_2946_; 
lean_dec(v_x_2940_);
v___x_2945_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
lean_ctor_set(v___x_2946_, 1, v_a_2942_);
return v___x_2946_;
}
else
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; uint8_t v___x_2950_; 
v___x_2947_ = lean_unsigned_to_nat(1u);
v___x_2948_ = l_Lean_Syntax_getArg(v_x_2940_, v___x_2947_);
v___x_2949_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v___x_2948_);
v___x_2950_ = l_Lean_Syntax_isOfKind(v___x_2948_, v___x_2949_);
if (v___x_2950_ == 0)
{
lean_object* v___x_2951_; lean_object* v___x_2952_; 
lean_dec(v___x_2948_);
lean_dec(v_x_2940_);
v___x_2951_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2951_);
lean_ctor_set(v___x_2952_, 1, v_a_2942_);
return v___x_2952_;
}
else
{
lean_object* v___x_2953_; lean_object* v_colonTk_2954_; lean_object* v___x_2955_; 
v___x_2953_ = lean_unsigned_to_nat(0u);
v_colonTk_2954_ = l_Lean_Syntax_getArg(v_x_2940_, v___x_2953_);
lean_dec(v_x_2940_);
v___x_2955_ = l_Lean_Fmt_fmt(v_colonTk_2954_, v_a_2941_, v_a_2942_);
if (lean_ptr_tag(v___x_2955_) == 0)
{
lean_object* v_a_2956_; lean_object* v_a_2957_; lean_object* v___x_2958_; 
v_a_2956_ = lean_ctor_get(v___x_2955_, 0);
lean_inc(v_a_2956_);
v_a_2957_ = lean_ctor_get(v___x_2955_, 1);
lean_inc(v_a_2957_);
lean_dec_ref_known(v___x_2955_, 2);
v___x_2958_ = l_Lean_Fmt_fmt(v___x_2948_, v_a_2941_, v_a_2957_);
if (lean_ptr_tag(v___x_2958_) == 0)
{
lean_object* v_a_2959_; lean_object* v_a_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2972_; 
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
v_a_2960_ = lean_ctor_get(v___x_2958_, 1);
v_isSharedCheck_2972_ = !lean_is_exclusive(v___x_2958_);
if (v_isSharedCheck_2972_ == 0)
{
v___x_2962_ = v___x_2958_;
v_isShared_2963_ = v_isSharedCheck_2972_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_a_2960_);
lean_inc(v_a_2959_);
lean_dec(v___x_2958_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2972_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2970_; 
v___x_2964_ = lean_unsigned_to_nat(2u);
v___x_2965_ = lean_mk_empty_array_with_capacity(v___x_2964_);
v___x_2966_ = lean_array_push(v___x_2965_, v_a_2956_);
v___x_2967_ = lean_array_push(v___x_2966_, v_a_2959_);
v___x_2968_ = l_Lean_Fmt_Layouts_atomic(v___x_2967_);
lean_dec_ref(v___x_2967_);
if (v_isShared_2963_ == 0)
{
lean_ctor_set(v___x_2962_, 0, v___x_2968_);
v___x_2970_ = v___x_2962_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_a_2960_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
else
{
lean_dec(v_a_2956_);
return v___x_2958_;
}
}
else
{
lean_dec(v___x_2948_);
return v___x_2955_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetSuffix___boxed(lean_object* v_x_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_){
_start:
{
lean_object* v_res_2976_; 
v_res_2976_ = l_Lake_Formatters_fmtFacetSuffix(v_x_2973_, v_a_2974_, v_a_2975_);
lean_dec_ref(v_a_2974_);
return v_res_2976_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1(){
_start:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; 
v___x_2983_ = l_Lean_Fmt_fmtAttribute;
v___x_2984_ = ((lean_object*)(l_Lake_Formatters_fmtFacetSuffix___closed__1));
v___x_2985_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___closed__1));
v___x_2986_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFacetSuffix___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2983_, v___x_2984_, v___x_2985_, v___x_2986_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___boxed(lean_object* v_a_2989_){
_start:
{
lean_object* v_res_2990_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1();
v_res_2990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2990_, 0, _res.v0);
}
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetLit(lean_object* v_x_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_){
_start:
{
lean_object* v_plusTk_x3f_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___x_3027_; uint8_t v___x_3028_; 
v___x_3027_ = ((lean_object*)(l_Lake_Formatters_fmtPackageTargetLit___closed__1));
lean_inc(v_x_2996_);
v___x_3028_ = l_Lean_Syntax_isOfKind(v_x_2996_, v___x_3027_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; lean_object* v___x_3030_; 
lean_dec(v_x_2996_);
v___x_3029_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3029_);
lean_ctor_set(v___x_3030_, 1, v_a_2998_);
return v___x_3030_;
}
else
{
lean_object* v___x_3031_; lean_object* v___x_3032_; uint8_t v___x_3033_; 
v___x_3031_ = lean_unsigned_to_nat(0u);
v___x_3032_ = l_Lean_Syntax_getArg(v_x_2996_, v___x_3031_);
v___x_3033_ = l_Lean_Syntax_isNone(v___x_3032_);
if (v___x_3033_ == 0)
{
lean_object* v___x_3034_; uint8_t v___x_3035_; 
v___x_3034_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3032_);
v___x_3035_ = l_Lean_Syntax_matchesNull(v___x_3032_, v___x_3034_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; lean_object* v___x_3037_; 
lean_dec(v___x_3032_);
lean_dec(v_x_2996_);
v___x_3036_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3037_, 0, v___x_3036_);
lean_ctor_set(v___x_3037_, 1, v_a_2998_);
return v___x_3037_;
}
else
{
lean_object* v_plusTk_x3f_3038_; lean_object* v___x_3039_; 
v_plusTk_x3f_3038_ = l_Lean_Syntax_getArg(v___x_3032_, v___x_3031_);
lean_dec(v___x_3032_);
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_plusTk_x3f_3038_);
v_plusTk_x3f_3000_ = v___x_3039_;
v___y_3001_ = v_a_2997_;
v___y_3002_ = v_a_2998_;
goto v___jp_2999_;
}
}
else
{
lean_object* v___x_3040_; 
lean_dec(v___x_3032_);
v___x_3040_ = lean_box(0);
v_plusTk_x3f_3000_ = v___x_3040_;
v___y_3001_ = v_a_2997_;
v___y_3002_ = v_a_2998_;
goto v___jp_2999_;
}
}
v___jp_2999_:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; uint8_t v___x_3006_; 
v___x_3003_ = lean_unsigned_to_nat(1u);
v___x_3004_ = l_Lean_Syntax_getArg(v_x_2996_, v___x_3003_);
lean_dec(v_x_2996_);
v___x_3005_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v___x_3004_);
v___x_3006_ = l_Lean_Syntax_isOfKind(v___x_3004_, v___x_3005_);
if (v___x_3006_ == 0)
{
lean_object* v___x_3007_; lean_object* v___x_3008_; 
lean_dec(v___x_3004_);
lean_dec(v_plusTk_x3f_3000_);
v___x_3007_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3007_);
lean_ctor_set(v___x_3008_, 1, v___y_3002_);
return v___x_3008_;
}
else
{
lean_object* v___x_3009_; 
v___x_3009_ = l_Lean_Fmt_fmt_x3f(v_plusTk_x3f_3000_, v___y_3001_, v___y_3002_);
if (lean_ptr_tag(v___x_3009_) == 0)
{
lean_object* v_a_3010_; lean_object* v_a_3011_; lean_object* v___x_3012_; 
v_a_3010_ = lean_ctor_get(v___x_3009_, 0);
lean_inc(v_a_3010_);
v_a_3011_ = lean_ctor_get(v___x_3009_, 1);
lean_inc(v_a_3011_);
lean_dec_ref_known(v___x_3009_, 2);
v___x_3012_ = l_Lean_Fmt_fmt(v___x_3004_, v___y_3001_, v_a_3011_);
if (lean_ptr_tag(v___x_3012_) == 0)
{
lean_object* v_a_3013_; lean_object* v_a_3014_; lean_object* v___x_3016_; uint8_t v_isShared_3017_; uint8_t v_isSharedCheck_3026_; 
v_a_3013_ = lean_ctor_get(v___x_3012_, 0);
v_a_3014_ = lean_ctor_get(v___x_3012_, 1);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3016_ = v___x_3012_;
v_isShared_3017_ = v_isSharedCheck_3026_;
goto v_resetjp_3015_;
}
else
{
lean_inc(v_a_3014_);
lean_inc(v_a_3013_);
lean_dec(v___x_3012_);
v___x_3016_ = lean_box(0);
v_isShared_3017_ = v_isSharedCheck_3026_;
goto v_resetjp_3015_;
}
v_resetjp_3015_:
{
lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3024_; 
v___x_3018_ = lean_unsigned_to_nat(2u);
v___x_3019_ = lean_mk_empty_array_with_capacity(v___x_3018_);
v___x_3020_ = lean_array_push(v___x_3019_, v_a_3010_);
v___x_3021_ = lean_array_push(v___x_3020_, v_a_3013_);
v___x_3022_ = l_Lean_Fmt_Layouts_atomic(v___x_3021_);
lean_dec_ref(v___x_3021_);
if (v_isShared_3017_ == 0)
{
lean_ctor_set(v___x_3016_, 0, v___x_3022_);
v___x_3024_ = v___x_3016_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_a_3014_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
else
{
lean_dec(v_a_3010_);
return v___x_3012_;
}
}
else
{
lean_dec(v___x_3004_);
return v___x_3009_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetLit___boxed(lean_object* v_x_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l_Lake_Formatters_fmtPackageTargetLit(v_x_3041_, v_a_3042_, v_a_3043_);
lean_dec_ref(v_a_3042_);
return v_res_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1(){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3051_ = l_Lean_Fmt_fmtAttribute;
v___x_3052_ = ((lean_object*)(l_Lake_Formatters_fmtPackageTargetLit___closed__1));
v___x_3053_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___closed__1));
v___x_3054_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPackageTargetLit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3051_, v___x_3052_, v___x_3053_, v___x_3054_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___boxed(lean_object* v_a_3057_){
_start:
{
lean_object* v_res_3058_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1();
v_res_3058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3058_, 0, _res.v0);
}
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0(size_t v_sz_3059_, size_t v_i_3060_, lean_object* v_bs_3061_){
_start:
{
uint8_t v___x_3062_; 
v___x_3062_ = lean_usize_dec_lt(v_i_3060_, v_sz_3059_);
if (v___x_3062_ == 0)
{
lean_object* v___x_3063_; 
v___x_3063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3063_, 0, v_bs_3061_);
return v___x_3063_;
}
else
{
lean_object* v_v_3064_; lean_object* v___x_3065_; uint8_t v___x_3066_; 
v_v_3064_ = lean_array_uget(v_bs_3061_, v_i_3060_);
v___x_3065_ = ((lean_object*)(l_Lake_Formatters_fmtFacetSuffix___closed__1));
lean_inc(v_v_3064_);
v___x_3066_ = l_Lean_Syntax_isOfKind(v_v_3064_, v___x_3065_);
if (v___x_3066_ == 0)
{
lean_object* v___x_3067_; 
lean_dec(v_v_3064_);
lean_dec_ref(v_bs_3061_);
v___x_3067_ = lean_box(0);
return v___x_3067_;
}
else
{
lean_object* v___x_3068_; lean_object* v_bs_x27_3069_; size_t v___x_3070_; size_t v___x_3071_; lean_object* v___x_3072_; 
v___x_3068_ = lean_unsigned_to_nat(0u);
v_bs_x27_3069_ = lean_array_uset(v_bs_3061_, v_i_3060_, v___x_3068_);
v___x_3070_ = ((size_t)1ULL);
v___x_3071_ = lean_usize_add(v_i_3060_, v___x_3070_);
v___x_3072_ = lean_array_uset(v_bs_x27_3069_, v_i_3060_, v_v_3064_);
v_i_3060_ = v___x_3071_;
v_bs_3061_ = v___x_3072_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0___boxed(lean_object* v_sz_3074_, lean_object* v_i_3075_, lean_object* v_bs_3076_){
_start:
{
size_t v_sz_boxed_3077_; size_t v_i_boxed_3078_; lean_object* v_res_3079_; 
v_sz_boxed_3077_ = lean_unbox_usize(v_sz_3074_);
lean_dec(v_sz_3074_);
v_i_boxed_3078_ = lean_unbox_usize(v_i_3075_);
lean_dec(v_i_3075_);
v_res_3079_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0(v_sz_boxed_3077_, v_i_boxed_3078_, v_bs_3076_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit(lean_object* v_x_3085_, lean_object* v_a_3086_, lean_object* v_a_3087_){
_start:
{
lean_object* v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = ((lean_object*)(l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1));
lean_inc(v_x_3085_);
v___x_3089_ = l_Lean_Syntax_isOfKind(v_x_3085_, v___x_3088_);
if (v___x_3089_ == 0)
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
lean_dec(v_x_3085_);
v___x_3090_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3091_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3091_, 0, v___x_3090_);
lean_ctor_set(v___x_3091_, 1, v_a_3087_);
return v___x_3091_;
}
else
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; uint8_t v___x_3095_; 
v___x_3092_ = lean_unsigned_to_nat(1u);
v___x_3093_ = l_Lean_Syntax_getArg(v_x_3085_, v___x_3092_);
v___x_3094_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v___x_3093_);
v___x_3095_ = l_Lean_Syntax_isOfKind(v___x_3093_, v___x_3094_);
if (v___x_3095_ == 0)
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
lean_dec(v___x_3093_);
lean_dec(v_x_3085_);
v___x_3096_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v_a_3087_);
return v___x_3097_;
}
else
{
lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; size_t v_sz_3101_; size_t v___x_3102_; lean_object* v___x_3103_; 
v___x_3098_ = lean_unsigned_to_nat(2u);
v___x_3099_ = l_Lean_Syntax_getArg(v_x_3085_, v___x_3098_);
v___x_3100_ = l_Lean_Syntax_getArgs(v___x_3099_);
lean_dec(v___x_3099_);
v_sz_3101_ = lean_array_size(v___x_3100_);
v___x_3102_ = ((size_t)0ULL);
v___x_3103_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0(v_sz_3101_, v___x_3102_, v___x_3100_);
if (!lean_is_scalar(v___x_3103_))
{
lean_object* v_val_3106_; lean_object* v___x_3107_; lean_object* v_keyTk_3108_; lean_object* v___x_3109_; 
v_val_3106_ = lean_ctor_get(v___x_3103_, 0);
lean_inc(v_val_3106_);
lean_dec_ref_known(v___x_3103_, 1);
v___x_3107_ = lean_unsigned_to_nat(0u);
v_keyTk_3108_ = l_Lean_Syntax_getArg(v_x_3085_, v___x_3107_);
lean_dec(v_x_3085_);
v___x_3109_ = l_Lean_Fmt_fmt(v_keyTk_3108_, v_a_3086_, v_a_3087_);
if (lean_ptr_tag(v___x_3109_) == 0)
{
lean_object* v_a_3110_; lean_object* v_a_3111_; lean_object* v___x_3112_; 
v_a_3110_ = lean_ctor_get(v___x_3109_, 0);
lean_inc(v_a_3110_);
v_a_3111_ = lean_ctor_get(v___x_3109_, 1);
lean_inc(v_a_3111_);
lean_dec_ref_known(v___x_3109_, 2);
v___x_3112_ = l_Lean_Fmt_fmt(v___x_3093_, v_a_3086_, v_a_3111_);
if (lean_ptr_tag(v___x_3112_) == 0)
{
lean_object* v_a_3113_; lean_object* v_a_3114_; lean_object* v___x_3115_; 
v_a_3113_ = lean_ctor_get(v___x_3112_, 0);
lean_inc(v_a_3113_);
v_a_3114_ = lean_ctor_get(v___x_3112_, 1);
lean_inc(v_a_3114_);
lean_dec_ref_known(v___x_3112_, 2);
v___x_3115_ = l_Lean_Fmt_fmtArray___redArg(v_val_3106_, v_a_3086_, v_a_3114_);
if (lean_ptr_tag(v___x_3115_) == 0)
{
lean_object* v_a_3116_; lean_object* v_a_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3129_; 
v_a_3116_ = lean_ctor_get(v___x_3115_, 0);
v_a_3117_ = lean_ctor_get(v___x_3115_, 1);
v_isSharedCheck_3129_ = !lean_is_exclusive(v___x_3115_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3119_ = v___x_3115_;
v_isShared_3120_ = v_isSharedCheck_3129_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_a_3117_);
lean_inc(v_a_3116_);
lean_dec(v___x_3115_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3129_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3127_; 
v___x_3121_ = lean_mk_empty_array_with_capacity(v___x_3098_);
v___x_3122_ = lean_array_push(v___x_3121_, v_a_3110_);
v___x_3123_ = lean_array_push(v___x_3122_, v_a_3113_);
v___x_3124_ = l_Array_append___redArg(v___x_3123_, v_a_3116_);
lean_dec(v_a_3116_);
v___x_3125_ = l_Lean_Fmt_Layouts_atomic(v___x_3124_);
lean_dec_ref(v___x_3124_);
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 0, v___x_3125_);
v___x_3127_ = v___x_3119_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v___x_3125_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_a_3117_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
return v___x_3127_;
}
}
}
else
{
lean_object* v_a_3130_; lean_object* v_a_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3138_; 
lean_dec(v_a_3113_);
lean_dec(v_a_3110_);
v_a_3130_ = lean_ctor_get(v___x_3115_, 0);
v_a_3131_ = lean_ctor_get(v___x_3115_, 1);
v_isSharedCheck_3138_ = !lean_is_exclusive(v___x_3115_);
if (v_isSharedCheck_3138_ == 0)
{
v___x_3133_ = v___x_3115_;
v_isShared_3134_ = v_isSharedCheck_3138_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_a_3131_);
lean_inc(v_a_3130_);
lean_dec(v___x_3115_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3138_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___x_3136_; 
if (v_isShared_3134_ == 0)
{
v___x_3136_ = v___x_3133_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3137_; 
v_reuseFailAlloc_3137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3137_, 0, v_a_3130_);
lean_ctor_set(v_reuseFailAlloc_3137_, 1, v_a_3131_);
v___x_3136_ = v_reuseFailAlloc_3137_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
return v___x_3136_;
}
}
}
}
else
{
lean_dec(v_a_3110_);
lean_dec(v_val_3106_);
return v___x_3112_;
}
}
else
{
lean_dec(v_val_3106_);
lean_dec(v___x_3093_);
return v___x_3109_;
}
}
else
{
lean_object* v___x_3104_; lean_object* v___x_3105_; 
lean_dec(v___x_3093_);
lean_dec(v_x_3085_);
v___x_3104_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3105_, 0, v___x_3104_);
lean_ctor_set(v___x_3105_, 1, v_a_3087_);
return v___x_3105_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleTargetKeyLit___boxed(lean_object* v_x_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_){
_start:
{
lean_object* v_res_3142_; 
v_res_3142_ = l_Lake_Formatters_fmtModuleTargetKeyLit(v_x_3139_, v_a_3140_, v_a_3141_);
lean_dec_ref(v_a_3140_);
return v_res_3142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1(){
_start:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
v___x_3149_ = l_Lean_Fmt_fmtAttribute;
v___x_3150_ = ((lean_object*)(l_Lake_Formatters_fmtModuleTargetKeyLit___closed__1));
v___x_3151_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___closed__1));
v___x_3152_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtModuleTargetKeyLit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3149_, v___x_3150_, v___x_3151_, v___x_3152_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___boxed(lean_object* v_a_3155_){
_start:
{
lean_object* v_res_3156_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1();
v_res_3156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3156_, 0, _res.v0);
}
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit(lean_object* v_x_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v___y_3166_; lean_object* v___y_3167_; lean_object* v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___x_3228_; uint8_t v___x_3229_; 
v___x_3228_ = ((lean_object*)(l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1));
lean_inc(v_x_3162_);
v___x_3229_ = l_Lean_Syntax_isOfKind(v_x_3162_, v___x_3228_);
if (v___x_3229_ == 0)
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
lean_dec(v_x_3162_);
v___x_3230_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3231_, 0, v___x_3230_);
lean_ctor_set(v___x_3231_, 1, v_a_3164_);
return v___x_3231_;
}
else
{
lean_object* v___x_3232_; lean_object* v_keyTk_3233_; lean_object* v___y_3235_; lean_object* v_slashTk_x3f_3236_; lean_object* v_targetLit_x3f_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___x_3263_; lean_object* v_pkg_x3f_3265_; lean_object* v___y_3266_; lean_object* v___y_3267_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
v___x_3232_ = lean_unsigned_to_nat(0u);
v_keyTk_3233_ = l_Lean_Syntax_getArg(v_x_3162_, v___x_3232_);
v___x_3263_ = lean_unsigned_to_nat(1u);
v___x_3283_ = l_Lean_Syntax_getArg(v_x_3162_, v___x_3263_);
v___x_3284_ = l_Lean_Syntax_isNone(v___x_3283_);
if (v___x_3284_ == 0)
{
uint8_t v___x_3285_; 
lean_inc(v___x_3283_);
v___x_3285_ = l_Lean_Syntax_matchesNull(v___x_3283_, v___x_3263_);
if (v___x_3285_ == 0)
{
lean_object* v___x_3286_; lean_object* v___x_3287_; 
lean_dec(v___x_3283_);
lean_dec(v_keyTk_3233_);
lean_dec(v_x_3162_);
v___x_3286_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3287_, 0, v___x_3286_);
lean_ctor_set(v___x_3287_, 1, v_a_3164_);
return v___x_3287_;
}
else
{
lean_object* v_pkg_x3f_3288_; lean_object* v___x_3289_; uint8_t v___x_3290_; 
v_pkg_x3f_3288_ = l_Lean_Syntax_getArg(v___x_3283_, v___x_3232_);
lean_dec(v___x_3283_);
v___x_3289_ = ((lean_object*)(l_Lake_Formatters_fmtGetConfig___closed__5));
lean_inc(v_pkg_x3f_3288_);
v___x_3290_ = l_Lean_Syntax_isOfKind(v_pkg_x3f_3288_, v___x_3289_);
if (v___x_3290_ == 0)
{
lean_object* v___x_3291_; lean_object* v___x_3292_; 
lean_dec(v_pkg_x3f_3288_);
lean_dec(v_keyTk_3233_);
lean_dec(v_x_3162_);
v___x_3291_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3291_);
lean_ctor_set(v___x_3292_, 1, v_a_3164_);
return v___x_3292_;
}
else
{
lean_object* v___x_3293_; 
v___x_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3293_, 0, v_pkg_x3f_3288_);
v_pkg_x3f_3265_ = v___x_3293_;
v___y_3266_ = v_a_3163_;
v___y_3267_ = v_a_3164_;
goto v___jp_3264_;
}
}
}
else
{
lean_object* v___x_3294_; 
lean_dec(v___x_3283_);
v___x_3294_ = lean_box(0);
v_pkg_x3f_3265_ = v___x_3294_;
v___y_3266_ = v_a_3163_;
v___y_3267_ = v_a_3164_;
goto v___jp_3264_;
}
v___jp_3234_:
{
lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; size_t v_sz_3243_; size_t v___x_3244_; lean_object* v___x_3245_; 
v___x_3240_ = lean_unsigned_to_nat(3u);
v___x_3241_ = l_Lean_Syntax_getArg(v_x_3162_, v___x_3240_);
lean_dec(v_x_3162_);
v___x_3242_ = l_Lean_Syntax_getArgs(v___x_3241_);
lean_dec(v___x_3241_);
v_sz_3243_ = lean_array_size(v___x_3242_);
v___x_3244_ = ((size_t)0ULL);
v___x_3245_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Formatters_fmtModuleTargetKeyLit_spec__0(v_sz_3243_, v___x_3244_, v___x_3242_);
if (!lean_is_scalar(v___x_3245_))
{
lean_object* v_val_3248_; lean_object* v___x_3249_; 
v_val_3248_ = lean_ctor_get(v___x_3245_, 0);
lean_inc(v_val_3248_);
lean_dec_ref_known(v___x_3245_, 1);
v___x_3249_ = l_Lean_Fmt_fmt(v_keyTk_3233_, v___y_3238_, v___y_3239_);
if (lean_ptr_tag(v___x_3249_) == 0)
{
if (!lean_is_scalar(v___y_3235_))
{
lean_object* v_a_3253_; lean_object* v_a_3254_; lean_object* v_val_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3262_; 
v_a_3253_ = lean_ctor_get(v___x_3249_, 0);
lean_inc(v_a_3253_);
v_a_3254_ = lean_ctor_get(v___x_3249_, 1);
lean_inc(v_a_3254_);
lean_dec_ref_known(v___x_3249_, 2);
v_val_3255_ = lean_ctor_get(v___y_3235_, 0);
v_isSharedCheck_3262_ = !lean_is_exclusive(v___y_3235_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_3257_ = v___y_3235_;
v_isShared_3258_ = v_isSharedCheck_3262_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_val_3255_);
lean_dec(v___y_3235_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3262_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3260_; 
if (v_isShared_3258_ == 0)
{
v___x_3260_ = v___x_3257_;
goto v_reusejp_3259_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v_val_3255_);
v___x_3260_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3259_;
}
v_reusejp_3259_:
{
v___y_3204_ = v_targetLit_x3f_3237_;
v___y_3205_ = v_slashTk_x3f_3236_;
v___y_3206_ = v_a_3253_;
v___y_3207_ = v_a_3254_;
v___y_3208_ = v_val_3248_;
v___y_3209_ = v___y_3238_;
v___y_3210_ = v___x_3260_;
goto v___jp_3203_;
}
}
}
else
{
lean_object* v_a_3250_; lean_object* v_a_3251_; lean_object* v___x_3252_; 
v_a_3250_ = lean_ctor_get(v___x_3249_, 0);
lean_inc(v_a_3250_);
v_a_3251_ = lean_ctor_get(v___x_3249_, 1);
lean_inc(v_a_3251_);
lean_dec_ref_known(v___x_3249_, 2);
v___x_3252_ = lean_box(0);
v___y_3204_ = v_targetLit_x3f_3237_;
v___y_3205_ = v_slashTk_x3f_3236_;
v___y_3206_ = v_a_3250_;
v___y_3207_ = v_a_3251_;
v___y_3208_ = v_val_3248_;
v___y_3209_ = v___y_3238_;
v___y_3210_ = v___x_3252_;
goto v___jp_3203_;
}
}
else
{
lean_dec(v_val_3248_);
lean_dec(v_targetLit_x3f_3237_);
lean_dec(v_slashTk_x3f_3236_);
lean_dec(v___y_3235_);
return v___x_3249_;
}
}
else
{
lean_object* v___x_3246_; lean_object* v___x_3247_; 
lean_dec(v_targetLit_x3f_3237_);
lean_dec(v_slashTk_x3f_3236_);
lean_dec(v___y_3235_);
lean_dec(v_keyTk_3233_);
v___x_3246_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3246_);
lean_ctor_set(v___x_3247_, 1, v___y_3239_);
return v___x_3247_;
}
}
v___jp_3264_:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v___x_3268_ = lean_unsigned_to_nat(2u);
v___x_3269_ = l_Lean_Syntax_getArg(v_x_3162_, v___x_3268_);
v___x_3270_ = l_Lean_Syntax_isNone(v___x_3269_);
if (v___x_3270_ == 0)
{
uint8_t v___x_3271_; 
lean_inc(v___x_3269_);
v___x_3271_ = l_Lean_Syntax_matchesNull(v___x_3269_, v___x_3268_);
if (v___x_3271_ == 0)
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
lean_dec(v___x_3269_);
lean_dec(v_pkg_x3f_3265_);
lean_dec(v_keyTk_3233_);
lean_dec(v_x_3162_);
v___x_3272_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3273_, 0, v___x_3272_);
lean_ctor_set(v___x_3273_, 1, v___y_3267_);
return v___x_3273_;
}
else
{
lean_object* v_targetLit_x3f_3274_; lean_object* v___x_3275_; uint8_t v___x_3276_; 
v_targetLit_x3f_3274_ = l_Lean_Syntax_getArg(v___x_3269_, v___x_3263_);
v___x_3275_ = ((lean_object*)(l_Lake_Formatters_fmtPackageTargetLit___closed__1));
lean_inc(v_targetLit_x3f_3274_);
v___x_3276_ = l_Lean_Syntax_isOfKind(v_targetLit_x3f_3274_, v___x_3275_);
if (v___x_3276_ == 0)
{
lean_object* v___x_3277_; lean_object* v___x_3278_; 
lean_dec(v_targetLit_x3f_3274_);
lean_dec(v___x_3269_);
lean_dec(v_pkg_x3f_3265_);
lean_dec(v_keyTk_3233_);
lean_dec(v_x_3162_);
v___x_3277_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3278_, 0, v___x_3277_);
lean_ctor_set(v___x_3278_, 1, v___y_3267_);
return v___x_3278_;
}
else
{
lean_object* v_slashTk_x3f_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; 
v_slashTk_x3f_3279_ = l_Lean_Syntax_getArg(v___x_3269_, v___x_3232_);
lean_dec(v___x_3269_);
v___x_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3280_, 0, v_slashTk_x3f_3279_);
v___x_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3281_, 0, v_targetLit_x3f_3274_);
v___y_3235_ = v_pkg_x3f_3265_;
v_slashTk_x3f_3236_ = v___x_3280_;
v_targetLit_x3f_3237_ = v___x_3281_;
v___y_3238_ = v___y_3266_;
v___y_3239_ = v___y_3267_;
goto v___jp_3234_;
}
}
}
else
{
lean_object* v___x_3282_; 
lean_dec(v___x_3269_);
v___x_3282_ = lean_box(0);
v___y_3235_ = v_pkg_x3f_3265_;
v_slashTk_x3f_3236_ = v___x_3282_;
v_targetLit_x3f_3237_ = v___x_3282_;
v___y_3238_ = v___y_3266_;
v___y_3239_ = v___y_3267_;
goto v___jp_3234_;
}
}
}
v___jp_3165_:
{
lean_object* v___x_3173_; 
v___x_3173_ = l_Lean_Fmt_fmt_x3f(v___y_3172_, v___y_3171_, v___y_3166_);
if (lean_ptr_tag(v___x_3173_) == 0)
{
lean_object* v_a_3174_; lean_object* v_a_3175_; lean_object* v___x_3176_; 
v_a_3174_ = lean_ctor_get(v___x_3173_, 0);
lean_inc(v_a_3174_);
v_a_3175_ = lean_ctor_get(v___x_3173_, 1);
lean_inc(v_a_3175_);
lean_dec_ref_known(v___x_3173_, 2);
v___x_3176_ = l_Lean_Fmt_fmtArray___redArg(v___y_3170_, v___y_3171_, v_a_3175_);
if (lean_ptr_tag(v___x_3176_) == 0)
{
lean_object* v_a_3177_; lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3193_; 
v_a_3177_ = lean_ctor_get(v___x_3176_, 0);
v_a_3178_ = lean_ctor_get(v___x_3176_, 1);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3176_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3180_ = v___x_3176_;
v_isShared_3181_ = v_isSharedCheck_3193_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_inc(v_a_3177_);
lean_dec(v___x_3176_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3193_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3191_; 
v___x_3182_ = lean_unsigned_to_nat(4u);
v___x_3183_ = lean_mk_empty_array_with_capacity(v___x_3182_);
v___x_3184_ = lean_array_push(v___x_3183_, v___y_3167_);
v___x_3185_ = lean_array_push(v___x_3184_, v___y_3169_);
v___x_3186_ = lean_array_push(v___x_3185_, v___y_3168_);
v___x_3187_ = lean_array_push(v___x_3186_, v_a_3174_);
v___x_3188_ = l_Array_append___redArg(v___x_3187_, v_a_3177_);
lean_dec(v_a_3177_);
v___x_3189_ = l_Lean_Fmt_Layouts_atomic(v___x_3188_);
lean_dec_ref(v___x_3188_);
if (v_isShared_3181_ == 0)
{
lean_ctor_set(v___x_3180_, 0, v___x_3189_);
v___x_3191_ = v___x_3180_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v___x_3189_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v_a_3178_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
else
{
lean_object* v_a_3194_; lean_object* v_a_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3202_; 
lean_dec(v_a_3174_);
lean_dec_ref(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec_ref(v___y_3167_);
v_a_3194_ = lean_ctor_get(v___x_3176_, 0);
v_a_3195_ = lean_ctor_get(v___x_3176_, 1);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3176_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3197_ = v___x_3176_;
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_a_3195_);
lean_inc(v_a_3194_);
lean_dec(v___x_3176_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3200_; 
if (v_isShared_3198_ == 0)
{
v___x_3200_ = v___x_3197_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_a_3194_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_a_3195_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
else
{
lean_dec_ref(v___y_3170_);
lean_dec_ref(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec_ref(v___y_3167_);
return v___x_3173_;
}
}
v___jp_3203_:
{
lean_object* v___x_3211_; 
v___x_3211_ = l_Lean_Fmt_fmt_x3f(v___y_3210_, v___y_3209_, v___y_3207_);
if (lean_ptr_tag(v___x_3211_) == 0)
{
lean_object* v_a_3212_; lean_object* v_a_3213_; lean_object* v___x_3214_; 
v_a_3212_ = lean_ctor_get(v___x_3211_, 0);
lean_inc(v_a_3212_);
v_a_3213_ = lean_ctor_get(v___x_3211_, 1);
lean_inc(v_a_3213_);
lean_dec_ref_known(v___x_3211_, 2);
v___x_3214_ = l_Lean_Fmt_fmt_x3f(v___y_3205_, v___y_3209_, v_a_3213_);
if (lean_ptr_tag(v___x_3214_) == 0)
{
if (!lean_is_scalar(v___y_3204_))
{
lean_object* v_a_3218_; lean_object* v_a_3219_; lean_object* v_val_3220_; lean_object* v___x_3222_; uint8_t v_isShared_3223_; uint8_t v_isSharedCheck_3227_; 
v_a_3218_ = lean_ctor_get(v___x_3214_, 0);
lean_inc(v_a_3218_);
v_a_3219_ = lean_ctor_get(v___x_3214_, 1);
lean_inc(v_a_3219_);
lean_dec_ref_known(v___x_3214_, 2);
v_val_3220_ = lean_ctor_get(v___y_3204_, 0);
v_isSharedCheck_3227_ = !lean_is_exclusive(v___y_3204_);
if (v_isSharedCheck_3227_ == 0)
{
v___x_3222_ = v___y_3204_;
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
else
{
lean_inc(v_val_3220_);
lean_dec(v___y_3204_);
v___x_3222_ = lean_box(0);
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
v_resetjp_3221_:
{
lean_object* v___x_3225_; 
if (v_isShared_3223_ == 0)
{
v___x_3225_ = v___x_3222_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3226_; 
v_reuseFailAlloc_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3226_, 0, v_val_3220_);
v___x_3225_ = v_reuseFailAlloc_3226_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
v___y_3166_ = v_a_3219_;
v___y_3167_ = v___y_3206_;
v___y_3168_ = v_a_3218_;
v___y_3169_ = v_a_3212_;
v___y_3170_ = v___y_3208_;
v___y_3171_ = v___y_3209_;
v___y_3172_ = v___x_3225_;
goto v___jp_3165_;
}
}
}
else
{
lean_object* v_a_3215_; lean_object* v_a_3216_; lean_object* v___x_3217_; 
v_a_3215_ = lean_ctor_get(v___x_3214_, 0);
lean_inc(v_a_3215_);
v_a_3216_ = lean_ctor_get(v___x_3214_, 1);
lean_inc(v_a_3216_);
lean_dec_ref_known(v___x_3214_, 2);
v___x_3217_ = lean_box(0);
v___y_3166_ = v_a_3216_;
v___y_3167_ = v___y_3206_;
v___y_3168_ = v_a_3215_;
v___y_3169_ = v_a_3212_;
v___y_3170_ = v___y_3208_;
v___y_3171_ = v___y_3209_;
v___y_3172_ = v___x_3217_;
goto v___jp_3165_;
}
}
else
{
lean_dec(v_a_3212_);
lean_dec_ref(v___y_3208_);
lean_dec_ref(v___y_3206_);
lean_dec(v___y_3204_);
return v___x_3214_;
}
}
else
{
lean_dec_ref(v___y_3208_);
lean_dec_ref(v___y_3206_);
lean_dec(v___y_3205_);
lean_dec(v___y_3204_);
return v___x_3211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageTargetKeyLit___boxed(lean_object* v_x_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_){
_start:
{
lean_object* v_res_3298_; 
v_res_3298_ = l_Lake_Formatters_fmtPackageTargetKeyLit(v_x_3295_, v_a_3296_, v_a_3297_);
lean_dec_ref(v_a_3296_);
return v_res_3298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1(){
_start:
{
lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; 
v___x_3305_ = l_Lean_Fmt_fmtAttribute;
v___x_3306_ = ((lean_object*)(l_Lake_Formatters_fmtPackageTargetKeyLit___closed__1));
v___x_3307_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___closed__1));
v___x_3308_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPackageTargetKeyLit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3305_, v___x_3306_, v___x_3307_, v___x_3308_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___boxed(lean_object* v_a_3311_){
_start:
{
lean_object* v_res_3312_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1();
v_res_3312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3312_, 0, _res.v0);
}
return v_res_3312_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f(lean_object* v_stx_3323_){
_start:
{
lean_object* v___x_3324_; uint8_t v___x_3325_; 
v___x_3324_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1));
lean_inc(v_stx_3323_);
v___x_3325_ = l_Lean_Syntax_isOfKind(v_stx_3323_, v___x_3324_);
if (v___x_3325_ == 0)
{
lean_object* v___x_3326_; 
lean_dec(v_stx_3323_);
v___x_3326_ = lean_box(0);
return v___x_3326_;
}
else
{
lean_object* v___x_3327_; lean_object* v_thenBranch_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; 
v___x_3327_ = lean_unsigned_to_nat(4u);
v_thenBranch_3328_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3327_);
v___x_3329_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3));
lean_inc(v_thenBranch_3328_);
v___x_3330_ = l_Lean_Syntax_isOfKind(v_thenBranch_3328_, v___x_3329_);
if (v___x_3330_ == 0)
{
lean_object* v___x_3331_; 
lean_dec(v_thenBranch_3328_);
lean_dec(v_stx_3323_);
v___x_3331_ = lean_box(0);
return v___x_3331_;
}
else
{
lean_object* v___x_3332_; lean_object* v_metaTk_3333_; lean_object* v___x_3334_; lean_object* v_ifTk_3335_; lean_object* v___x_3336_; lean_object* v_cond_3337_; lean_object* v___x_3338_; lean_object* v_thenTk_3339_; lean_object* v_elseTk_x3f_3341_; lean_object* v_elseBranch_x3f_3342_; lean_object* v___x_3345_; lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3332_ = lean_unsigned_to_nat(0u);
v_metaTk_3333_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3332_);
v___x_3334_ = lean_unsigned_to_nat(1u);
v_ifTk_3335_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3334_);
v___x_3336_ = lean_unsigned_to_nat(2u);
v_cond_3337_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3336_);
v___x_3338_ = lean_unsigned_to_nat(3u);
v_thenTk_3339_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3338_);
v___x_3345_ = lean_unsigned_to_nat(5u);
v___x_3346_ = l_Lean_Syntax_getArg(v_stx_3323_, v___x_3345_);
lean_dec(v_stx_3323_);
v___x_3347_ = l_Lean_Syntax_isNone(v___x_3346_);
if (v___x_3347_ == 0)
{
uint8_t v___x_3348_; 
lean_inc(v___x_3346_);
v___x_3348_ = l_Lean_Syntax_matchesNull(v___x_3346_, v___x_3336_);
if (v___x_3348_ == 0)
{
lean_object* v___x_3349_; 
lean_dec(v___x_3346_);
lean_dec(v_thenTk_3339_);
lean_dec(v_cond_3337_);
lean_dec(v_ifTk_3335_);
lean_dec(v_metaTk_3333_);
lean_dec(v_thenBranch_3328_);
v___x_3349_ = lean_box(0);
return v___x_3349_;
}
else
{
lean_object* v_elseBranch_x3f_3350_; uint8_t v___x_3351_; 
v_elseBranch_x3f_3350_ = l_Lean_Syntax_getArg(v___x_3346_, v___x_3334_);
lean_inc(v_elseBranch_x3f_3350_);
v___x_3351_ = l_Lean_Syntax_isOfKind(v_elseBranch_x3f_3350_, v___x_3329_);
if (v___x_3351_ == 0)
{
lean_object* v___x_3352_; 
lean_dec(v_elseBranch_x3f_3350_);
lean_dec(v___x_3346_);
lean_dec(v_thenTk_3339_);
lean_dec(v_cond_3337_);
lean_dec(v_ifTk_3335_);
lean_dec(v_metaTk_3333_);
lean_dec(v_thenBranch_3328_);
v___x_3352_ = lean_box(0);
return v___x_3352_;
}
else
{
lean_object* v_elseTk_x3f_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
v_elseTk_x3f_3353_ = l_Lean_Syntax_getArg(v___x_3346_, v___x_3332_);
lean_dec(v___x_3346_);
v___x_3354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3354_, 0, v_elseTk_x3f_3353_);
v___x_3355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3355_, 0, v_elseBranch_x3f_3350_);
v_elseTk_x3f_3341_ = v___x_3354_;
v_elseBranch_x3f_3342_ = v___x_3355_;
goto v___jp_3340_;
}
}
}
else
{
lean_object* v___x_3356_; 
lean_dec(v___x_3346_);
v___x_3356_ = lean_box(0);
v_elseTk_x3f_3341_ = v___x_3356_;
v_elseBranch_x3f_3342_ = v___x_3356_;
goto v___jp_3340_;
}
v___jp_3340_:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; 
v___x_3343_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3343_, 0, v_metaTk_3333_);
lean_ctor_set(v___x_3343_, 1, v_ifTk_3335_);
lean_ctor_set(v___x_3343_, 2, v_cond_3337_);
lean_ctor_set(v___x_3343_, 3, v_thenTk_3339_);
lean_ctor_set(v___x_3343_, 4, v_thenBranch_3328_);
lean_ctor_set(v___x_3343_, 5, v_elseTk_x3f_3341_);
lean_ctor_set(v___x_3343_, 6, v_elseBranch_x3f_3342_);
v___x_3344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3344_, 0, v___x_3343_);
return v___x_3344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0(size_t v_sz_3357_, size_t v_i_3358_, lean_object* v_bs_3359_){
_start:
{
uint8_t v___x_3360_; 
v___x_3360_ = lean_usize_dec_lt(v_i_3358_, v_sz_3357_);
if (v___x_3360_ == 0)
{
lean_object* v___x_3361_; 
v___x_3361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3361_, 0, v_bs_3359_);
return v___x_3361_;
}
else
{
lean_object* v_v_3362_; lean_object* v___x_3363_; lean_object* v_bs_x27_3364_; size_t v___x_3365_; size_t v___x_3366_; lean_object* v___x_3367_; 
v_v_3362_ = lean_array_uget(v_bs_3359_, v_i_3358_);
v___x_3363_ = lean_unsigned_to_nat(0u);
v_bs_x27_3364_ = lean_array_uset(v_bs_3359_, v_i_3358_, v___x_3363_);
v___x_3365_ = ((size_t)1ULL);
v___x_3366_ = lean_usize_add(v_i_3358_, v___x_3365_);
v___x_3367_ = lean_array_uset(v_bs_x27_3364_, v_i_3358_, v_v_3362_);
v_i_3358_ = v___x_3366_;
v_bs_3359_ = v___x_3367_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0___boxed(lean_object* v_sz_3369_, lean_object* v_i_3370_, lean_object* v_bs_3371_){
_start:
{
size_t v_sz_boxed_3372_; size_t v_i_boxed_3373_; lean_object* v_res_3374_; 
v_sz_boxed_3372_ = lean_unbox_usize(v_sz_3369_);
lean_dec(v_sz_3369_);
v_i_boxed_3373_ = lean_unbox_usize(v_i_3370_);
lean_dec(v_i_3370_);
v_res_3374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0(v_sz_boxed_3372_, v_i_boxed_3373_, v_bs_3371_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch(lean_object* v_head_3378_, lean_object* v_kwTk_3379_, lean_object* v_branch_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_){
_start:
{
lean_object* v___x_3383_; uint8_t v___x_3384_; 
v___x_3383_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3));
lean_inc(v_branch_3380_);
v___x_3384_ = l_Lean_Syntax_isOfKind(v_branch_3380_, v___x_3383_);
if (v___x_3384_ == 0)
{
lean_object* v___x_3385_; lean_object* v___x_3386_; 
lean_dec(v_branch_3380_);
lean_dec(v_kwTk_3379_);
lean_dec_ref(v_head_3378_);
v___x_3385_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
lean_ctor_set(v___x_3386_, 1, v_a_3382_);
return v___x_3386_;
}
else
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; uint8_t v___x_3390_; 
v___x_3387_ = lean_unsigned_to_nat(0u);
v___x_3388_ = l_Lean_Syntax_getArg(v_branch_3380_, v___x_3387_);
lean_dec(v_branch_3380_);
v___x_3389_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___closed__1));
lean_inc(v___x_3388_);
v___x_3390_ = l_Lean_Syntax_isOfKind(v___x_3388_, v___x_3389_);
if (v___x_3390_ == 0)
{
lean_object* v___x_3391_; 
lean_inc(v_kwTk_3379_);
v___x_3391_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_kwTk_3379_, v___x_3384_, v_a_3381_, v_a_3382_);
if (lean_ptr_tag(v___x_3391_) == 0)
{
lean_object* v_a_3392_; lean_object* v_a_3393_; lean_object* v___x_3394_; 
v_a_3392_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_a_3392_);
v_a_3393_ = lean_ctor_get(v___x_3391_, 1);
lean_inc(v_a_3393_);
lean_dec_ref_known(v___x_3391_, 2);
v___x_3394_ = l_Lean_Fmt_fmt(v_kwTk_3379_, v_a_3381_, v_a_3393_);
if (lean_ptr_tag(v___x_3394_) == 0)
{
lean_object* v_a_3395_; lean_object* v_a_3396_; lean_object* v___x_3397_; 
v_a_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_a_3395_);
v_a_3396_ = lean_ctor_get(v___x_3394_, 1);
lean_inc(v_a_3396_);
lean_dec_ref_known(v___x_3394_, 2);
v___x_3397_ = l_Lean_Fmt_fmt(v___x_3388_, v_a_3381_, v_a_3396_);
if (lean_ptr_tag(v___x_3397_) == 0)
{
lean_object* v_a_3398_; lean_object* v_a_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3418_; 
v_a_3398_ = lean_ctor_get(v___x_3397_, 0);
v_a_3399_ = lean_ctor_get(v___x_3397_, 1);
v_isSharedCheck_3418_ = !lean_is_exclusive(v___x_3397_);
if (v_isSharedCheck_3418_ == 0)
{
v___x_3401_ = v___x_3397_;
v_isShared_3402_ = v_isSharedCheck_3418_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_a_3399_);
lean_inc(v_a_3398_);
lean_dec(v___x_3397_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3418_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3416_; 
v___x_3403_ = lean_unsigned_to_nat(2u);
v___x_3404_ = lean_mk_empty_array_with_capacity(v___x_3403_);
v___x_3405_ = lean_array_push(v___x_3404_, v_head_3378_);
v___x_3406_ = lean_array_push(v___x_3405_, v_a_3395_);
v___x_3407_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3406_);
lean_dec_ref(v___x_3406_);
v___x_3408_ = lean_unsigned_to_nat(3u);
v___x_3409_ = lean_mk_empty_array_with_capacity(v___x_3408_);
v___x_3410_ = lean_array_push(v___x_3409_, v___x_3407_);
v___x_3411_ = lean_array_push(v___x_3410_, v_a_3392_);
v___x_3412_ = lean_array_push(v___x_3411_, v_a_3398_);
v___x_3413_ = l_Lean_Fmt_Layouts_retainedWhitespace(v___x_3412_);
lean_dec_ref(v___x_3412_);
v___x_3414_ = l_Lean_Fmt_TaggedDoc_nested(v___x_3413_);
if (v_isShared_3402_ == 0)
{
lean_ctor_set(v___x_3401_, 0, v___x_3414_);
v___x_3416_ = v___x_3401_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3417_; 
v_reuseFailAlloc_3417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3417_, 0, v___x_3414_);
lean_ctor_set(v_reuseFailAlloc_3417_, 1, v_a_3399_);
v___x_3416_ = v_reuseFailAlloc_3417_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
return v___x_3416_;
}
}
}
else
{
lean_dec(v_a_3395_);
lean_dec(v_a_3392_);
lean_dec_ref(v_head_3378_);
return v___x_3397_;
}
}
else
{
lean_dec(v_a_3392_);
lean_dec(v___x_3388_);
lean_dec_ref(v_head_3378_);
return v___x_3394_;
}
}
else
{
lean_dec(v___x_3388_);
lean_dec(v_kwTk_3379_);
lean_dec_ref(v_head_3378_);
return v___x_3391_;
}
}
else
{
lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; size_t v_sz_3422_; size_t v___x_3423_; lean_object* v___x_3424_; 
v___x_3419_ = lean_unsigned_to_nat(1u);
v___x_3420_ = l_Lean_Syntax_getArg(v___x_3388_, v___x_3419_);
v___x_3421_ = l_Lean_Syntax_getArgs(v___x_3420_);
lean_dec(v___x_3420_);
v_sz_3422_ = lean_array_size(v___x_3421_);
v___x_3423_ = ((size_t)0ULL);
v___x_3424_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch_spec__0(v_sz_3422_, v___x_3423_, v___x_3421_);
if (!lean_is_scalar(v___x_3424_))
{
lean_object* v_val_3453_; lean_object* v_doTk_3454_; lean_object* v___x_3455_; 
v_val_3453_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_val_3453_);
lean_dec_ref_known(v___x_3424_, 1);
v_doTk_3454_ = l_Lean_Syntax_getArg(v___x_3388_, v___x_3387_);
lean_dec(v___x_3388_);
lean_inc(v_doTk_3454_);
v___x_3455_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_doTk_3454_, v___x_3384_, v_a_3381_, v_a_3382_);
if (lean_ptr_tag(v___x_3455_) == 0)
{
lean_object* v_a_3456_; lean_object* v_a_3457_; lean_object* v___x_3458_; 
v_a_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc(v_a_3456_);
v_a_3457_ = lean_ctor_get(v___x_3455_, 1);
lean_inc(v_a_3457_);
lean_dec_ref_known(v___x_3455_, 2);
v___x_3458_ = l_Lean_Fmt_fmt(v_kwTk_3379_, v_a_3381_, v_a_3457_);
if (lean_ptr_tag(v___x_3458_) == 0)
{
lean_object* v_a_3459_; lean_object* v_a_3460_; lean_object* v___x_3461_; 
v_a_3459_ = lean_ctor_get(v___x_3458_, 0);
lean_inc(v_a_3459_);
v_a_3460_ = lean_ctor_get(v___x_3458_, 1);
lean_inc(v_a_3460_);
lean_dec_ref_known(v___x_3458_, 2);
v___x_3461_ = l_Lean_Fmt_fmt(v_doTk_3454_, v_a_3381_, v_a_3460_);
if (lean_ptr_tag(v___x_3461_) == 0)
{
lean_object* v_a_3462_; lean_object* v_a_3463_; lean_object* v___x_3464_; 
v_a_3462_ = lean_ctor_get(v___x_3461_, 0);
lean_inc(v_a_3462_);
v_a_3463_ = lean_ctor_get(v___x_3461_, 1);
lean_inc(v_a_3463_);
lean_dec_ref_known(v___x_3461_, 2);
v___x_3464_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(v_val_3453_, v_a_3381_, v_a_3463_);
lean_dec(v_val_3453_);
if (lean_ptr_tag(v___x_3464_) == 0)
{
lean_object* v_a_3465_; lean_object* v_a_3466_; lean_object* v___x_3468_; uint8_t v_isShared_3469_; uint8_t v_isSharedCheck_3484_; 
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
v_a_3466_ = lean_ctor_get(v___x_3464_, 1);
v_isSharedCheck_3484_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3468_ = v___x_3464_;
v_isShared_3469_ = v_isSharedCheck_3484_;
goto v_resetjp_3467_;
}
else
{
lean_inc(v_a_3466_);
lean_inc(v_a_3465_);
lean_dec(v___x_3464_);
v___x_3468_ = lean_box(0);
v_isShared_3469_ = v_isSharedCheck_3484_;
goto v_resetjp_3467_;
}
v_resetjp_3467_:
{
lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3482_; 
v___x_3470_ = lean_unsigned_to_nat(3u);
v___x_3471_ = lean_mk_empty_array_with_capacity(v___x_3470_);
lean_inc_ref(v___x_3471_);
v___x_3472_ = lean_array_push(v___x_3471_, v_head_3378_);
v___x_3473_ = lean_array_push(v___x_3472_, v_a_3459_);
v___x_3474_ = lean_array_push(v___x_3473_, v_a_3462_);
v___x_3475_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3474_);
lean_dec_ref(v___x_3474_);
v___x_3476_ = lean_array_push(v___x_3471_, v___x_3475_);
v___x_3477_ = lean_array_push(v___x_3476_, v_a_3456_);
v___x_3478_ = lean_array_push(v___x_3477_, v_a_3465_);
v___x_3479_ = l_Lean_Fmt_Layouts_retainedWhitespace(v___x_3478_);
lean_dec_ref(v___x_3478_);
v___x_3480_ = l_Lean_Fmt_TaggedDoc_nested(v___x_3479_);
if (v_isShared_3469_ == 0)
{
lean_ctor_set(v___x_3468_, 0, v___x_3480_);
v___x_3482_ = v___x_3468_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3480_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v_a_3466_);
v___x_3482_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
return v___x_3482_;
}
}
}
else
{
lean_dec(v_a_3462_);
lean_dec(v_a_3459_);
lean_dec(v_a_3456_);
lean_dec_ref(v_head_3378_);
return v___x_3464_;
}
}
else
{
lean_dec(v_a_3459_);
lean_dec(v_a_3456_);
lean_dec(v_val_3453_);
lean_dec_ref(v_head_3378_);
return v___x_3461_;
}
}
else
{
lean_dec(v_a_3456_);
lean_dec(v_doTk_3454_);
lean_dec(v_val_3453_);
lean_dec_ref(v_head_3378_);
return v___x_3458_;
}
}
else
{
lean_dec(v_doTk_3454_);
lean_dec(v_val_3453_);
lean_dec(v_kwTk_3379_);
lean_dec_ref(v_head_3378_);
return v___x_3455_;
}
}
else
{
lean_object* v___x_3425_; 
lean_inc(v_kwTk_3379_);
v___x_3425_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_kwTk_3379_, v___x_3384_, v_a_3381_, v_a_3382_);
if (lean_ptr_tag(v___x_3425_) == 0)
{
lean_object* v_a_3426_; lean_object* v_a_3427_; lean_object* v___x_3428_; 
v_a_3426_ = lean_ctor_get(v___x_3425_, 0);
lean_inc(v_a_3426_);
v_a_3427_ = lean_ctor_get(v___x_3425_, 1);
lean_inc(v_a_3427_);
lean_dec_ref_known(v___x_3425_, 2);
v___x_3428_ = l_Lean_Fmt_fmt(v_kwTk_3379_, v_a_3381_, v_a_3427_);
if (lean_ptr_tag(v___x_3428_) == 0)
{
lean_object* v_a_3429_; lean_object* v_a_3430_; lean_object* v___x_3431_; 
v_a_3429_ = lean_ctor_get(v___x_3428_, 0);
lean_inc(v_a_3429_);
v_a_3430_ = lean_ctor_get(v___x_3428_, 1);
lean_inc(v_a_3430_);
lean_dec_ref_known(v___x_3428_, 2);
v___x_3431_ = l_Lean_Fmt_fmt(v___x_3388_, v_a_3381_, v_a_3430_);
if (lean_ptr_tag(v___x_3431_) == 0)
{
lean_object* v_a_3432_; lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3452_; 
v_a_3432_ = lean_ctor_get(v___x_3431_, 0);
v_a_3433_ = lean_ctor_get(v___x_3431_, 1);
v_isSharedCheck_3452_ = !lean_is_exclusive(v___x_3431_);
if (v_isSharedCheck_3452_ == 0)
{
v___x_3435_ = v___x_3431_;
v_isShared_3436_ = v_isSharedCheck_3452_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_inc(v_a_3432_);
lean_dec(v___x_3431_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3452_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3450_; 
v___x_3437_ = lean_unsigned_to_nat(2u);
v___x_3438_ = lean_mk_empty_array_with_capacity(v___x_3437_);
v___x_3439_ = lean_array_push(v___x_3438_, v_head_3378_);
v___x_3440_ = lean_array_push(v___x_3439_, v_a_3429_);
v___x_3441_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3440_);
lean_dec_ref(v___x_3440_);
v___x_3442_ = lean_unsigned_to_nat(3u);
v___x_3443_ = lean_mk_empty_array_with_capacity(v___x_3442_);
v___x_3444_ = lean_array_push(v___x_3443_, v___x_3441_);
v___x_3445_ = lean_array_push(v___x_3444_, v_a_3426_);
v___x_3446_ = lean_array_push(v___x_3445_, v_a_3432_);
v___x_3447_ = l_Lean_Fmt_Layouts_retainedWhitespace(v___x_3446_);
lean_dec_ref(v___x_3446_);
v___x_3448_ = l_Lean_Fmt_TaggedDoc_nested(v___x_3447_);
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 0, v___x_3448_);
v___x_3450_ = v___x_3435_;
goto v_reusejp_3449_;
}
else
{
lean_object* v_reuseFailAlloc_3451_; 
v_reuseFailAlloc_3451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3451_, 0, v___x_3448_);
lean_ctor_set(v_reuseFailAlloc_3451_, 1, v_a_3433_);
v___x_3450_ = v_reuseFailAlloc_3451_;
goto v_reusejp_3449_;
}
v_reusejp_3449_:
{
return v___x_3450_;
}
}
}
else
{
lean_dec(v_a_3429_);
lean_dec(v_a_3426_);
lean_dec_ref(v_head_3378_);
return v___x_3431_;
}
}
else
{
lean_dec(v_a_3426_);
lean_dec(v___x_3388_);
lean_dec_ref(v_head_3378_);
return v___x_3428_;
}
}
else
{
lean_dec(v___x_3388_);
lean_dec(v_kwTk_3379_);
lean_dec_ref(v_head_3378_);
return v___x_3425_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch___boxed(lean_object* v_head_3485_, lean_object* v_kwTk_3486_, lean_object* v_branch_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch(v_head_3485_, v_kwTk_3486_, v_branch_3487_, v_a_3488_, v_a_3489_);
lean_dec_ref(v_a_3488_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain(lean_object* v_head_3491_, lean_object* v_c_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_){
_start:
{
lean_object* v_metaTk_3495_; lean_object* v_ifTk_3496_; lean_object* v_cond_3497_; lean_object* v_thenTk_3498_; lean_object* v_thenBranch_3499_; lean_object* v_elseTk_x3f_3500_; lean_object* v_elseBranch_x3f_3501_; lean_object* v___x_3502_; 
v_metaTk_3495_ = lean_ctor_get(v_c_3492_, 0);
lean_inc(v_metaTk_3495_);
v_ifTk_3496_ = lean_ctor_get(v_c_3492_, 1);
lean_inc(v_ifTk_3496_);
v_cond_3497_ = lean_ctor_get(v_c_3492_, 2);
lean_inc(v_cond_3497_);
v_thenTk_3498_ = lean_ctor_get(v_c_3492_, 3);
lean_inc(v_thenTk_3498_);
v_thenBranch_3499_ = lean_ctor_get(v_c_3492_, 4);
lean_inc(v_thenBranch_3499_);
v_elseTk_x3f_3500_ = lean_ctor_get(v_c_3492_, 5);
lean_inc(v_elseTk_x3f_3500_);
v_elseBranch_x3f_3501_ = lean_ctor_get(v_c_3492_, 6);
lean_inc(v_elseBranch_x3f_3501_);
lean_dec_ref(v_c_3492_);
v___x_3502_ = l_Lean_Fmt_fmt(v_metaTk_3495_, v_a_3493_, v_a_3494_);
if (lean_ptr_tag(v___x_3502_) == 0)
{
lean_object* v_a_3503_; lean_object* v_a_3504_; lean_object* v___x_3505_; 
v_a_3503_ = lean_ctor_get(v___x_3502_, 0);
lean_inc(v_a_3503_);
v_a_3504_ = lean_ctor_get(v___x_3502_, 1);
lean_inc(v_a_3504_);
lean_dec_ref_known(v___x_3502_, 2);
v___x_3505_ = l_Lean_Fmt_fmt(v_ifTk_3496_, v_a_3493_, v_a_3504_);
if (lean_ptr_tag(v___x_3505_) == 0)
{
lean_object* v_a_3506_; lean_object* v_a_3507_; lean_object* v___x_3508_; 
v_a_3506_ = lean_ctor_get(v___x_3505_, 0);
lean_inc(v_a_3506_);
v_a_3507_ = lean_ctor_get(v___x_3505_, 1);
lean_inc(v_a_3507_);
lean_dec_ref_known(v___x_3505_, 2);
v___x_3508_ = l_Lean_Fmt_fmt(v_cond_3497_, v_a_3493_, v_a_3507_);
if (lean_ptr_tag(v___x_3508_) == 0)
{
lean_object* v_a_3509_; lean_object* v_a_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; uint8_t v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; 
v_a_3509_ = lean_ctor_get(v___x_3508_, 0);
lean_inc(v_a_3509_);
v_a_3510_ = lean_ctor_get(v___x_3508_, 1);
lean_inc(v_a_3510_);
lean_dec_ref_known(v___x_3508_, 2);
v___x_3511_ = lean_unsigned_to_nat(3u);
v___x_3512_ = lean_mk_empty_array_with_capacity(v___x_3511_);
lean_inc_ref(v___x_3512_);
v___x_3513_ = lean_array_push(v___x_3512_, v_head_3491_);
v___x_3514_ = lean_array_push(v___x_3513_, v_a_3503_);
v___x_3515_ = lean_array_push(v___x_3514_, v_a_3506_);
v___x_3516_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3515_);
lean_dec_ref(v___x_3515_);
v___x_3517_ = lean_unsigned_to_nat(2u);
v___x_3518_ = lean_mk_empty_array_with_capacity(v___x_3517_);
lean_inc_ref(v___x_3518_);
v___x_3519_ = lean_array_push(v___x_3518_, v___x_3516_);
v___x_3520_ = lean_array_push(v___x_3519_, v_a_3509_);
v___x_3521_ = 1;
v___x_3522_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtConfigCommand___closed__0));
v___x_3523_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3520_, v___x_3522_);
lean_inc(v_thenBranch_3499_);
v___x_3524_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch(v___x_3523_, v_thenTk_3498_, v_thenBranch_3499_, v_a_3493_, v_a_3510_);
if (lean_ptr_tag(v___x_3524_) == 0)
{
if (lean_obj_tag(v_elseTk_x3f_3500_) == 1)
{
if (lean_obj_tag(v_elseBranch_x3f_3501_) == 1)
{
lean_object* v_a_3525_; lean_object* v_a_3526_; lean_object* v_val_3527_; lean_object* v_val_3528_; lean_object* v___x_3529_; 
v_a_3525_ = lean_ctor_get(v___x_3524_, 0);
lean_inc(v_a_3525_);
v_a_3526_ = lean_ctor_get(v___x_3524_, 1);
lean_inc(v_a_3526_);
lean_dec_ref_known(v___x_3524_, 2);
v_val_3527_ = lean_ctor_get(v_elseTk_x3f_3500_, 0);
lean_inc(v_val_3527_);
lean_dec_ref_known(v_elseTk_x3f_3500_, 1);
v_val_3528_ = lean_ctor_get(v_elseBranch_x3f_3501_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_elseBranch_x3f_3501_, 1);
v___x_3529_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_thenBranch_3499_, v___x_3521_, v_a_3493_, v_a_3526_);
if (lean_ptr_tag(v___x_3529_) == 0)
{
lean_object* v_a_3530_; lean_object* v_a_3531_; lean_object* v___y_3533_; lean_object* v___x_3557_; uint8_t v___x_3558_; 
v_a_3530_ = lean_ctor_get(v___x_3529_, 0);
lean_inc(v_a_3530_);
v_a_3531_ = lean_ctor_get(v___x_3529_, 1);
lean_inc(v_a_3531_);
lean_dec_ref_known(v___x_3529_, 2);
v___x_3557_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__3));
lean_inc(v_val_3528_);
v___x_3558_ = l_Lean_Syntax_isOfKind(v_val_3528_, v___x_3557_);
if (v___x_3558_ == 0)
{
lean_dec_ref(v___x_3518_);
v___y_3533_ = v_a_3493_;
goto v___jp_3532_;
}
else
{
lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
v___x_3559_ = lean_unsigned_to_nat(0u);
v___x_3560_ = l_Lean_Syntax_getArg(v_val_3528_, v___x_3559_);
v___x_3561_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f(v___x_3560_);
if (lean_obj_tag(v___x_3561_) == 1)
{
lean_object* v_val_3562_; lean_object* v___x_3563_; 
lean_dec(v_val_3528_);
lean_dec_ref(v___x_3512_);
v_val_3562_ = lean_ctor_get(v___x_3561_, 0);
lean_inc(v_val_3562_);
lean_dec_ref_known(v___x_3561_, 1);
v___x_3563_ = l_Lean_Fmt_fmt(v_val_3527_, v_a_3493_, v_a_3531_);
if (lean_ptr_tag(v___x_3563_) == 0)
{
lean_object* v_a_3564_; lean_object* v_a_3565_; lean_object* v___x_3566_; 
v_a_3564_ = lean_ctor_get(v___x_3563_, 0);
lean_inc(v_a_3564_);
v_a_3565_ = lean_ctor_get(v___x_3563_, 1);
lean_inc(v_a_3565_);
lean_dec_ref_known(v___x_3563_, 2);
v___x_3566_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain(v_a_3564_, v_val_3562_, v_a_3493_, v_a_3565_);
if (lean_ptr_tag(v___x_3566_) == 0)
{
lean_object* v_a_3567_; lean_object* v_a_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3578_; 
v_a_3567_ = lean_ctor_get(v___x_3566_, 0);
v_a_3568_ = lean_ctor_get(v___x_3566_, 1);
v_isSharedCheck_3578_ = !lean_is_exclusive(v___x_3566_);
if (v_isSharedCheck_3578_ == 0)
{
v___x_3570_ = v___x_3566_;
v_isShared_3571_ = v_isSharedCheck_3578_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_a_3568_);
lean_inc(v_a_3567_);
lean_dec(v___x_3566_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3578_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3576_; 
v___x_3572_ = lean_array_push(v___x_3518_, v_a_3525_);
v___x_3573_ = lean_array_push(v___x_3572_, v_a_3530_);
v___x_3574_ = l_Array_append___redArg(v___x_3573_, v_a_3567_);
lean_dec(v_a_3567_);
if (v_isShared_3571_ == 0)
{
lean_ctor_set(v___x_3570_, 0, v___x_3574_);
v___x_3576_ = v___x_3570_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v___x_3574_);
lean_ctor_set(v_reuseFailAlloc_3577_, 1, v_a_3568_);
v___x_3576_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
return v___x_3576_;
}
}
}
else
{
lean_dec(v_a_3530_);
lean_dec(v_a_3525_);
lean_dec_ref(v___x_3518_);
return v___x_3566_;
}
}
else
{
lean_object* v_a_3579_; lean_object* v_a_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3587_; 
lean_dec(v_val_3562_);
lean_dec(v_a_3530_);
lean_dec(v_a_3525_);
lean_dec_ref(v___x_3518_);
v_a_3579_ = lean_ctor_get(v___x_3563_, 0);
v_a_3580_ = lean_ctor_get(v___x_3563_, 1);
v_isSharedCheck_3587_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3587_ == 0)
{
v___x_3582_ = v___x_3563_;
v_isShared_3583_ = v_isSharedCheck_3587_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_a_3580_);
lean_inc(v_a_3579_);
lean_dec(v___x_3563_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3587_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___x_3585_; 
if (v_isShared_3583_ == 0)
{
v___x_3585_ = v___x_3582_;
goto v_reusejp_3584_;
}
else
{
lean_object* v_reuseFailAlloc_3586_; 
v_reuseFailAlloc_3586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3586_, 0, v_a_3579_);
lean_ctor_set(v_reuseFailAlloc_3586_, 1, v_a_3580_);
v___x_3585_ = v_reuseFailAlloc_3586_;
goto v_reusejp_3584_;
}
v_reusejp_3584_:
{
return v___x_3585_;
}
}
}
}
else
{
lean_dec(v___x_3561_);
lean_dec_ref(v___x_3518_);
v___y_3533_ = v_a_3493_;
goto v___jp_3532_;
}
}
v___jp_3532_:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3534_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_3535_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfBranch(v___x_3534_, v_val_3527_, v_val_3528_, v___y_3533_, v_a_3531_);
if (lean_ptr_tag(v___x_3535_) == 0)
{
lean_object* v_a_3536_; lean_object* v_a_3537_; lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3547_; 
v_a_3536_ = lean_ctor_get(v___x_3535_, 0);
v_a_3537_ = lean_ctor_get(v___x_3535_, 1);
v_isSharedCheck_3547_ = !lean_is_exclusive(v___x_3535_);
if (v_isSharedCheck_3547_ == 0)
{
v___x_3539_ = v___x_3535_;
v_isShared_3540_ = v_isSharedCheck_3547_;
goto v_resetjp_3538_;
}
else
{
lean_inc(v_a_3537_);
lean_inc(v_a_3536_);
lean_dec(v___x_3535_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3547_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3545_; 
v___x_3541_ = lean_array_push(v___x_3512_, v_a_3525_);
v___x_3542_ = lean_array_push(v___x_3541_, v_a_3530_);
v___x_3543_ = lean_array_push(v___x_3542_, v_a_3536_);
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 0, v___x_3543_);
v___x_3545_ = v___x_3539_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3546_; 
v_reuseFailAlloc_3546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3546_, 0, v___x_3543_);
lean_ctor_set(v_reuseFailAlloc_3546_, 1, v_a_3537_);
v___x_3545_ = v_reuseFailAlloc_3546_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
return v___x_3545_;
}
}
}
else
{
lean_object* v_a_3548_; lean_object* v_a_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3556_; 
lean_dec(v_a_3530_);
lean_dec(v_a_3525_);
lean_dec_ref(v___x_3512_);
v_a_3548_ = lean_ctor_get(v___x_3535_, 0);
v_a_3549_ = lean_ctor_get(v___x_3535_, 1);
v_isSharedCheck_3556_ = !lean_is_exclusive(v___x_3535_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3551_ = v___x_3535_;
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_a_3549_);
lean_inc(v_a_3548_);
lean_dec(v___x_3535_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3554_; 
if (v_isShared_3552_ == 0)
{
v___x_3554_ = v___x_3551_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_a_3548_);
lean_ctor_set(v_reuseFailAlloc_3555_, 1, v_a_3549_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
return v___x_3554_;
}
}
}
}
}
else
{
lean_object* v_a_3588_; lean_object* v_a_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3596_; 
lean_dec(v_val_3528_);
lean_dec(v_val_3527_);
lean_dec(v_a_3525_);
lean_dec_ref(v___x_3518_);
lean_dec_ref(v___x_3512_);
v_a_3588_ = lean_ctor_get(v___x_3529_, 0);
v_a_3589_ = lean_ctor_get(v___x_3529_, 1);
v_isSharedCheck_3596_ = !lean_is_exclusive(v___x_3529_);
if (v_isSharedCheck_3596_ == 0)
{
v___x_3591_ = v___x_3529_;
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_a_3589_);
lean_inc(v_a_3588_);
lean_dec(v___x_3529_);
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
v_reuseFailAlloc_3595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_a_3588_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_a_3589_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return v___x_3594_;
}
}
}
}
else
{
lean_object* v_a_3597_; lean_object* v_a_3598_; lean_object* v___x_3600_; uint8_t v_isShared_3601_; uint8_t v_isSharedCheck_3608_; 
lean_dec_ref_known(v_elseTk_x3f_3500_, 1);
lean_dec_ref(v___x_3518_);
lean_dec_ref(v___x_3512_);
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_thenBranch_3499_);
v_a_3597_ = lean_ctor_get(v___x_3524_, 0);
v_a_3598_ = lean_ctor_get(v___x_3524_, 1);
v_isSharedCheck_3608_ = !lean_is_exclusive(v___x_3524_);
if (v_isSharedCheck_3608_ == 0)
{
v___x_3600_ = v___x_3524_;
v_isShared_3601_ = v_isSharedCheck_3608_;
goto v_resetjp_3599_;
}
else
{
lean_inc(v_a_3598_);
lean_inc(v_a_3597_);
lean_dec(v___x_3524_);
v___x_3600_ = lean_box(0);
v_isShared_3601_ = v_isSharedCheck_3608_;
goto v_resetjp_3599_;
}
v_resetjp_3599_:
{
lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3606_; 
v___x_3602_ = lean_unsigned_to_nat(1u);
v___x_3603_ = lean_mk_empty_array_with_capacity(v___x_3602_);
v___x_3604_ = lean_array_push(v___x_3603_, v_a_3597_);
if (v_isShared_3601_ == 0)
{
lean_ctor_set(v___x_3600_, 0, v___x_3604_);
v___x_3606_ = v___x_3600_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3604_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v_a_3598_);
v___x_3606_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
return v___x_3606_;
}
}
}
}
else
{
lean_object* v_a_3609_; lean_object* v_a_3610_; lean_object* v___x_3612_; uint8_t v_isShared_3613_; uint8_t v_isSharedCheck_3620_; 
lean_dec_ref(v___x_3518_);
lean_dec_ref(v___x_3512_);
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_elseTk_x3f_3500_);
lean_dec(v_thenBranch_3499_);
v_a_3609_ = lean_ctor_get(v___x_3524_, 0);
v_a_3610_ = lean_ctor_get(v___x_3524_, 1);
v_isSharedCheck_3620_ = !lean_is_exclusive(v___x_3524_);
if (v_isSharedCheck_3620_ == 0)
{
v___x_3612_ = v___x_3524_;
v_isShared_3613_ = v_isSharedCheck_3620_;
goto v_resetjp_3611_;
}
else
{
lean_inc(v_a_3610_);
lean_inc(v_a_3609_);
lean_dec(v___x_3524_);
v___x_3612_ = lean_box(0);
v_isShared_3613_ = v_isSharedCheck_3620_;
goto v_resetjp_3611_;
}
v_resetjp_3611_:
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3618_; 
v___x_3614_ = lean_unsigned_to_nat(1u);
v___x_3615_ = lean_mk_empty_array_with_capacity(v___x_3614_);
v___x_3616_ = lean_array_push(v___x_3615_, v_a_3609_);
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 0, v___x_3616_);
v___x_3618_ = v___x_3612_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3619_, 1, v_a_3610_);
v___x_3618_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
return v___x_3618_;
}
}
}
}
else
{
lean_object* v_a_3621_; lean_object* v_a_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3629_; 
lean_dec_ref(v___x_3518_);
lean_dec_ref(v___x_3512_);
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_elseTk_x3f_3500_);
lean_dec(v_thenBranch_3499_);
v_a_3621_ = lean_ctor_get(v___x_3524_, 0);
v_a_3622_ = lean_ctor_get(v___x_3524_, 1);
v_isSharedCheck_3629_ = !lean_is_exclusive(v___x_3524_);
if (v_isSharedCheck_3629_ == 0)
{
v___x_3624_ = v___x_3524_;
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_a_3622_);
lean_inc(v_a_3621_);
lean_dec(v___x_3524_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v___x_3627_; 
if (v_isShared_3625_ == 0)
{
v___x_3627_ = v___x_3624_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v_a_3621_);
lean_ctor_set(v_reuseFailAlloc_3628_, 1, v_a_3622_);
v___x_3627_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
return v___x_3627_;
}
}
}
}
else
{
lean_object* v_a_3630_; lean_object* v_a_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3638_; 
lean_dec(v_a_3506_);
lean_dec(v_a_3503_);
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_elseTk_x3f_3500_);
lean_dec(v_thenBranch_3499_);
lean_dec(v_thenTk_3498_);
lean_dec_ref(v_head_3491_);
v_a_3630_ = lean_ctor_get(v___x_3508_, 0);
v_a_3631_ = lean_ctor_get(v___x_3508_, 1);
v_isSharedCheck_3638_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3638_ == 0)
{
v___x_3633_ = v___x_3508_;
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_a_3631_);
lean_inc(v_a_3630_);
lean_dec(v___x_3508_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3636_; 
if (v_isShared_3634_ == 0)
{
v___x_3636_ = v___x_3633_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_a_3630_);
lean_ctor_set(v_reuseFailAlloc_3637_, 1, v_a_3631_);
v___x_3636_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
return v___x_3636_;
}
}
}
}
else
{
lean_object* v_a_3639_; lean_object* v_a_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3647_; 
lean_dec(v_a_3503_);
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_elseTk_x3f_3500_);
lean_dec(v_thenBranch_3499_);
lean_dec(v_thenTk_3498_);
lean_dec(v_cond_3497_);
lean_dec_ref(v_head_3491_);
v_a_3639_ = lean_ctor_get(v___x_3505_, 0);
v_a_3640_ = lean_ctor_get(v___x_3505_, 1);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3642_ = v___x_3505_;
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_a_3640_);
lean_inc(v_a_3639_);
lean_dec(v___x_3505_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3645_; 
if (v_isShared_3643_ == 0)
{
v___x_3645_ = v___x_3642_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v_a_3639_);
lean_ctor_set(v_reuseFailAlloc_3646_, 1, v_a_3640_);
v___x_3645_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
return v___x_3645_;
}
}
}
}
else
{
lean_object* v_a_3648_; lean_object* v_a_3649_; lean_object* v___x_3651_; uint8_t v_isShared_3652_; uint8_t v_isSharedCheck_3656_; 
lean_dec(v_elseBranch_x3f_3501_);
lean_dec(v_elseTk_x3f_3500_);
lean_dec(v_thenBranch_3499_);
lean_dec(v_thenTk_3498_);
lean_dec(v_cond_3497_);
lean_dec(v_ifTk_3496_);
lean_dec_ref(v_head_3491_);
v_a_3648_ = lean_ctor_get(v___x_3502_, 0);
v_a_3649_ = lean_ctor_get(v___x_3502_, 1);
v_isSharedCheck_3656_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3656_ == 0)
{
v___x_3651_ = v___x_3502_;
v_isShared_3652_ = v_isSharedCheck_3656_;
goto v_resetjp_3650_;
}
else
{
lean_inc(v_a_3649_);
lean_inc(v_a_3648_);
lean_dec(v___x_3502_);
v___x_3651_ = lean_box(0);
v_isShared_3652_ = v_isSharedCheck_3656_;
goto v_resetjp_3650_;
}
v_resetjp_3650_:
{
lean_object* v___x_3654_; 
if (v_isShared_3652_ == 0)
{
v___x_3654_ = v___x_3651_;
goto v_reusejp_3653_;
}
else
{
lean_object* v_reuseFailAlloc_3655_; 
v_reuseFailAlloc_3655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3655_, 0, v_a_3648_);
lean_ctor_set(v_reuseFailAlloc_3655_, 1, v_a_3649_);
v___x_3654_ = v_reuseFailAlloc_3655_;
goto v_reusejp_3653_;
}
v_reusejp_3653_:
{
return v___x_3654_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain___boxed(lean_object* v_head_3657_, lean_object* v_c_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_){
_start:
{
lean_object* v_res_3661_; 
v_res_3661_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain(v_head_3657_, v_c_3658_, v_a_3659_, v_a_3660_);
lean_dec_ref(v_a_3659_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtMetaIf(lean_object* v_stx_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_){
_start:
{
lean_object* v___x_3665_; 
v___x_3665_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f(v_stx_3662_);
if (lean_obj_tag(v___x_3665_) == 1)
{
lean_object* v_val_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; 
v_val_3666_ = lean_ctor_get(v___x_3665_, 0);
lean_inc(v_val_3666_);
lean_dec_ref_known(v___x_3665_, 1);
v___x_3667_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_3668_ = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIfChain(v___x_3667_, v_val_3666_, v_a_3663_, v_a_3664_);
if (lean_ptr_tag(v___x_3668_) == 0)
{
lean_object* v_a_3669_; lean_object* v_a_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3678_; 
v_a_3669_ = lean_ctor_get(v___x_3668_, 0);
v_a_3670_ = lean_ctor_get(v___x_3668_, 1);
v_isSharedCheck_3678_ = !lean_is_exclusive(v___x_3668_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3672_ = v___x_3668_;
v_isShared_3673_ = v_isSharedCheck_3678_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_a_3670_);
lean_inc(v_a_3669_);
lean_dec(v___x_3668_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3678_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___x_3674_; lean_object* v___x_3676_; 
v___x_3674_ = l_Lean_Fmt_Layouts_retainedWhitespace(v_a_3669_);
lean_dec(v_a_3669_);
if (v_isShared_3673_ == 0)
{
lean_ctor_set(v___x_3672_, 0, v___x_3674_);
v___x_3676_ = v___x_3672_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v___x_3674_);
lean_ctor_set(v_reuseFailAlloc_3677_, 1, v_a_3670_);
v___x_3676_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
return v___x_3676_;
}
}
}
else
{
lean_object* v_a_3679_; lean_object* v_a_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3687_; 
v_a_3679_ = lean_ctor_get(v___x_3668_, 0);
v_a_3680_ = lean_ctor_get(v___x_3668_, 1);
v_isSharedCheck_3687_ = !lean_is_exclusive(v___x_3668_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3682_ = v___x_3668_;
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_a_3680_);
lean_inc(v_a_3679_);
lean_dec(v___x_3668_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v_a_3679_);
lean_ctor_set(v_reuseFailAlloc_3686_, 1, v_a_3680_);
v___x_3685_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
return v___x_3685_;
}
}
}
}
else
{
lean_object* v___x_3688_; lean_object* v___x_3689_; 
lean_dec(v___x_3665_);
v___x_3688_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3689_, 0, v___x_3688_);
lean_ctor_set(v___x_3689_, 1, v_a_3664_);
return v___x_3689_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtMetaIf___boxed(lean_object* v_stx_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l_Lake_Formatters_fmtMetaIf(v_stx_3690_, v_a_3691_, v_a_3692_);
lean_dec_ref(v_a_3691_);
return v_res_3693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1(){
_start:
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v___x_3700_ = l_Lean_Fmt_fmtAttribute;
v___x_3701_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_deconstructMetaIf_x3f___closed__1));
v___x_3702_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___closed__1));
v___x_3703_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtMetaIf___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3700_, v___x_3701_, v___x_3702_, v___x_3703_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___boxed(lean_object* v_a_3706_){
_start:
{
lean_object* v_res_3707_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1();
v_res_3707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3707_, 0, _res.v0);
}
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRunIO(lean_object* v_x_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_){
_start:
{
lean_object* v___x_3716_; uint8_t v___x_3717_; 
v___x_3716_ = ((lean_object*)(l_Lake_Formatters_fmtRunIO___closed__1));
lean_inc(v_x_3713_);
v___x_3717_ = l_Lean_Syntax_isOfKind(v_x_3713_, v___x_3716_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; lean_object* v___x_3719_; 
lean_dec(v_x_3713_);
v___x_3718_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3719_, 0, v___x_3718_);
lean_ctor_set(v___x_3719_, 1, v_a_3715_);
return v___x_3719_;
}
else
{
lean_object* v___x_3720_; lean_object* v_runIOTk_3721_; lean_object* v___x_3722_; 
v___x_3720_ = lean_unsigned_to_nat(0u);
v_runIOTk_3721_ = l_Lean_Syntax_getArg(v_x_3713_, v___x_3720_);
v___x_3722_ = l_Lean_Fmt_fmt(v_runIOTk_3721_, v_a_3714_, v_a_3715_);
if (lean_ptr_tag(v___x_3722_) == 0)
{
lean_object* v_a_3723_; lean_object* v_a_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v_a_3723_ = lean_ctor_get(v___x_3722_, 0);
lean_inc(v_a_3723_);
v_a_3724_ = lean_ctor_get(v___x_3722_, 1);
lean_inc(v_a_3724_);
lean_dec_ref_known(v___x_3722_, 2);
v___x_3725_ = lean_unsigned_to_nat(1u);
v___x_3726_ = l_Lean_Syntax_getArg(v_x_3713_, v___x_3725_);
lean_dec(v_x_3713_);
v___x_3727_ = l_Lean_Fmt_fmt(v___x_3726_, v_a_3714_, v_a_3724_);
if (lean_ptr_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v_a_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3738_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
v_a_3729_ = lean_ctor_get(v___x_3727_, 1);
v_isSharedCheck_3738_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3731_ = v___x_3727_;
v_isShared_3732_ = v_isSharedCheck_3738_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_a_3729_);
lean_inc(v_a_3728_);
lean_dec(v___x_3727_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3738_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
uint8_t v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3736_; 
v___x_3733_ = 1;
v___x_3734_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3723_, v_a_3728_, v___x_3733_);
if (v_isShared_3732_ == 0)
{
lean_ctor_set(v___x_3731_, 0, v___x_3734_);
v___x_3736_ = v___x_3731_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v___x_3734_);
lean_ctor_set(v_reuseFailAlloc_3737_, 1, v_a_3729_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
}
else
{
lean_dec(v_a_3723_);
return v___x_3727_;
}
}
else
{
lean_dec(v_x_3713_);
return v___x_3722_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtRunIO___boxed(lean_object* v_x_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_Lake_Formatters_fmtRunIO(v_x_3739_, v_a_3740_, v_a_3741_);
lean_dec_ref(v_a_3740_);
return v_res_3742_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1(){
_start:
{
lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; 
v___x_3749_ = l_Lean_Fmt_fmtAttribute;
v___x_3750_ = ((lean_object*)(l_Lake_Formatters_fmtRunIO___closed__1));
v___x_3751_ = ((lean_object*)(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___closed__1));
v___x_3752_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtRunIO___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3749_, v___x_3750_, v___x_3751_, v___x_3752_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___boxed(lean_object* v_a_3755_){
_start:
{
lean_object* v_res_3756_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1();
v_res_3756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3756_, 0, _res.v0);
}
return v_res_3756_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lake_Formatters_DSL_DeclUtil(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Formatters_DSL_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Formatters_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtGetConfig___regBuiltin_Lake_Formatters_fmtGetConfig__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageCommand___regBuiltin_Lake_Formatters_fmtPackageCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanLibCommand___regBuiltin_Lake_Formatters_fmtLeanLibCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLeanExeCommand___regBuiltin_Lake_Formatters_fmtLeanExeCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputFileCommand___regBuiltin_Lake_Formatters_fmtInputFileCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtInputDirCommand___regBuiltin_Lake_Formatters_fmtInputDirCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix = _init_l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix();
lean_mark_persistent(l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_emptyTerminationSuffix);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPostUpdateDecl___regBuiltin_Lake_Formatters_fmtPostUpdateDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromPath___regBuiltin_Lake_Formatters_fmtFromPath__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromGit___regBuiltin_Lake_Formatters_fmtFromGit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromSource___regBuiltin_Lake_Formatters_fmtFromSource__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFromClause___regBuiltin_Lake_Formatters_fmtFromClause__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtWithClause___regBuiltin_Lake_Formatters_fmtWithClause__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtDepName___regBuiltin_Lake_Formatters_fmtDepName__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerSpec___regBuiltin_Lake_Formatters_fmtVerSpec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRequireDecl___regBuiltin_Lake_Formatters_fmtRequireDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleFacetDecl___regBuiltin_Lake_Formatters_fmtModuleFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageFacetDecl___regBuiltin_Lake_Formatters_fmtPackageFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtLibraryFacetDecl___regBuiltin_Lake_Formatters_fmtLibraryFacetDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtTargetCommand___regBuiltin_Lake_Formatters_fmtTargetCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtExternLibCommand___regBuiltin_Lake_Formatters_fmtExternLibCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtCacheServiceCommand___regBuiltin_Lake_Formatters_fmtCacheServiceCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtScriptDecl___regBuiltin_Lake_Formatters_fmtScriptDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtEvalVer___regBuiltin_Lake_Formatters_fmtEvalVer__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtVerLit___regBuiltin_Lake_Formatters_fmtVerLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtFacetSuffix___regBuiltin_Lake_Formatters_fmtFacetSuffix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetLit___regBuiltin_Lake_Formatters_fmtPackageTargetLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtModuleTargetKeyLit___regBuiltin_Lake_Formatters_fmtModuleTargetKeyLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtPackageTargetKeyLit___regBuiltin_Lake_Formatters_fmtPackageTargetKeyLit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtMetaIf___regBuiltin_Lake_Formatters_fmtMetaIf__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_DSL_Syntax_0__Lake_Formatters_fmtRunIO___regBuiltin_Lake_Formatters_fmtRunIO__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Formatters_DSL_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lake_Formatters_DSL_DeclUtil(uint8_t builtin);
lean_object* initialize_Lake_DSL_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Formatters_DSL_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Formatters_DSL_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Formatters_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Formatters_DSL_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Formatters_DSL_Syntax(builtin);
}
#ifdef __cplusplus
}
#endif
