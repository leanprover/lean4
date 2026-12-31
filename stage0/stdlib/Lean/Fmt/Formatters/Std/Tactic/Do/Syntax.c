// Lean compiler output
// Module: Lean.Fmt.Formatters.Std.Tactic.Do.Syntax
// Imports: public import Lean.Fmt.FmtM.Basic meta import Std.Tactic.Do.Syntax import Lean.Fmt.FmtM.CommonFormatters import Lean.Fmt.Formatters.Std.WP.Tactic import Init.Data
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtVCGenSimpArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtVCGenHead(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_tuple(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Fmt_joinAltPats___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_alt(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
static const lean_string_object l_Lean_Fmt_fmtMClear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtMClear___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMClear___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtMClear___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mclear"};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtMClear___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMClear___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMClear___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMClear___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMClear___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMClear___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMClear___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__3_value),LEAN_SCALAR_PTR_LITERAL(107, 161, 32, 25, 224, 212, 229, 174)}};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtMClear___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtMClear___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtMClear___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtMClear___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMClear(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMClear___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMClear"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(67, 10, 31, 227, 151, 23, 205, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMExact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mexact"};
static const lean_object* l_Lean_Fmt_fmtMExact___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMExact___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMExact___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExact___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExact___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExact___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExact___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExact___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMExact___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 177, 11, 252, 148, 218, 54, 90)}};
static const lean_object* l_Lean_Fmt_fmtMExact___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMExact___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExact(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExact___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMExact"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 177, 229, 82, 113, 134, 50, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mpure"};
static const lean_object* l_Lean_Fmt_fmtMPure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMPure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMPure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMPure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMPure___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMPure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMPure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMPure___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 40, 78, 170, 57, 132, 109, 163)}};
static const lean_object* l_Lean_Fmt_fmtMPure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMPure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMPure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMPure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtMPure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 135, 36, 29, 62, 66, 249, 80)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRenameI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mrenameI"};
static const lean_object* l_Lean_Fmt_fmtMRenameI___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRenameI___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 187, 19, 96, 44, 239, 241, 167)}};
static const lean_object* l_Lean_Fmt_fmtMRenameI___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRenameI___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRenameI(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRenameI___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtMRenameI"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 97, 43, 77, 57, 111, 61, 8)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMSpecialize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mspecialize"};
static const lean_object* l_Lean_Fmt_fmtMSpecialize___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecialize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 227, 189, 220, 199, 75, 123, 209)}};
static const lean_object* l_Lean_Fmt_fmtMSpecialize___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMSpecialize___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecialize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecialize___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtMSpecialize"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 41, 231, 146, 11, 211, 167, 239)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMSpecializePure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "mspecializePure"};
static const lean_object* l_Lean_Fmt_fmtMSpecializePure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 62, 145, 88, 202, 28, 127)}};
static const lean_object* l_Lean_Fmt_fmtMSpecializePure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMSpecializePure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtMSpecializePure___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtMSpecializePure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Fmt_fmtMSpecializePure___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecializePure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Fmt_fmtMSpecializePure___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtMSpecializePure___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecializePure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecializePure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtMSpecializePure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 101, 23, 92, 62, 68, 84, 168)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mrefine"};
static const lean_object* l_Lean_Fmt_fmtMRefine___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefine___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefine___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefine___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefine___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefine___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefine___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefine___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefine___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefine___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 147, 116, 116, 185, 89, 229, 87)}};
static const lean_object* l_Lean_Fmt_fmtMRefine___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefine___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefine___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtMRefine"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 107, 123, 209, 200, 222, 159, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mintro"};
static const lean_object* l_Lean_Fmt_fmtMIntro___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMIntro___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntro___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntro___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 222, 62, 246, 205, 225, 8, 203)}};
static const lean_object* l_Lean_Fmt_fmtMIntro___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMIntro___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMIntro"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 199, 9, 221, 244, 19, 22, 198)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRevert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mrevert"};
static const lean_object* l_Lean_Fmt_fmtMRevert___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRevert___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRevert___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevert___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevert___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevert___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevert___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevert___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRevert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 105, 168, 208, 87, 76, 255, 172)}};
static const lean_object* l_Lean_Fmt_fmtMRevert___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRevert___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevert___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtMRevert"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 87, 11, 234, 203, 111, 16, 148)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMSpecNoBind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mspecNoBind"};
static const lean_object* l_Lean_Fmt_fmtMSpecNoBind___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoBind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 86, 213, 46, 163, 23, 151, 189)}};
static const lean_object* l_Lean_Fmt_fmtMSpecNoBind___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMSpecNoBind___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoBind(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoBind___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtMSpecNoBind"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 84, 109, 130, 69, 214, 180, 69)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMSpecNoSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mspecNoSimp"};
static const lean_object* l_Lean_Fmt_fmtMSpecNoSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(207, 95, 246, 218, 2, 114, 192, 99)}};
static const lean_object* l_Lean_Fmt_fmtMSpecNoSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMSpecNoSimp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtMSpecNoSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 241, 55, 45, 64, 114, 161, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mspec"};
static const lean_object* l_Lean_Fmt_fmtMSpec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMSpec___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMSpec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpec___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpec___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpec___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMSpec___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 251, 147, 100, 37, 246, 67, 31)}};
static const lean_object* l_Lean_Fmt_fmtMSpec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMSpec___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtMSpec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 27, 250, 88, 248, 44, 114, 127)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMExists___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mexists"};
static const lean_object* l_Lean_Fmt_fmtMExists___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMExists___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMExists___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExists___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExists___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExists___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExists___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMExists___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMExists___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMExists___closed__0_value),LEAN_SCALAR_PTR_LITERAL(107, 170, 199, 22, 25, 76, 35, 23)}};
static const lean_object* l_Lean_Fmt_fmtMExists___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMExists___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMExists___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtMExists___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMExists___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExists(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExists___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtMExists"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 56, 173, 146, 248, 115, 157, 171)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMDup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mdup"};
static const lean_object* l_Lean_Fmt_fmtMDup___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMDup___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMDup___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMDup___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMDup___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMDup___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMDup___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMDup___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMDup___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 112, 88, 152, 42, 238, 157, 119)}};
static const lean_object* l_Lean_Fmt_fmtMDup___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMDup___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMDup(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMDup___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fmtMDup"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 140, 21, 183, 91, 31, 83, 237)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtMHaveLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtMHaveLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMHaveLike___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHaveLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHaveLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mhave"};
static const lean_object* l_Lean_Fmt_fmtMHave___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMHave___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMHave___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMHave___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 47, 33, 106, 233, 48, 163, 59)}};
static const lean_object* l_Lean_Fmt_fmtMHave___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMHave___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHave(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHave___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtMHave"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 72, 193, 158, 236, 253, 233, 75)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMReplace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mreplace"};
static const lean_object* l_Lean_Fmt_fmtMReplace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMReplace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMReplace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMReplace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMReplace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMReplace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMReplace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMReplace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMReplace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMReplace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 100, 86, 218, 99, 164, 72, 83)}};
static const lean_object* l_Lean_Fmt_fmtMReplace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMReplace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMReplace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMReplace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtMReplace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 48, 120, 98, 240, 166, 168, 0)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatAlts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mcasesPatAlts"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatAlts___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 144, 167, 140, 164, 110, 77, 222)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatAlts___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatAlts___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatAlts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatAlts___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtMCasesPatAlts"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 44, 180, 252, 184, 119, 102, 12)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mcasesPat_"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatOne___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 196, 52, 121, 17, 165, 127, 126)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatOne___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMCasesPatOne___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatOne___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatOne___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__2_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatOne___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatOne___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatOne(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatOne___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtMCasesPatOne"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 157, 62, 59, 25, 208, 39, 35)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatClear(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatClear___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mcasesPat-"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(58, 11, 123, 49, 91, 91, 103, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMCasesPatClear"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(90, 215, 178, 18, 28, 191, 93, 50)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatTuple___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 12, .m_data = "mcasesPat⟨_⟩"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatTuple___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 121, 122, 163, 184, 200, 40, 28)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatTuple___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatTuple___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatTuple(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatTuple___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMCasesPatTuple"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 206, 189, 69, 59, 182, 28, 242)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mcasesPat(_)"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 228, 45, 90, 25, 77, 183, 251)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMCasesPatParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 166, 164, 252, 141, 247, 221, 2)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 12, .m_data = "mcasesPat⌜_⌝"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatPure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 36, 80, 160, 33, 204, 14, 109)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatPure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatPure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtMCasesPatPure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 76, 109, 50, 227, 39, 202, 90)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatStateful___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "mcasesPat□_"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatStateful___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 18, 113, 191, 78, 186, 91, 235)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatStateful___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatStateful___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStateful(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStateful___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtMCasesPatStateful"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 148, 213, 242, 176, 129, 208, 192)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mcasesPat%_"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(21, 208, 54, 86, 176, 179, 232, 169)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtMCasesPatPureAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 38, 66, 7, 253, 200, 185, 248)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mcasesPat#_"};
static const lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 139, 158, 197, 170, 161, 118, 161)}};
static const lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "fmtMCasesPatStatefulAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 243, 112, 34, 189, 23, 227, 245)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mcases"};
static const lean_object* l_Lean_Fmt_fmtMCases___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMCases___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCases___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMCases___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 192, 12, 149, 146, 251, 197, 23)}};
static const lean_object* l_Lean_Fmt_fmtMCases___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMCases___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCases___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMCases"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 195, 104, 156, 244, 7, 119, 19)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mrefinePat_"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatOne___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 205, 252, 11, 203, 77, 12, 3)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatOne___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatOne___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatOne(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatOne___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtMRefinePatOne"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 220, 125, 17, 105, 78, 92, 87)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatTuple___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 13, .m_data = "mrefinePat⟨_⟩"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatTuple___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 252, 110, 106, 145, 210, 7, 196)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatTuple___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMRefinePatTuple___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mrefinePats"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatTuple___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__2_value),LEAN_SCALAR_PTR_LITERAL(112, 173, 91, 190, 46, 156, 169, 121)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatTuple___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatTuple___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatTuple(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatTuple___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtMRefinePatTuple"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 3, 55, 31, 124, 118, 10, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mrefinePat(_)"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 235, 27, 55, 120, 135, 13, 209)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtMRefinePatParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 151, 159, 20, 41, 34, 102, 203)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 13, .m_data = "mrefinePat⌜_⌝"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatPure___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 247, 138, 95, 101, 152, 141, 145)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatPure___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatPure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPure___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMRefinePatPure"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 163, 15, 61, 186, 196, 253, 67)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatStateful___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "mrefinePat□_"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatStateful___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 27, 205, 29, 81, 36, 207, 246)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatStateful___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatStateful___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStateful(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStateful___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtMRefinePatStateful"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 14, 240, 88, 97, 204, 243, 207)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatHole___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mrefinePat\?_"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatHole___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatHole___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 112, 196, 176, 199, 255, 59, 175)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatHole___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatHole___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatHole(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatHole___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMRefinePatHole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 141, 129, 101, 54, 22, 158, 146)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mrefinePat%_"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 246, 182, 233, 244, 232, 234, 234)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtMRefinePatPureAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 146, 33, 22, 175, 82, 188, 130)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mrefinePat#_"};
static const lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 43, 185, 96, 20, 2, 38, 80)}};
static const lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "fmtMRefinePatStatefulAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 244, 131, 126, 10, 79, 92, 44)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMIntroPatCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mintroPat_"};
static const lean_object* l_Lean_Fmt_fmtMIntroPatCases___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 197, 23, 48, 210, 183, 157, 165)}};
static const lean_object* l_Lean_Fmt_fmtMIntroPatCases___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMIntroPatCases___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatCases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatCases___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtMIntroPatCases"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 34, 201, 255, 197, 144, 134, 66)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMIntroPatForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "mintroPat∀_"};
static const lean_object* l_Lean_Fmt_fmtMIntroPatForall___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMIntroPatForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 201, 27, 44, 199, 236, 234, 55)}};
static const lean_object* l_Lean_Fmt_fmtMIntroPatForall___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMIntroPatForall___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatForall(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatForall___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtMIntroPatForall"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 252, 246, 31, 175, 18, 204, 9)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRevertPatOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mrevertPat_"};
static const lean_object* l_Lean_Fmt_fmtMRevertPatOne___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatOne___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 56, 253, 143, 81, 27, 28, 109)}};
static const lean_object* l_Lean_Fmt_fmtMRevertPatOne___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatOne___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatOne(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatOne___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtMRevertPatOne"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 185, 184, 23, 123, 164, 137, 225)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMRevertPatForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 12, .m_data = "mrevertPat∀_"};
static const lean_object* l_Lean_Fmt_fmtMRevertPatForall___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 101, 4, 189, 225, 175, 44, 14)}};
static const lean_object* l_Lean_Fmt_fmtMRevertPatForall___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMRevertPatForall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtMRevertPatForall___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMRevertPatForall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtMRevertPatForall___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMRevertPatForall___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatForall(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatForall___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtMRevertPatForall"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 228, 199, 241, 144, 110, 224, 218)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "vcAlt"};
static const lean_object* l_Lean_Fmt_fmtVCAlt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 45, 84, 214, 166, 18, 7, 59)}};
static const lean_object* l_Lean_Fmt_fmtVCAlt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtVCAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtVCAlt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtVCAlt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtVCAlt___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCAlts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "vcAlts"};
static const lean_object* l_Lean_Fmt_fmtVCAlts___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCAlts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 11, 218, 136, 13, 239, 233, 239)}};
static const lean_object* l_Lean_Fmt_fmtVCAlts___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCAlts___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlts___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtVCAlts"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 111, 109, 6, 245, 23, 215, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMVCGen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mvcgen"};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 16, 249, 94, 239, 227, 109, 158)}};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtMVCGen___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtMVCGen___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invariantAlts"};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGen___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__4_value),LEAN_SCALAR_PTR_LITERAL(30, 41, 254, 250, 50, 69, 99, 10)}};
static const lean_object* l_Lean_Fmt_fmtMVCGen___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtMVCGen___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtMVCGen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 161, 66, 14, 255, 165, 26, 249)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMVCGenHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mvcgenHint"};
static const lean_object* l_Lean_Fmt_fmtMVCGenHint___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtMVCGenHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 105, 143, 226, 126, 5, 243, 226)}};
static const lean_object* l_Lean_Fmt_fmtMVCGenHint___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMVCGenHint___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGenHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGenHint___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtMVCGenHint"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtMClear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 17, 49, 82, 255, 193, 253, 140)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMClear(lean_object* v_x_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__4));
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
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_13_, v___x_20_);
v___x_22_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_21_);
v___x_23_ = l_Lean_Syntax_isOfKind(v___x_21_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; lean_object* v___x_25_; 
lean_dec(v___x_21_);
lean_dec(v_x_13_);
v___x_24_ = l_Lean_Fmt_Error_partialFormatter;
v___x_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v_a_15_);
return v___x_25_;
}
else
{
lean_object* v___x_26_; lean_object* v_mclearTk_27_; lean_object* v___x_28_; 
v___x_26_ = lean_unsigned_to_nat(0u);
v_mclearTk_27_ = l_Lean_Syntax_getArg(v_x_13_, v___x_26_);
lean_dec(v_x_13_);
v___x_28_ = l_Lean_Fmt_fmt(v_mclearTk_27_, v_a_14_, v_a_15_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v_a_30_; lean_object* v___x_31_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_29_);
v_a_30_ = lean_ctor_get(v___x_28_, 1);
lean_inc(v_a_30_);
lean_dec_ref_known(v___x_28_, 2);
v___x_31_ = l_Lean_Fmt_fmt(v___x_21_, v_a_14_, v_a_30_);
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v_a_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_47_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
v_a_33_ = lean_ctor_get(v___x_31_, 1);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_31_);
if (v_isSharedCheck_47_ == 0)
{
v___x_35_ = v___x_31_;
v_isShared_36_ = v_isSharedCheck_47_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_a_33_);
lean_inc(v_a_32_);
lean_dec(v___x_31_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_47_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_37_ = lean_unsigned_to_nat(2u);
v___x_38_ = lean_mk_empty_array_with_capacity(v___x_37_);
v___x_39_ = lean_array_push(v___x_38_, v_a_29_);
v___x_40_ = lean_array_push(v___x_39_, v_a_32_);
v___x_41_ = 0;
v___x_42_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_42_, 0, v___x_23_);
lean_ctor_set_uint8(v___x_42_, 1, v___x_41_);
lean_ctor_set_uint8(v___x_42_, 2, v___x_41_);
lean_ctor_set_uint8(v___x_42_, 3, v___x_41_);
v___x_43_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_40_, v___x_42_);
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 0, v___x_43_);
v___x_45_ = v___x_35_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_43_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v_a_33_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
else
{
lean_dec(v_a_29_);
return v___x_31_;
}
}
else
{
lean_dec(v___x_21_);
return v___x_28_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMClear___boxed(lean_object* v_x_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Fmt_fmtMClear(v_x_48_, v_a_49_, v_a_50_);
lean_dec_ref(v_a_49_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1(){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_59_ = l_Lean_Fmt_fmtAttribute;
v___x_60_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__4));
v___x_61_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___closed__2));
v___x_62_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMClear___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_59_, v___x_60_, v___x_61_, v___x_62_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___boxed(lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1();
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExact(lean_object* v_x_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_76_ = ((lean_object*)(l_Lean_Fmt_fmtMExact___closed__1));
lean_inc(v_x_73_);
v___x_77_ = l_Lean_Syntax_isOfKind(v_x_73_, v___x_76_);
if (v___x_77_ == 0)
{
lean_object* v___x_78_; lean_object* v___x_79_; 
lean_dec(v_x_73_);
v___x_78_ = l_Lean_Fmt_Error_partialFormatter;
v___x_79_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v_a_75_);
return v___x_79_;
}
else
{
lean_object* v___x_80_; lean_object* v_mexactTk_81_; lean_object* v___x_82_; 
v___x_80_ = lean_unsigned_to_nat(0u);
v_mexactTk_81_ = l_Lean_Syntax_getArg(v_x_73_, v___x_80_);
v___x_82_ = l_Lean_Fmt_fmt(v_mexactTk_81_, v_a_74_, v_a_75_);
if (lean_ptr_tag(v___x_82_) == 0)
{
lean_object* v_a_83_; lean_object* v_a_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v_a_83_ = lean_ctor_get(v___x_82_, 0);
lean_inc(v_a_83_);
v_a_84_ = lean_ctor_get(v___x_82_, 1);
lean_inc(v_a_84_);
lean_dec_ref_known(v___x_82_, 2);
v___x_85_ = lean_unsigned_to_nat(1u);
v___x_86_ = l_Lean_Syntax_getArg(v_x_73_, v___x_85_);
lean_dec(v_x_73_);
v___x_87_ = l_Lean_Fmt_fmt(v___x_86_, v_a_74_, v_a_84_);
if (lean_ptr_tag(v___x_87_) == 0)
{
lean_object* v_a_88_; lean_object* v_a_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_103_; 
v_a_88_ = lean_ctor_get(v___x_87_, 0);
v_a_89_ = lean_ctor_get(v___x_87_, 1);
v_isSharedCheck_103_ = !lean_is_exclusive(v___x_87_);
if (v_isSharedCheck_103_ == 0)
{
v___x_91_ = v___x_87_;
v_isShared_92_ = v_isSharedCheck_103_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_a_89_);
lean_inc(v_a_88_);
lean_dec(v___x_87_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_103_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_101_; 
v___x_93_ = lean_unsigned_to_nat(2u);
v___x_94_ = lean_mk_empty_array_with_capacity(v___x_93_);
v___x_95_ = lean_array_push(v___x_94_, v_a_83_);
v___x_96_ = lean_array_push(v___x_95_, v_a_88_);
v___x_97_ = 0;
v___x_98_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_98_, 0, v___x_77_);
lean_ctor_set_uint8(v___x_98_, 1, v___x_97_);
lean_ctor_set_uint8(v___x_98_, 2, v___x_97_);
lean_ctor_set_uint8(v___x_98_, 3, v___x_97_);
v___x_99_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_96_, v___x_98_);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_99_);
v___x_101_ = v___x_91_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v___x_99_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v_a_89_);
v___x_101_ = v_reuseFailAlloc_102_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
return v___x_101_;
}
}
}
else
{
lean_dec(v_a_83_);
return v___x_87_;
}
}
else
{
lean_dec(v_x_73_);
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExact___boxed(lean_object* v_x_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_Fmt_fmtMExact(v_x_104_, v_a_105_, v_a_106_);
lean_dec_ref(v_a_105_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1(){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_114_ = l_Lean_Fmt_fmtAttribute;
v___x_115_ = ((lean_object*)(l_Lean_Fmt_fmtMExact___closed__1));
v___x_116_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___closed__1));
v___x_117_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMExact___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_114_, v___x_115_, v___x_116_, v___x_117_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___boxed(lean_object* v_a_120_){
_start:
{
lean_object* v_res_121_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1();
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMPure(lean_object* v_x_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = ((lean_object*)(l_Lean_Fmt_fmtMPure___closed__1));
lean_inc(v_x_128_);
v___x_132_ = l_Lean_Syntax_isOfKind(v_x_128_, v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_134_; 
lean_dec(v_x_128_);
v___x_133_ = l_Lean_Fmt_Error_partialFormatter;
v___x_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
lean_ctor_set(v___x_134_, 1, v_a_130_);
return v___x_134_;
}
else
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_135_ = lean_unsigned_to_nat(1u);
v___x_136_ = l_Lean_Syntax_getArg(v_x_128_, v___x_135_);
v___x_137_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_136_);
v___x_138_ = l_Lean_Syntax_isOfKind(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec(v___x_136_);
lean_dec(v_x_128_);
v___x_139_ = l_Lean_Fmt_Error_partialFormatter;
v___x_140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v_a_130_);
return v___x_140_;
}
else
{
lean_object* v___x_141_; lean_object* v_mpureTk_142_; lean_object* v___x_143_; 
v___x_141_ = lean_unsigned_to_nat(0u);
v_mpureTk_142_ = l_Lean_Syntax_getArg(v_x_128_, v___x_141_);
lean_dec(v_x_128_);
v___x_143_ = l_Lean_Fmt_fmt(v_mpureTk_142_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_143_) == 0)
{
lean_object* v_a_144_; lean_object* v_a_145_; lean_object* v___x_146_; 
v_a_144_ = lean_ctor_get(v___x_143_, 0);
lean_inc(v_a_144_);
v_a_145_ = lean_ctor_get(v___x_143_, 1);
lean_inc(v_a_145_);
lean_dec_ref_known(v___x_143_, 2);
v___x_146_ = l_Lean_Fmt_fmt(v___x_136_, v_a_129_, v_a_145_);
if (lean_ptr_tag(v___x_146_) == 0)
{
lean_object* v_a_147_; lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_162_; 
v_a_147_ = lean_ctor_get(v___x_146_, 0);
v_a_148_ = lean_ctor_get(v___x_146_, 1);
v_isSharedCheck_162_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_162_ == 0)
{
v___x_150_ = v___x_146_;
v_isShared_151_ = v_isSharedCheck_162_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_inc(v_a_147_);
lean_dec(v___x_146_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_162_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_160_; 
v___x_152_ = lean_unsigned_to_nat(2u);
v___x_153_ = lean_mk_empty_array_with_capacity(v___x_152_);
v___x_154_ = lean_array_push(v___x_153_, v_a_144_);
v___x_155_ = lean_array_push(v___x_154_, v_a_147_);
v___x_156_ = 0;
v___x_157_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_157_, 0, v___x_138_);
lean_ctor_set_uint8(v___x_157_, 1, v___x_156_);
lean_ctor_set_uint8(v___x_157_, 2, v___x_156_);
lean_ctor_set_uint8(v___x_157_, 3, v___x_156_);
v___x_158_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_155_, v___x_157_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_158_);
v___x_160_ = v___x_150_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_a_148_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
else
{
lean_dec(v_a_144_);
return v___x_146_;
}
}
else
{
lean_dec(v___x_136_);
return v___x_143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMPure___boxed(lean_object* v_x_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_Lean_Fmt_fmtMPure(v_x_163_, v_a_164_, v_a_165_);
lean_dec_ref(v_a_164_);
return v_res_166_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1(){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_173_ = l_Lean_Fmt_fmtAttribute;
v___x_174_ = ((lean_object*)(l_Lean_Fmt_fmtMPure___closed__1));
v___x_175_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___closed__1));
v___x_176_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMPure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_173_, v___x_174_, v___x_175_, v___x_176_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___boxed(lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1();
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRenameI(lean_object* v_x_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_190_ = ((lean_object*)(l_Lean_Fmt_fmtMRenameI___closed__1));
lean_inc(v_x_187_);
v___x_191_ = l_Lean_Syntax_isOfKind(v_x_187_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v_x_187_);
v___x_192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v_a_189_);
return v___x_193_;
}
else
{
lean_object* v___x_194_; lean_object* v_mrenameITk_195_; lean_object* v___x_196_; 
v___x_194_ = lean_unsigned_to_nat(0u);
v_mrenameITk_195_ = l_Lean_Syntax_getArg(v_x_187_, v___x_194_);
v___x_196_ = l_Lean_Fmt_fmt(v_mrenameITk_195_, v_a_188_, v_a_189_);
if (lean_ptr_tag(v___x_196_) == 0)
{
lean_object* v_a_197_; lean_object* v_a_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v_hs_201_; lean_object* v___x_202_; 
v_a_197_ = lean_ctor_get(v___x_196_, 0);
lean_inc(v_a_197_);
v_a_198_ = lean_ctor_get(v___x_196_, 1);
lean_inc(v_a_198_);
lean_dec_ref_known(v___x_196_, 2);
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = l_Lean_Syntax_getArg(v_x_187_, v___x_199_);
lean_dec(v_x_187_);
v_hs_201_ = l_Lean_Syntax_getArgs(v___x_200_);
lean_dec(v___x_200_);
v___x_202_ = l_Lean_Fmt_fmtArray___redArg(v_hs_201_, v_a_188_, v_a_198_);
if (lean_ptr_tag(v___x_202_) == 0)
{
lean_object* v_a_203_; lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_217_; 
v_a_203_ = lean_ctor_get(v___x_202_, 0);
v_a_204_ = lean_ctor_get(v___x_202_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_217_ == 0)
{
v___x_206_ = v___x_202_;
v_isShared_207_ = v_isSharedCheck_217_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_inc(v_a_203_);
lean_dec(v___x_202_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_217_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_208_ = lean_mk_empty_array_with_capacity(v___x_199_);
v___x_209_ = lean_array_push(v___x_208_, v_a_197_);
v___x_210_ = l_Array_append___redArg(v___x_209_, v_a_203_);
lean_dec(v_a_203_);
v___x_211_ = 0;
v___x_212_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_212_, 0, v___x_191_);
lean_ctor_set_uint8(v___x_212_, 1, v___x_211_);
lean_ctor_set_uint8(v___x_212_, 2, v___x_211_);
lean_ctor_set_uint8(v___x_212_, 3, v___x_211_);
v___x_213_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_210_, v___x_212_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_213_);
v___x_215_ = v___x_206_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_a_204_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
else
{
lean_object* v_a_218_; lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_226_; 
lean_dec(v_a_197_);
v_a_218_ = lean_ctor_get(v___x_202_, 0);
v_a_219_ = lean_ctor_get(v___x_202_, 1);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_226_ == 0)
{
v___x_221_ = v___x_202_;
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_inc(v_a_218_);
lean_dec(v___x_202_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_222_ == 0)
{
v___x_224_ = v___x_221_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_a_218_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_a_219_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
else
{
lean_dec(v_x_187_);
return v___x_196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRenameI___boxed(lean_object* v_x_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_Fmt_fmtMRenameI(v_x_227_, v_a_228_, v_a_229_);
lean_dec_ref(v_a_228_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1(){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_237_ = l_Lean_Fmt_fmtAttribute;
v___x_238_ = ((lean_object*)(l_Lean_Fmt_fmtMRenameI___closed__1));
v___x_239_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___closed__1));
v___x_240_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRenameI___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_237_, v___x_238_, v___x_239_, v___x_240_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___boxed(lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1();
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecialize(lean_object* v_x_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_254_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecialize___closed__1));
lean_inc(v_x_251_);
v___x_255_ = l_Lean_Syntax_isOfKind(v_x_251_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; 
lean_dec(v_x_251_);
v___x_256_ = l_Lean_Fmt_Error_partialFormatter;
v___x_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_a_253_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = l_Lean_Syntax_getArg(v_x_251_, v___x_258_);
v___x_260_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_259_);
v___x_261_ = l_Lean_Syntax_isOfKind(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; 
lean_dec(v___x_259_);
lean_dec(v_x_251_);
v___x_262_ = l_Lean_Fmt_Error_partialFormatter;
v___x_263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
lean_ctor_set(v___x_263_, 1, v_a_253_);
return v___x_263_;
}
else
{
lean_object* v___x_264_; lean_object* v_mspecializeTk_265_; lean_object* v___x_266_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v_mspecializeTk_265_ = l_Lean_Syntax_getArg(v_x_251_, v___x_264_);
v___x_266_ = l_Lean_Fmt_fmt(v_mspecializeTk_265_, v_a_252_, v_a_253_);
if (lean_ptr_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; lean_object* v_a_268_; lean_object* v___x_269_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
v_a_268_ = lean_ctor_get(v___x_266_, 1);
lean_inc(v_a_268_);
lean_dec_ref_known(v___x_266_, 2);
v___x_269_ = l_Lean_Fmt_fmt(v___x_259_, v_a_252_, v_a_268_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_a_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v_args_274_; lean_object* v___x_275_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_270_);
v_a_271_ = lean_ctor_get(v___x_269_, 1);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_269_, 2);
v___x_272_ = lean_unsigned_to_nat(2u);
v___x_273_ = l_Lean_Syntax_getArg(v_x_251_, v___x_272_);
lean_dec(v_x_251_);
v_args_274_ = l_Lean_Syntax_getArgs(v___x_273_);
lean_dec(v___x_273_);
v___x_275_ = l_Lean_Fmt_fmtArray___redArg(v_args_274_, v_a_252_, v_a_271_);
if (lean_ptr_tag(v___x_275_) == 0)
{
lean_object* v_a_276_; lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_291_; 
v_a_276_ = lean_ctor_get(v___x_275_, 0);
v_a_277_ = lean_ctor_get(v___x_275_, 1);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_275_);
if (v_isSharedCheck_291_ == 0)
{
v___x_279_ = v___x_275_;
v_isShared_280_ = v_isSharedCheck_291_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_inc(v_a_276_);
lean_dec(v___x_275_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_291_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_281_ = lean_mk_empty_array_with_capacity(v___x_272_);
v___x_282_ = lean_array_push(v___x_281_, v_a_267_);
v___x_283_ = lean_array_push(v___x_282_, v_a_270_);
v___x_284_ = l_Array_append___redArg(v___x_283_, v_a_276_);
lean_dec(v_a_276_);
v___x_285_ = 0;
v___x_286_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_286_, 0, v___x_261_);
lean_ctor_set_uint8(v___x_286_, 1, v___x_285_);
lean_ctor_set_uint8(v___x_286_, 2, v___x_285_);
lean_ctor_set_uint8(v___x_286_, 3, v___x_285_);
v___x_287_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_284_, v___x_286_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 0, v___x_287_);
v___x_289_ = v___x_279_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_a_277_);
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
lean_object* v_a_292_; lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_300_; 
lean_dec(v_a_270_);
lean_dec(v_a_267_);
v_a_292_ = lean_ctor_get(v___x_275_, 0);
v_a_293_ = lean_ctor_get(v___x_275_, 1);
v_isSharedCheck_300_ = !lean_is_exclusive(v___x_275_);
if (v_isSharedCheck_300_ == 0)
{
v___x_295_ = v___x_275_;
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_inc(v_a_292_);
lean_dec(v___x_275_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_298_; 
if (v_isShared_296_ == 0)
{
v___x_298_ = v___x_295_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_a_292_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_a_293_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
else
{
lean_dec(v_a_267_);
lean_dec(v_x_251_);
return v___x_269_;
}
}
else
{
lean_dec(v___x_259_);
lean_dec(v_x_251_);
return v___x_266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecialize___boxed(lean_object* v_x_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l_Lean_Fmt_fmtMSpecialize(v_x_301_, v_a_302_, v_a_303_);
lean_dec_ref(v_a_302_);
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1(){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_311_ = l_Lean_Fmt_fmtAttribute;
v___x_312_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecialize___closed__1));
v___x_313_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___closed__1));
v___x_314_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMSpecialize___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_311_, v___x_312_, v___x_313_, v___x_314_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___boxed(lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1();
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecializePure(lean_object* v_x_332_, lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecializePure___closed__1));
lean_inc(v_x_332_);
v___x_336_ = l_Lean_Syntax_isOfKind(v_x_332_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; 
lean_dec(v_x_332_);
v___x_337_ = l_Lean_Fmt_Error_partialFormatter;
v___x_338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_337_);
lean_ctor_set(v___x_338_, 1, v_a_334_);
return v___x_338_;
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_339_ = lean_unsigned_to_nat(1u);
v___x_340_ = l_Lean_Syntax_getArg(v_x_332_, v___x_339_);
v___x_341_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecializePure___closed__4));
lean_inc(v___x_340_);
v___x_342_ = l_Lean_Syntax_isOfKind(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; 
lean_dec(v___x_340_);
lean_dec(v_x_332_);
v___x_343_ = l_Lean_Fmt_Error_partialFormatter;
v___x_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
lean_ctor_set(v___x_344_, 1, v_a_334_);
return v___x_344_;
}
else
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_345_ = lean_unsigned_to_nat(0u);
v___x_346_ = lean_unsigned_to_nat(2u);
v___x_347_ = l_Lean_Syntax_getArg(v_x_332_, v___x_346_);
v___x_348_ = l_Lean_Syntax_matchesNull(v___x_347_, v___x_345_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; lean_object* v___x_350_; 
lean_dec(v___x_340_);
lean_dec(v_x_332_);
v___x_349_ = l_Lean_Fmt_Error_partialFormatter;
v___x_350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v_a_334_);
return v___x_350_;
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_351_ = lean_unsigned_to_nat(4u);
v___x_352_ = l_Lean_Syntax_getArg(v_x_332_, v___x_351_);
v___x_353_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_352_);
v___x_354_ = l_Lean_Syntax_isOfKind(v___x_352_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
lean_dec(v___x_352_);
lean_dec(v___x_340_);
lean_dec(v_x_332_);
v___x_355_ = l_Lean_Fmt_Error_partialFormatter;
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v_a_334_);
return v___x_356_;
}
else
{
lean_object* v_mspecializePureTk_357_; lean_object* v___x_358_; 
v_mspecializePureTk_357_ = l_Lean_Syntax_getArg(v_x_332_, v___x_345_);
v___x_358_ = l_Lean_Fmt_fmt(v_mspecializePureTk_357_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; lean_object* v_a_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc(v_a_359_);
v_a_360_ = lean_ctor_get(v___x_358_, 1);
lean_inc(v_a_360_);
lean_dec_ref_known(v___x_358_, 2);
v___x_361_ = l_Lean_Syntax_getArg(v___x_340_, v___x_345_);
v___x_362_ = l_Lean_Fmt_fmt(v___x_361_, v_a_333_, v_a_360_);
if (lean_ptr_tag(v___x_362_) == 0)
{
lean_object* v_a_363_; lean_object* v_a_364_; lean_object* v___x_365_; lean_object* v_args_366_; lean_object* v___x_367_; 
v_a_363_ = lean_ctor_get(v___x_362_, 0);
lean_inc(v_a_363_);
v_a_364_ = lean_ctor_get(v___x_362_, 1);
lean_inc(v_a_364_);
lean_dec_ref_known(v___x_362_, 2);
v___x_365_ = l_Lean_Syntax_getArg(v___x_340_, v___x_339_);
lean_dec(v___x_340_);
v_args_366_ = l_Lean_Syntax_getArgs(v___x_365_);
lean_dec(v___x_365_);
v___x_367_ = l_Lean_Fmt_fmtArray___redArg(v_args_366_, v_a_333_, v_a_364_);
if (lean_ptr_tag(v___x_367_) == 0)
{
lean_object* v_a_368_; lean_object* v_a_369_; lean_object* v___x_370_; lean_object* v_arrowTk_371_; lean_object* v___x_372_; 
v_a_368_ = lean_ctor_get(v___x_367_, 0);
lean_inc(v_a_368_);
v_a_369_ = lean_ctor_get(v___x_367_, 1);
lean_inc(v_a_369_);
lean_dec_ref_known(v___x_367_, 2);
v___x_370_ = lean_unsigned_to_nat(3u);
v_arrowTk_371_ = l_Lean_Syntax_getArg(v_x_332_, v___x_370_);
lean_dec(v_x_332_);
v___x_372_ = l_Lean_Fmt_fmt(v_arrowTk_371_, v_a_333_, v_a_369_);
if (lean_ptr_tag(v___x_372_) == 0)
{
lean_object* v_a_373_; lean_object* v_a_374_; lean_object* v___x_375_; 
v_a_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_a_373_);
v_a_374_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_a_374_);
lean_dec_ref_known(v___x_372_, 2);
v___x_375_ = l_Lean_Fmt_fmt(v___x_352_, v_a_333_, v_a_374_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v_a_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_395_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
v_a_377_ = lean_ctor_get(v___x_375_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_395_ == 0)
{
v___x_379_ = v___x_375_;
v_isShared_380_ = v_isSharedCheck_395_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_a_377_);
lean_inc(v_a_376_);
lean_dec(v___x_375_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_395_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_381_ = lean_mk_empty_array_with_capacity(v___x_339_);
v___x_382_ = lean_array_push(v___x_381_, v_a_363_);
v___x_383_ = l_Array_append___redArg(v___x_382_, v_a_368_);
lean_dec(v_a_368_);
v___x_384_ = 0;
v___x_385_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_385_, 0, v___x_354_);
lean_ctor_set_uint8(v___x_385_, 1, v___x_384_);
lean_ctor_set_uint8(v___x_385_, 2, v___x_384_);
lean_ctor_set_uint8(v___x_385_, 3, v___x_384_);
lean_inc_ref(v___x_385_);
v___x_386_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_383_, v___x_385_);
v___x_387_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_386_, v_a_373_, v_a_376_, v___x_384_);
v___x_388_ = lean_mk_empty_array_with_capacity(v___x_346_);
v___x_389_ = lean_array_push(v___x_388_, v_a_359_);
v___x_390_ = lean_array_push(v___x_389_, v___x_387_);
v___x_391_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_390_, v___x_385_);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_391_);
v___x_393_ = v___x_379_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_a_377_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
else
{
lean_dec(v_a_373_);
lean_dec(v_a_368_);
lean_dec(v_a_363_);
lean_dec(v_a_359_);
return v___x_375_;
}
}
else
{
lean_dec(v_a_368_);
lean_dec(v_a_363_);
lean_dec(v_a_359_);
lean_dec(v___x_352_);
return v___x_372_;
}
}
else
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
lean_dec(v_a_363_);
lean_dec(v_a_359_);
lean_dec(v___x_352_);
lean_dec(v_x_332_);
v_a_396_ = lean_ctor_get(v___x_367_, 0);
v_a_397_ = lean_ctor_get(v___x_367_, 1);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_367_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_inc(v_a_396_);
lean_dec(v___x_367_);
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
else
{
lean_dec(v_a_359_);
lean_dec(v___x_352_);
lean_dec(v___x_340_);
lean_dec(v_x_332_);
return v___x_362_;
}
}
else
{
lean_dec(v___x_352_);
lean_dec(v___x_340_);
lean_dec(v_x_332_);
return v___x_358_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecializePure___boxed(lean_object* v_x_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_Fmt_fmtMSpecializePure(v_x_405_, v_a_406_, v_a_407_);
lean_dec_ref(v_a_406_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1(){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_415_ = l_Lean_Fmt_fmtAttribute;
v___x_416_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecializePure___closed__1));
v___x_417_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___closed__1));
v___x_418_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMSpecializePure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_415_, v___x_416_, v___x_417_, v___x_418_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___boxed(lean_object* v_a_421_){
_start:
{
lean_object* v_res_422_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1();
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefine(lean_object* v_x_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = ((lean_object*)(l_Lean_Fmt_fmtMRefine___closed__1));
lean_inc(v_x_429_);
v___x_433_ = l_Lean_Syntax_isOfKind(v_x_429_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; 
lean_dec(v_x_429_);
v___x_434_ = l_Lean_Fmt_Error_partialFormatter;
v___x_435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v_a_431_);
return v___x_435_;
}
else
{
lean_object* v___x_436_; lean_object* v_mrefineTk_437_; lean_object* v___x_438_; 
v___x_436_ = lean_unsigned_to_nat(0u);
v_mrefineTk_437_ = l_Lean_Syntax_getArg(v_x_429_, v___x_436_);
v___x_438_ = l_Lean_Fmt_fmt(v_mrefineTk_437_, v_a_430_, v_a_431_);
if (lean_ptr_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; lean_object* v_a_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
v_a_440_ = lean_ctor_get(v___x_438_, 1);
lean_inc(v_a_440_);
lean_dec_ref_known(v___x_438_, 2);
v___x_441_ = lean_unsigned_to_nat(1u);
v___x_442_ = l_Lean_Syntax_getArg(v_x_429_, v___x_441_);
lean_dec(v_x_429_);
v___x_443_ = l_Lean_Fmt_fmt(v___x_442_, v_a_430_, v_a_440_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; lean_object* v_a_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_459_; 
v_a_444_ = lean_ctor_get(v___x_443_, 0);
v_a_445_ = lean_ctor_get(v___x_443_, 1);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_459_ == 0)
{
v___x_447_ = v___x_443_;
v_isShared_448_ = v_isSharedCheck_459_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_a_445_);
lean_inc(v_a_444_);
lean_dec(v___x_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_459_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_449_ = lean_unsigned_to_nat(2u);
v___x_450_ = lean_mk_empty_array_with_capacity(v___x_449_);
v___x_451_ = lean_array_push(v___x_450_, v_a_439_);
v___x_452_ = lean_array_push(v___x_451_, v_a_444_);
v___x_453_ = 0;
v___x_454_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_454_, 0, v___x_433_);
lean_ctor_set_uint8(v___x_454_, 1, v___x_453_);
lean_ctor_set_uint8(v___x_454_, 2, v___x_453_);
lean_ctor_set_uint8(v___x_454_, 3, v___x_453_);
v___x_455_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_452_, v___x_454_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v___x_455_);
v___x_457_ = v___x_447_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_a_445_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
else
{
lean_dec(v_a_439_);
return v___x_443_;
}
}
else
{
lean_dec(v_x_429_);
return v___x_438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefine___boxed(lean_object* v_x_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Lean_Fmt_fmtMRefine(v_x_460_, v_a_461_, v_a_462_);
lean_dec_ref(v_a_461_);
return v_res_463_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1(){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_470_ = l_Lean_Fmt_fmtAttribute;
v___x_471_ = ((lean_object*)(l_Lean_Fmt_fmtMRefine___closed__1));
v___x_472_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___closed__1));
v___x_473_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefine___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_470_, v___x_471_, v___x_472_, v___x_473_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___boxed(lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1();
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntro(lean_object* v_x_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_487_ = ((lean_object*)(l_Lean_Fmt_fmtMIntro___closed__1));
lean_inc(v_x_484_);
v___x_488_ = l_Lean_Syntax_isOfKind(v_x_484_, v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; 
lean_dec(v_x_484_);
v___x_489_ = l_Lean_Fmt_Error_partialFormatter;
v___x_490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
lean_ctor_set(v___x_490_, 1, v_a_486_);
return v___x_490_;
}
else
{
lean_object* v___x_491_; lean_object* v_mintroTk_492_; lean_object* v___x_493_; 
v___x_491_ = lean_unsigned_to_nat(0u);
v_mintroTk_492_ = l_Lean_Syntax_getArg(v_x_484_, v___x_491_);
v___x_493_ = l_Lean_Fmt_fmt(v_mintroTk_492_, v_a_485_, v_a_486_);
if (lean_ptr_tag(v___x_493_) == 0)
{
lean_object* v_a_494_; lean_object* v_a_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v_pats_498_; lean_object* v___x_499_; 
v_a_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_a_494_);
v_a_495_ = lean_ctor_get(v___x_493_, 1);
lean_inc(v_a_495_);
lean_dec_ref_known(v___x_493_, 2);
v___x_496_ = lean_unsigned_to_nat(1u);
v___x_497_ = l_Lean_Syntax_getArg(v_x_484_, v___x_496_);
lean_dec(v_x_484_);
v_pats_498_ = l_Lean_Syntax_getArgs(v___x_497_);
lean_dec(v___x_497_);
v___x_499_ = l_Lean_Fmt_fmtArray___redArg(v_pats_498_, v_a_485_, v_a_495_);
if (lean_ptr_tag(v___x_499_) == 0)
{
lean_object* v_a_500_; lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_514_; 
v_a_500_ = lean_ctor_get(v___x_499_, 0);
v_a_501_ = lean_ctor_get(v___x_499_, 1);
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_514_ == 0)
{
v___x_503_ = v___x_499_;
v_isShared_504_ = v_isSharedCheck_514_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_inc(v_a_500_);
lean_dec(v___x_499_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_514_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_505_ = lean_mk_empty_array_with_capacity(v___x_496_);
v___x_506_ = lean_array_push(v___x_505_, v_a_494_);
v___x_507_ = l_Array_append___redArg(v___x_506_, v_a_500_);
lean_dec(v_a_500_);
v___x_508_ = 0;
v___x_509_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_509_, 0, v___x_488_);
lean_ctor_set_uint8(v___x_509_, 1, v___x_508_);
lean_ctor_set_uint8(v___x_509_, 2, v___x_508_);
lean_ctor_set_uint8(v___x_509_, 3, v___x_508_);
v___x_510_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_507_, v___x_509_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_510_);
v___x_512_ = v___x_503_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_a_501_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
else
{
lean_object* v_a_515_; lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec(v_a_494_);
v_a_515_ = lean_ctor_get(v___x_499_, 0);
v_a_516_ = lean_ctor_get(v___x_499_, 1);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_499_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_inc(v_a_515_);
lean_dec(v___x_499_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_a_515_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_a_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
}
else
{
lean_dec(v_x_484_);
return v___x_493_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntro___boxed(lean_object* v_x_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Lean_Fmt_fmtMIntro(v_x_524_, v_a_525_, v_a_526_);
lean_dec_ref(v_a_525_);
return v_res_527_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1(){
_start:
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_534_ = l_Lean_Fmt_fmtAttribute;
v___x_535_ = ((lean_object*)(l_Lean_Fmt_fmtMIntro___closed__1));
v___x_536_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___closed__1));
v___x_537_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMIntro___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_534_, v___x_535_, v___x_536_, v___x_537_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___boxed(lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1();
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevert(lean_object* v_x_548_, lean_object* v_a_549_, lean_object* v_a_550_){
_start:
{
lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_551_ = ((lean_object*)(l_Lean_Fmt_fmtMRevert___closed__1));
lean_inc(v_x_548_);
v___x_552_ = l_Lean_Syntax_isOfKind(v_x_548_, v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec(v_x_548_);
v___x_553_ = l_Lean_Fmt_Error_partialFormatter;
v___x_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v_a_550_);
return v___x_554_;
}
else
{
lean_object* v___x_555_; lean_object* v_mrevertTk_556_; lean_object* v___x_557_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v_mrevertTk_556_ = l_Lean_Syntax_getArg(v_x_548_, v___x_555_);
v___x_557_ = l_Lean_Fmt_fmt(v_mrevertTk_556_, v_a_549_, v_a_550_);
if (lean_ptr_tag(v___x_557_) == 0)
{
lean_object* v_a_558_; lean_object* v_a_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_pats_562_; lean_object* v___x_563_; 
v_a_558_ = lean_ctor_get(v___x_557_, 0);
lean_inc(v_a_558_);
v_a_559_ = lean_ctor_get(v___x_557_, 1);
lean_inc(v_a_559_);
lean_dec_ref_known(v___x_557_, 2);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = l_Lean_Syntax_getArg(v_x_548_, v___x_560_);
lean_dec(v_x_548_);
v_pats_562_ = l_Lean_Syntax_getArgs(v___x_561_);
lean_dec(v___x_561_);
v___x_563_ = l_Lean_Fmt_fmtArray___redArg(v_pats_562_, v_a_549_, v_a_559_);
if (lean_ptr_tag(v___x_563_) == 0)
{
lean_object* v_a_564_; lean_object* v_a_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_578_; 
v_a_564_ = lean_ctor_get(v___x_563_, 0);
v_a_565_ = lean_ctor_get(v___x_563_, 1);
v_isSharedCheck_578_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_578_ == 0)
{
v___x_567_ = v___x_563_;
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_a_565_);
lean_inc(v_a_564_);
lean_dec(v___x_563_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_576_; 
v___x_569_ = lean_mk_empty_array_with_capacity(v___x_560_);
v___x_570_ = lean_array_push(v___x_569_, v_a_558_);
v___x_571_ = l_Array_append___redArg(v___x_570_, v_a_564_);
lean_dec(v_a_564_);
v___x_572_ = 0;
v___x_573_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_573_, 0, v___x_552_);
lean_ctor_set_uint8(v___x_573_, 1, v___x_572_);
lean_ctor_set_uint8(v___x_573_, 2, v___x_572_);
lean_ctor_set_uint8(v___x_573_, 3, v___x_572_);
v___x_574_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_571_, v___x_573_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 0, v___x_574_);
v___x_576_ = v___x_567_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_a_565_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
else
{
lean_object* v_a_579_; lean_object* v_a_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_587_; 
lean_dec(v_a_558_);
v_a_579_ = lean_ctor_get(v___x_563_, 0);
v_a_580_ = lean_ctor_get(v___x_563_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_587_ == 0)
{
v___x_582_ = v___x_563_;
v_isShared_583_ = v_isSharedCheck_587_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_a_580_);
lean_inc(v_a_579_);
lean_dec(v___x_563_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_587_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_585_; 
if (v_isShared_583_ == 0)
{
v___x_585_ = v___x_582_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_a_579_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_a_580_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
return v___x_585_;
}
}
}
}
else
{
lean_dec(v_x_548_);
return v___x_557_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevert___boxed(lean_object* v_x_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Fmt_fmtMRevert(v_x_588_, v_a_589_, v_a_590_);
lean_dec_ref(v_a_589_);
return v_res_591_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1(){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_598_ = l_Lean_Fmt_fmtAttribute;
v___x_599_ = ((lean_object*)(l_Lean_Fmt_fmtMRevert___closed__1));
v___x_600_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___closed__1));
v___x_601_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRevert___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_598_, v___x_599_, v___x_600_, v___x_601_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___boxed(lean_object* v_a_604_){
_start:
{
lean_object* v_res_605_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1();
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoBind(lean_object* v_x_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
lean_object* v___x_615_; uint8_t v___x_616_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; 
v___x_615_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecNoBind___closed__1));
lean_inc(v_x_612_);
v___x_616_ = l_Lean_Syntax_isOfKind(v_x_612_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_639_; lean_object* v___x_640_; 
lean_dec(v_x_612_);
v___x_639_ = l_Lean_Fmt_Error_partialFormatter;
v___x_640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v_a_614_);
return v___x_640_;
}
else
{
lean_object* v___x_641_; lean_object* v_mspecNoBindTk_642_; lean_object* v_spec_x3f_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_641_ = lean_unsigned_to_nat(0u);
v_mspecNoBindTk_642_ = l_Lean_Syntax_getArg(v_x_612_, v___x_641_);
v___x_661_ = lean_unsigned_to_nat(1u);
v___x_662_ = l_Lean_Syntax_getArg(v_x_612_, v___x_661_);
lean_dec(v_x_612_);
v___x_663_ = l_Lean_Syntax_isNone(v___x_662_);
if (v___x_663_ == 0)
{
uint8_t v___x_664_; 
lean_inc(v___x_662_);
v___x_664_ = l_Lean_Syntax_matchesNull(v___x_662_, v___x_661_);
if (v___x_664_ == 0)
{
lean_object* v___x_665_; lean_object* v___x_666_; 
lean_dec(v___x_662_);
lean_dec(v_mspecNoBindTk_642_);
v___x_665_ = l_Lean_Fmt_Error_partialFormatter;
v___x_666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
lean_ctor_set(v___x_666_, 1, v_a_614_);
return v___x_666_;
}
else
{
lean_object* v_spec_x3f_667_; lean_object* v___x_668_; 
v_spec_x3f_667_ = l_Lean_Syntax_getArg(v___x_662_, v___x_641_);
lean_dec(v___x_662_);
v___x_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_668_, 0, v_spec_x3f_667_);
v_spec_x3f_644_ = v___x_668_;
v___y_645_ = v_a_613_;
v___y_646_ = v_a_614_;
goto v___jp_643_;
}
}
else
{
lean_object* v___x_669_; 
lean_dec(v___x_662_);
v___x_669_ = lean_box(0);
v_spec_x3f_644_ = v___x_669_;
v___y_645_ = v_a_613_;
v___y_646_ = v_a_614_;
goto v___jp_643_;
}
v___jp_643_:
{
lean_object* v___x_647_; 
v___x_647_ = l_Lean_Fmt_fmt(v_mspecNoBindTk_642_, v___y_645_, v___y_646_);
if (lean_ptr_tag(v___x_647_) == 0)
{
if (!lean_is_scalar(v_spec_x3f_644_))
{
lean_object* v_a_651_; lean_object* v_a_652_; lean_object* v_val_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_660_; 
v_a_651_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_651_);
v_a_652_ = lean_ctor_get(v___x_647_, 1);
lean_inc(v_a_652_);
lean_dec_ref_known(v___x_647_, 2);
v_val_653_ = lean_ctor_get(v_spec_x3f_644_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v_spec_x3f_644_);
if (v_isSharedCheck_660_ == 0)
{
v___x_655_ = v_spec_x3f_644_;
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_val_653_);
lean_dec(v_spec_x3f_644_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_val_653_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
v___y_618_ = v_a_652_;
v___y_619_ = v_a_651_;
v___y_620_ = v___y_645_;
v___y_621_ = v___x_658_;
goto v___jp_617_;
}
}
}
else
{
lean_object* v_a_648_; lean_object* v_a_649_; lean_object* v___x_650_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_648_);
v_a_649_ = lean_ctor_get(v___x_647_, 1);
lean_inc(v_a_649_);
lean_dec_ref_known(v___x_647_, 2);
v___x_650_ = lean_box(0);
v___y_618_ = v_a_649_;
v___y_619_ = v_a_648_;
v___y_620_ = v___y_645_;
v___y_621_ = v___x_650_;
goto v___jp_617_;
}
}
else
{
lean_dec(v_spec_x3f_644_);
return v___x_647_;
}
}
}
v___jp_617_:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Fmt_fmt_x3f(v___y_621_, v___y_620_, v___y_618_);
if (lean_ptr_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; lean_object* v_a_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_638_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
v_a_624_ = lean_ctor_get(v___x_622_, 1);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_622_);
if (v_isSharedCheck_638_ == 0)
{
v___x_626_ = v___x_622_;
v_isShared_627_ = v_isSharedCheck_638_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_a_624_);
lean_inc(v_a_623_);
lean_dec(v___x_622_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_638_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_628_ = lean_unsigned_to_nat(2u);
v___x_629_ = lean_mk_empty_array_with_capacity(v___x_628_);
v___x_630_ = lean_array_push(v___x_629_, v___y_619_);
v___x_631_ = lean_array_push(v___x_630_, v_a_623_);
v___x_632_ = 0;
v___x_633_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_633_, 0, v___x_616_);
lean_ctor_set_uint8(v___x_633_, 1, v___x_632_);
lean_ctor_set_uint8(v___x_633_, 2, v___x_632_);
lean_ctor_set_uint8(v___x_633_, 3, v___x_632_);
v___x_634_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_631_, v___x_633_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 0, v___x_634_);
v___x_636_ = v___x_626_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v___x_634_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v_a_624_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
else
{
lean_dec_ref(v___y_619_);
return v___x_622_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoBind___boxed(lean_object* v_x_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_Fmt_fmtMSpecNoBind(v_x_670_, v_a_671_, v_a_672_);
lean_dec_ref(v_a_671_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1(){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_680_ = l_Lean_Fmt_fmtAttribute;
v___x_681_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecNoBind___closed__1));
v___x_682_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___closed__1));
v___x_683_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMSpecNoBind___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_680_, v___x_681_, v___x_682_, v___x_683_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___boxed(lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1();
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoSimp(lean_object* v_x_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v___x_697_; uint8_t v___x_698_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; 
v___x_697_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecNoSimp___closed__1));
lean_inc(v_x_694_);
v___x_698_ = l_Lean_Syntax_isOfKind(v_x_694_, v___x_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_721_; lean_object* v___x_722_; 
lean_dec(v_x_694_);
v___x_721_ = l_Lean_Fmt_Error_partialFormatter;
v___x_722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v_a_696_);
return v___x_722_;
}
else
{
lean_object* v___x_723_; lean_object* v_mspecNoSimpTk_724_; lean_object* v_spec_x3f_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v___x_723_ = lean_unsigned_to_nat(0u);
v_mspecNoSimpTk_724_ = l_Lean_Syntax_getArg(v_x_694_, v___x_723_);
v___x_743_ = lean_unsigned_to_nat(1u);
v___x_744_ = l_Lean_Syntax_getArg(v_x_694_, v___x_743_);
lean_dec(v_x_694_);
v___x_745_ = l_Lean_Syntax_isNone(v___x_744_);
if (v___x_745_ == 0)
{
uint8_t v___x_746_; 
lean_inc(v___x_744_);
v___x_746_ = l_Lean_Syntax_matchesNull(v___x_744_, v___x_743_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
lean_dec(v___x_744_);
lean_dec(v_mspecNoSimpTk_724_);
v___x_747_ = l_Lean_Fmt_Error_partialFormatter;
v___x_748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
lean_ctor_set(v___x_748_, 1, v_a_696_);
return v___x_748_;
}
else
{
lean_object* v_spec_x3f_749_; lean_object* v___x_750_; 
v_spec_x3f_749_ = l_Lean_Syntax_getArg(v___x_744_, v___x_723_);
lean_dec(v___x_744_);
v___x_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_750_, 0, v_spec_x3f_749_);
v_spec_x3f_726_ = v___x_750_;
v___y_727_ = v_a_695_;
v___y_728_ = v_a_696_;
goto v___jp_725_;
}
}
else
{
lean_object* v___x_751_; 
lean_dec(v___x_744_);
v___x_751_ = lean_box(0);
v_spec_x3f_726_ = v___x_751_;
v___y_727_ = v_a_695_;
v___y_728_ = v_a_696_;
goto v___jp_725_;
}
v___jp_725_:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_Fmt_fmt(v_mspecNoSimpTk_724_, v___y_727_, v___y_728_);
if (lean_ptr_tag(v___x_729_) == 0)
{
if (!lean_is_scalar(v_spec_x3f_726_))
{
lean_object* v_a_733_; lean_object* v_a_734_; lean_object* v_val_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_742_; 
v_a_733_ = lean_ctor_get(v___x_729_, 0);
lean_inc(v_a_733_);
v_a_734_ = lean_ctor_get(v___x_729_, 1);
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_729_, 2);
v_val_735_ = lean_ctor_get(v_spec_x3f_726_, 0);
v_isSharedCheck_742_ = !lean_is_exclusive(v_spec_x3f_726_);
if (v_isSharedCheck_742_ == 0)
{
v___x_737_ = v_spec_x3f_726_;
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_val_735_);
lean_dec(v_spec_x3f_726_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_740_; 
if (v_isShared_738_ == 0)
{
v___x_740_ = v___x_737_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_val_735_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
v___y_700_ = v___y_727_;
v___y_701_ = v_a_733_;
v___y_702_ = v_a_734_;
v___y_703_ = v___x_740_;
goto v___jp_699_;
}
}
}
else
{
lean_object* v_a_730_; lean_object* v_a_731_; lean_object* v___x_732_; 
v_a_730_ = lean_ctor_get(v___x_729_, 0);
lean_inc(v_a_730_);
v_a_731_ = lean_ctor_get(v___x_729_, 1);
lean_inc(v_a_731_);
lean_dec_ref_known(v___x_729_, 2);
v___x_732_ = lean_box(0);
v___y_700_ = v___y_727_;
v___y_701_ = v_a_730_;
v___y_702_ = v_a_731_;
v___y_703_ = v___x_732_;
goto v___jp_699_;
}
}
else
{
lean_dec(v_spec_x3f_726_);
return v___x_729_;
}
}
}
v___jp_699_:
{
lean_object* v___x_704_; 
v___x_704_ = l_Lean_Fmt_fmt_x3f(v___y_703_, v___y_700_, v___y_702_);
if (lean_ptr_tag(v___x_704_) == 0)
{
lean_object* v_a_705_; lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_720_; 
v_a_705_ = lean_ctor_get(v___x_704_, 0);
v_a_706_ = lean_ctor_get(v___x_704_, 1);
v_isSharedCheck_720_ = !lean_is_exclusive(v___x_704_);
if (v_isSharedCheck_720_ == 0)
{
v___x_708_ = v___x_704_;
v_isShared_709_ = v_isSharedCheck_720_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_inc(v_a_705_);
lean_dec(v___x_704_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_720_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_710_ = lean_unsigned_to_nat(2u);
v___x_711_ = lean_mk_empty_array_with_capacity(v___x_710_);
v___x_712_ = lean_array_push(v___x_711_, v___y_701_);
v___x_713_ = lean_array_push(v___x_712_, v_a_705_);
v___x_714_ = 0;
v___x_715_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_715_, 0, v___x_698_);
lean_ctor_set_uint8(v___x_715_, 1, v___x_714_);
lean_ctor_set_uint8(v___x_715_, 2, v___x_714_);
lean_ctor_set_uint8(v___x_715_, 3, v___x_714_);
v___x_716_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_713_, v___x_715_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 0, v___x_716_);
v___x_718_ = v___x_708_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_a_706_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
else
{
lean_dec_ref(v___y_701_);
return v___x_704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpecNoSimp___boxed(lean_object* v_x_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_Lean_Fmt_fmtMSpecNoSimp(v_x_752_, v_a_753_, v_a_754_);
lean_dec_ref(v_a_753_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1(){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_762_ = l_Lean_Fmt_fmtAttribute;
v___x_763_ = ((lean_object*)(l_Lean_Fmt_fmtMSpecNoSimp___closed__1));
v___x_764_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___closed__1));
v___x_765_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMSpecNoSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_762_, v___x_763_, v___x_764_, v___x_765_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___boxed(lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1();
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpec(lean_object* v_x_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___x_779_; uint8_t v___x_780_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; 
v___x_779_ = ((lean_object*)(l_Lean_Fmt_fmtMSpec___closed__1));
lean_inc(v_x_776_);
v___x_780_ = l_Lean_Syntax_isOfKind(v_x_776_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; 
lean_dec(v_x_776_);
v___x_803_ = l_Lean_Fmt_Error_partialFormatter;
v___x_804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
lean_ctor_set(v___x_804_, 1, v_a_778_);
return v___x_804_;
}
else
{
lean_object* v___x_805_; lean_object* v_mspecTk_806_; lean_object* v_spec_x3f_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_805_ = lean_unsigned_to_nat(0u);
v_mspecTk_806_ = l_Lean_Syntax_getArg(v_x_776_, v___x_805_);
v___x_825_ = lean_unsigned_to_nat(1u);
v___x_826_ = l_Lean_Syntax_getArg(v_x_776_, v___x_825_);
lean_dec(v_x_776_);
v___x_827_ = l_Lean_Syntax_isNone(v___x_826_);
if (v___x_827_ == 0)
{
uint8_t v___x_828_; 
lean_inc(v___x_826_);
v___x_828_ = l_Lean_Syntax_matchesNull(v___x_826_, v___x_825_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; 
lean_dec(v___x_826_);
lean_dec(v_mspecTk_806_);
v___x_829_ = l_Lean_Fmt_Error_partialFormatter;
v___x_830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v_a_778_);
return v___x_830_;
}
else
{
lean_object* v_spec_x3f_831_; lean_object* v___x_832_; 
v_spec_x3f_831_ = l_Lean_Syntax_getArg(v___x_826_, v___x_805_);
lean_dec(v___x_826_);
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v_spec_x3f_831_);
v_spec_x3f_808_ = v___x_832_;
v___y_809_ = v_a_777_;
v___y_810_ = v_a_778_;
goto v___jp_807_;
}
}
else
{
lean_object* v___x_833_; 
lean_dec(v___x_826_);
v___x_833_ = lean_box(0);
v_spec_x3f_808_ = v___x_833_;
v___y_809_ = v_a_777_;
v___y_810_ = v_a_778_;
goto v___jp_807_;
}
v___jp_807_:
{
lean_object* v___x_811_; 
v___x_811_ = l_Lean_Fmt_fmt(v_mspecTk_806_, v___y_809_, v___y_810_);
if (lean_ptr_tag(v___x_811_) == 0)
{
if (!lean_is_scalar(v_spec_x3f_808_))
{
lean_object* v_a_815_; lean_object* v_a_816_; lean_object* v_val_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_824_; 
v_a_815_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_815_);
v_a_816_ = lean_ctor_get(v___x_811_, 1);
lean_inc(v_a_816_);
lean_dec_ref_known(v___x_811_, 2);
v_val_817_ = lean_ctor_get(v_spec_x3f_808_, 0);
v_isSharedCheck_824_ = !lean_is_exclusive(v_spec_x3f_808_);
if (v_isSharedCheck_824_ == 0)
{
v___x_819_ = v_spec_x3f_808_;
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_val_817_);
lean_dec(v_spec_x3f_808_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_val_817_);
v___x_822_ = v_reuseFailAlloc_823_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
v___y_782_ = v_a_815_;
v___y_783_ = v_a_816_;
v___y_784_ = v___y_809_;
v___y_785_ = v___x_822_;
goto v___jp_781_;
}
}
}
else
{
lean_object* v_a_812_; lean_object* v_a_813_; lean_object* v___x_814_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_812_);
v_a_813_ = lean_ctor_get(v___x_811_, 1);
lean_inc(v_a_813_);
lean_dec_ref_known(v___x_811_, 2);
v___x_814_ = lean_box(0);
v___y_782_ = v_a_812_;
v___y_783_ = v_a_813_;
v___y_784_ = v___y_809_;
v___y_785_ = v___x_814_;
goto v___jp_781_;
}
}
else
{
lean_dec(v_spec_x3f_808_);
return v___x_811_;
}
}
}
v___jp_781_:
{
lean_object* v___x_786_; 
v___x_786_ = l_Lean_Fmt_fmt_x3f(v___y_785_, v___y_784_, v___y_783_);
if (lean_ptr_tag(v___x_786_) == 0)
{
lean_object* v_a_787_; lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_802_; 
v_a_787_ = lean_ctor_get(v___x_786_, 0);
v_a_788_ = lean_ctor_get(v___x_786_, 1);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_786_);
if (v_isSharedCheck_802_ == 0)
{
v___x_790_ = v___x_786_;
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_inc(v_a_787_);
lean_dec(v___x_786_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; uint8_t v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_800_; 
v___x_792_ = lean_unsigned_to_nat(2u);
v___x_793_ = lean_mk_empty_array_with_capacity(v___x_792_);
v___x_794_ = lean_array_push(v___x_793_, v___y_782_);
v___x_795_ = lean_array_push(v___x_794_, v_a_787_);
v___x_796_ = 0;
v___x_797_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_797_, 0, v___x_780_);
lean_ctor_set_uint8(v___x_797_, 1, v___x_796_);
lean_ctor_set_uint8(v___x_797_, 2, v___x_796_);
lean_ctor_set_uint8(v___x_797_, 3, v___x_796_);
v___x_798_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_795_, v___x_797_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 0, v___x_798_);
v___x_800_ = v___x_790_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_a_788_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
else
{
lean_dec_ref(v___y_782_);
return v___x_786_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMSpec___boxed(lean_object* v_x_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_Lean_Fmt_fmtMSpec(v_x_834_, v_a_835_, v_a_836_);
lean_dec_ref(v_a_835_);
return v_res_837_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1(){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_844_ = l_Lean_Fmt_fmtAttribute;
v___x_845_ = ((lean_object*)(l_Lean_Fmt_fmtMSpec___closed__1));
v___x_846_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___closed__1));
v___x_847_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMSpec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_844_, v___x_845_, v___x_846_, v___x_847_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___boxed(lean_object* v_a_850_){
_start:
{
lean_object* v_res_851_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1();
v_res_851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_851_, 0, _res.v0);
}
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExists(lean_object* v_x_859_, lean_object* v_a_860_, lean_object* v_a_861_){
_start:
{
lean_object* v___x_862_; uint8_t v___x_863_; 
v___x_862_ = ((lean_object*)(l_Lean_Fmt_fmtMExists___closed__1));
lean_inc(v_x_859_);
v___x_863_ = l_Lean_Syntax_isOfKind(v_x_859_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; lean_object* v___x_865_; 
lean_dec(v_x_859_);
v___x_864_ = l_Lean_Fmt_Error_partialFormatter;
v___x_865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v_a_861_);
return v___x_865_;
}
else
{
lean_object* v___x_866_; lean_object* v_mexistsTk_867_; lean_object* v___x_868_; 
v___x_866_ = lean_unsigned_to_nat(0u);
v_mexistsTk_867_ = l_Lean_Syntax_getArg(v_x_859_, v___x_866_);
v___x_868_ = l_Lean_Fmt_fmt(v_mexistsTk_867_, v_a_860_, v_a_861_);
if (lean_ptr_tag(v___x_868_) == 0)
{
lean_object* v_a_869_; lean_object* v_a_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v_witnesses_873_; lean_object* v___x_874_; 
v_a_869_ = lean_ctor_get(v___x_868_, 0);
lean_inc(v_a_869_);
v_a_870_ = lean_ctor_get(v___x_868_, 1);
lean_inc(v_a_870_);
lean_dec_ref_known(v___x_868_, 2);
v___x_871_ = lean_unsigned_to_nat(1u);
v___x_872_ = l_Lean_Syntax_getArg(v_x_859_, v___x_871_);
lean_dec(v_x_859_);
v_witnesses_873_ = l_Lean_Syntax_getArgs(v___x_872_);
lean_dec(v___x_872_);
v___x_874_ = l_Lean_Fmt_fmtTSepArray___redArg(v_witnesses_873_, v_a_860_, v_a_870_);
if (lean_ptr_tag(v___x_874_) == 0)
{
lean_object* v_a_875_; lean_object* v_a_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_892_; 
v_a_875_ = lean_ctor_get(v___x_874_, 0);
v_a_876_ = lean_ctor_get(v___x_874_, 1);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_874_);
if (v_isSharedCheck_892_ == 0)
{
v___x_878_ = v___x_874_;
v_isShared_879_ = v_isSharedCheck_892_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_a_876_);
lean_inc(v_a_875_);
lean_dec(v___x_874_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_892_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_890_; 
v___x_880_ = ((lean_object*)(l_Lean_Fmt_fmtMExists___closed__2));
v___x_881_ = l_Lean_Fmt_Layouts_sepFill(v___x_880_, v_a_875_);
lean_dec(v_a_875_);
v___x_882_ = lean_unsigned_to_nat(2u);
v___x_883_ = lean_mk_empty_array_with_capacity(v___x_882_);
v___x_884_ = lean_array_push(v___x_883_, v_a_869_);
v___x_885_ = lean_array_push(v___x_884_, v___x_881_);
v___x_886_ = 0;
v___x_887_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_887_, 0, v___x_863_);
lean_ctor_set_uint8(v___x_887_, 1, v___x_886_);
lean_ctor_set_uint8(v___x_887_, 2, v___x_886_);
lean_ctor_set_uint8(v___x_887_, 3, v___x_886_);
v___x_888_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_885_, v___x_887_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 0, v___x_888_);
v___x_890_ = v___x_878_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_a_876_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
return v___x_890_;
}
}
}
else
{
lean_object* v_a_893_; lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_901_; 
lean_dec(v_a_869_);
v_a_893_ = lean_ctor_get(v___x_874_, 0);
v_a_894_ = lean_ctor_get(v___x_874_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_874_);
if (v_isSharedCheck_901_ == 0)
{
v___x_896_ = v___x_874_;
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_inc(v_a_893_);
lean_dec(v___x_874_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_899_; 
if (v_isShared_897_ == 0)
{
v___x_899_ = v___x_896_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_a_893_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_a_894_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
else
{
lean_dec(v_x_859_);
return v___x_868_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMExists___boxed(lean_object* v_x_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lean_Fmt_fmtMExists(v_x_902_, v_a_903_, v_a_904_);
lean_dec_ref(v_a_903_);
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1(){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_912_ = l_Lean_Fmt_fmtAttribute;
v___x_913_ = ((lean_object*)(l_Lean_Fmt_fmtMExists___closed__1));
v___x_914_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___closed__1));
v___x_915_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMExists___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_912_, v___x_913_, v___x_914_, v___x_915_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___boxed(lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1();
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMDup(lean_object* v_x_926_, lean_object* v_a_927_, lean_object* v_a_928_){
_start:
{
lean_object* v___x_929_; uint8_t v___x_930_; 
v___x_929_ = ((lean_object*)(l_Lean_Fmt_fmtMDup___closed__1));
lean_inc(v_x_926_);
v___x_930_ = l_Lean_Syntax_isOfKind(v_x_926_, v___x_929_);
if (v___x_930_ == 0)
{
lean_object* v___x_931_; lean_object* v___x_932_; 
lean_dec(v_x_926_);
v___x_931_ = l_Lean_Fmt_Error_partialFormatter;
v___x_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v_a_928_);
return v___x_932_;
}
else
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v___x_936_; 
v___x_933_ = lean_unsigned_to_nat(1u);
v___x_934_ = l_Lean_Syntax_getArg(v_x_926_, v___x_933_);
v___x_935_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_934_);
v___x_936_ = l_Lean_Syntax_isOfKind(v___x_934_, v___x_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; 
lean_dec(v___x_934_);
lean_dec(v_x_926_);
v___x_937_ = l_Lean_Fmt_Error_partialFormatter;
v___x_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v_a_928_);
return v___x_938_;
}
else
{
lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_939_ = lean_unsigned_to_nat(3u);
v___x_940_ = l_Lean_Syntax_getArg(v_x_926_, v___x_939_);
lean_inc(v___x_940_);
v___x_941_ = l_Lean_Syntax_isOfKind(v___x_940_, v___x_935_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; 
lean_dec(v___x_940_);
lean_dec(v___x_934_);
lean_dec(v_x_926_);
v___x_942_ = l_Lean_Fmt_Error_partialFormatter;
v___x_943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
lean_ctor_set(v___x_943_, 1, v_a_928_);
return v___x_943_;
}
else
{
lean_object* v___x_944_; lean_object* v_mdupTk_945_; lean_object* v___x_946_; 
v___x_944_ = lean_unsigned_to_nat(0u);
v_mdupTk_945_ = l_Lean_Syntax_getArg(v_x_926_, v___x_944_);
v___x_946_ = l_Lean_Fmt_fmt(v_mdupTk_945_, v_a_927_, v_a_928_);
if (lean_ptr_tag(v___x_946_) == 0)
{
lean_object* v_a_947_; lean_object* v_a_948_; lean_object* v___x_949_; 
v_a_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_a_947_);
v_a_948_ = lean_ctor_get(v___x_946_, 1);
lean_inc(v_a_948_);
lean_dec_ref_known(v___x_946_, 2);
v___x_949_ = l_Lean_Fmt_fmt(v___x_934_, v_a_927_, v_a_948_);
if (lean_ptr_tag(v___x_949_) == 0)
{
lean_object* v_a_950_; lean_object* v_a_951_; lean_object* v___x_952_; lean_object* v_arrowTk_953_; lean_object* v___x_954_; 
v_a_950_ = lean_ctor_get(v___x_949_, 0);
lean_inc(v_a_950_);
v_a_951_ = lean_ctor_get(v___x_949_, 1);
lean_inc(v_a_951_);
lean_dec_ref_known(v___x_949_, 2);
v___x_952_ = lean_unsigned_to_nat(2u);
v_arrowTk_953_ = l_Lean_Syntax_getArg(v_x_926_, v___x_952_);
lean_dec(v_x_926_);
v___x_954_ = l_Lean_Fmt_fmt(v_arrowTk_953_, v_a_927_, v_a_951_);
if (lean_ptr_tag(v___x_954_) == 0)
{
lean_object* v_a_955_; lean_object* v_a_956_; lean_object* v___x_957_; 
v_a_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_a_955_);
v_a_956_ = lean_ctor_get(v___x_954_, 1);
lean_inc(v_a_956_);
lean_dec_ref_known(v___x_954_, 2);
v___x_957_ = l_Lean_Fmt_fmt(v___x_940_, v_a_927_, v_a_956_);
if (lean_ptr_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_973_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
v_a_959_ = lean_ctor_get(v___x_957_, 1);
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_973_ == 0)
{
v___x_961_ = v___x_957_;
v_isShared_962_ = v_isSharedCheck_973_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_inc(v_a_958_);
lean_dec(v___x_957_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_973_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
uint8_t v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_963_ = 0;
v___x_964_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_950_, v_a_955_, v_a_958_, v___x_963_);
v___x_965_ = lean_mk_empty_array_with_capacity(v___x_952_);
v___x_966_ = lean_array_push(v___x_965_, v_a_947_);
v___x_967_ = lean_array_push(v___x_966_, v___x_964_);
v___x_968_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_968_, 0, v___x_941_);
lean_ctor_set_uint8(v___x_968_, 1, v___x_963_);
lean_ctor_set_uint8(v___x_968_, 2, v___x_963_);
lean_ctor_set_uint8(v___x_968_, 3, v___x_963_);
v___x_969_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_967_, v___x_968_);
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v___x_969_);
v___x_971_ = v___x_961_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v_a_959_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
else
{
lean_dec(v_a_955_);
lean_dec(v_a_950_);
lean_dec(v_a_947_);
return v___x_957_;
}
}
else
{
lean_dec(v_a_950_);
lean_dec(v_a_947_);
lean_dec(v___x_940_);
return v___x_954_;
}
}
else
{
lean_dec(v_a_947_);
lean_dec(v___x_940_);
lean_dec(v_x_926_);
return v___x_949_;
}
}
else
{
lean_dec(v___x_940_);
lean_dec(v___x_934_);
lean_dec(v_x_926_);
return v___x_946_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMDup___boxed(lean_object* v_x_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Lean_Fmt_fmtMDup(v_x_974_, v_a_975_, v_a_976_);
lean_dec_ref(v_a_975_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1(){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_984_ = l_Lean_Fmt_fmtAttribute;
v___x_985_ = ((lean_object*)(l_Lean_Fmt_fmtMDup___closed__1));
v___x_986_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___closed__1));
v___x_987_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMDup___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_984_, v___x_985_, v___x_986_, v___x_987_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___boxed(lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1();
v_res_991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_991_, 0, _res.v0);
}
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHaveLike(lean_object* v_keywordTk_995_, lean_object* v_h_996_, lean_object* v_typeAscriptionTk_x3f_997_, lean_object* v_type_x3f_998_, lean_object* v_colonEqTk_999_, lean_object* v_body_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_Fmt_fmt(v_keywordTk_995_, v_a_1001_, v_a_1002_);
if (lean_ptr_tag(v___x_1003_) == 0)
{
lean_object* v_a_1004_; lean_object* v_a_1005_; lean_object* v___x_1006_; 
v_a_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_a_1004_);
v_a_1005_ = lean_ctor_get(v___x_1003_, 1);
lean_inc(v_a_1005_);
lean_dec_ref_known(v___x_1003_, 2);
v___x_1006_ = l_Lean_Fmt_fmt(v_h_996_, v_a_1001_, v_a_1005_);
if (lean_ptr_tag(v___x_1006_) == 0)
{
lean_object* v_a_1007_; lean_object* v_a_1008_; lean_object* v___x_1009_; 
v_a_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_a_1007_);
v_a_1008_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_1006_, 2);
v___x_1009_ = l_Lean_Fmt_fmt_x3f(v_typeAscriptionTk_x3f_997_, v_a_1001_, v_a_1008_);
if (lean_ptr_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v_a_1011_; lean_object* v___x_1012_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
v_a_1011_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1009_, 2);
v___x_1012_ = l_Lean_Fmt_fmt_x3f(v_type_x3f_998_, v_a_1001_, v_a_1011_);
if (lean_ptr_tag(v___x_1012_) == 0)
{
lean_object* v_a_1013_; lean_object* v_a_1014_; lean_object* v___x_1015_; 
v_a_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1013_);
v_a_1014_ = lean_ctor_get(v___x_1012_, 1);
lean_inc(v_a_1014_);
lean_dec_ref_known(v___x_1012_, 2);
v___x_1015_ = l_Lean_Fmt_fmt(v_colonEqTk_999_, v_a_1001_, v_a_1014_);
if (lean_ptr_tag(v___x_1015_) == 0)
{
lean_object* v_a_1016_; lean_object* v_a_1017_; lean_object* v___x_1018_; 
v_a_1016_ = lean_ctor_get(v___x_1015_, 0);
lean_inc(v_a_1016_);
v_a_1017_ = lean_ctor_get(v___x_1015_, 1);
lean_inc(v_a_1017_);
lean_dec_ref_known(v___x_1015_, 2);
v___x_1018_ = l_Lean_Fmt_fmt(v_body_1000_, v_a_1001_, v_a_1017_);
if (lean_ptr_tag(v___x_1018_) == 0)
{
lean_object* v_a_1019_; lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1033_; 
v_a_1019_ = lean_ctor_get(v___x_1018_, 0);
v_a_1020_ = lean_ctor_get(v___x_1018_, 1);
v_isSharedCheck_1033_ = !lean_is_exclusive(v___x_1018_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1022_ = v___x_1018_;
v_isShared_1023_ = v_isSharedCheck_1033_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_inc(v_a_1019_);
lean_dec(v___x_1018_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1033_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
uint8_t v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1031_; 
v___x_1024_ = 0;
v___x_1025_ = ((lean_object*)(l_Lean_Fmt_fmtMHaveLike___closed__0));
v___x_1026_ = l_Lean_Fmt_Layouts_typeAscription(v_a_1007_, v_a_1010_, v_a_1013_, v___x_1025_);
v___x_1027_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_1028_ = l_Lean_Fmt_Layouts_letDecl(v_a_1004_, v___x_1027_, v___x_1026_, v___x_1024_);
v___x_1029_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_1028_, v_a_1016_, v_a_1019_, v___x_1024_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 0, v___x_1029_);
v___x_1031_ = v___x_1022_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_a_1020_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
else
{
lean_dec(v_a_1016_);
lean_dec(v_a_1013_);
lean_dec(v_a_1010_);
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
return v___x_1018_;
}
}
else
{
lean_dec(v_a_1013_);
lean_dec(v_a_1010_);
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
lean_dec(v_body_1000_);
return v___x_1015_;
}
}
else
{
lean_dec(v_a_1010_);
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
lean_dec(v_body_1000_);
lean_dec(v_colonEqTk_999_);
return v___x_1012_;
}
}
else
{
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
lean_dec(v_body_1000_);
lean_dec(v_colonEqTk_999_);
lean_dec(v_type_x3f_998_);
return v___x_1009_;
}
}
else
{
lean_dec(v_a_1004_);
lean_dec(v_body_1000_);
lean_dec(v_colonEqTk_999_);
lean_dec(v_type_x3f_998_);
lean_dec(v_typeAscriptionTk_x3f_997_);
return v___x_1006_;
}
}
else
{
lean_dec(v_body_1000_);
lean_dec(v_colonEqTk_999_);
lean_dec(v_type_x3f_998_);
lean_dec(v_typeAscriptionTk_x3f_997_);
lean_dec(v_h_996_);
return v___x_1003_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHaveLike___boxed(lean_object* v_keywordTk_1034_, lean_object* v_h_1035_, lean_object* v_typeAscriptionTk_x3f_1036_, lean_object* v_type_x3f_1037_, lean_object* v_colonEqTk_1038_, lean_object* v_body_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_Fmt_fmtMHaveLike(v_keywordTk_1034_, v_h_1035_, v_typeAscriptionTk_x3f_1036_, v_type_x3f_1037_, v_colonEqTk_1038_, v_body_1039_, v_a_1040_, v_a_1041_);
lean_dec_ref(v_a_1040_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHave(lean_object* v_x_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = ((lean_object*)(l_Lean_Fmt_fmtMHave___closed__1));
lean_inc(v_x_1049_);
v___x_1053_ = l_Lean_Syntax_isOfKind(v_x_1049_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
lean_dec(v_x_1049_);
v___x_1054_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1054_);
lean_ctor_set(v___x_1055_, 1, v_a_1051_);
return v___x_1055_;
}
else
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v___x_1056_ = lean_unsigned_to_nat(1u);
v___x_1057_ = l_Lean_Syntax_getArg(v_x_1049_, v___x_1056_);
v___x_1058_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_1057_);
v___x_1059_ = l_Lean_Syntax_isOfKind(v___x_1057_, v___x_1058_);
if (v___x_1059_ == 0)
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
lean_dec(v___x_1057_);
lean_dec(v_x_1049_);
v___x_1060_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v_a_1051_);
return v___x_1061_;
}
else
{
lean_object* v___x_1062_; lean_object* v_mhaveTk_1063_; lean_object* v_typeAscriptionTk_x3f_1065_; lean_object* v_type_x3f_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___x_1084_; lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1062_ = lean_unsigned_to_nat(0u);
v_mhaveTk_1063_ = l_Lean_Syntax_getArg(v_x_1049_, v___x_1062_);
v___x_1084_ = lean_unsigned_to_nat(2u);
v___x_1085_ = l_Lean_Syntax_getArg(v_x_1049_, v___x_1084_);
v___x_1086_ = l_Lean_Syntax_isNone(v___x_1085_);
if (v___x_1086_ == 0)
{
uint8_t v___x_1087_; 
lean_inc(v___x_1085_);
v___x_1087_ = l_Lean_Syntax_matchesNull(v___x_1085_, v___x_1084_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
lean_dec(v___x_1085_);
lean_dec(v_mhaveTk_1063_);
lean_dec(v___x_1057_);
lean_dec(v_x_1049_);
v___x_1088_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1089_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
lean_ctor_set(v___x_1089_, 1, v_a_1051_);
return v___x_1089_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1090_; lean_object* v_type_x3f_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v_typeAscriptionTk_x3f_1090_ = l_Lean_Syntax_getArg(v___x_1085_, v___x_1062_);
v_type_x3f_1091_ = l_Lean_Syntax_getArg(v___x_1085_, v___x_1056_);
lean_dec(v___x_1085_);
v___x_1092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1092_, 0, v_typeAscriptionTk_x3f_1090_);
v___x_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1093_, 0, v_type_x3f_1091_);
v_typeAscriptionTk_x3f_1065_ = v___x_1092_;
v_type_x3f_1066_ = v___x_1093_;
v___y_1067_ = v_a_1050_;
v___y_1068_ = v_a_1051_;
goto v___jp_1064_;
}
}
else
{
lean_object* v___x_1094_; 
lean_dec(v___x_1085_);
v___x_1094_ = lean_box(0);
v_typeAscriptionTk_x3f_1065_ = v___x_1094_;
v_type_x3f_1066_ = v___x_1094_;
v___y_1067_ = v_a_1050_;
v___y_1068_ = v_a_1051_;
goto v___jp_1064_;
}
v___jp_1064_:
{
lean_object* v___x_1069_; lean_object* v_colonEqTk_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1069_ = lean_unsigned_to_nat(3u);
v_colonEqTk_1070_ = l_Lean_Syntax_getArg(v_x_1049_, v___x_1069_);
v___x_1071_ = lean_unsigned_to_nat(4u);
v___x_1072_ = l_Lean_Syntax_getArg(v_x_1049_, v___x_1071_);
lean_dec(v_x_1049_);
if (!lean_is_scalar(v_type_x3f_1066_))
{
lean_object* v_val_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1083_; 
v_val_1075_ = lean_ctor_get(v_type_x3f_1066_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_type_x3f_1066_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1077_ = v_type_x3f_1066_;
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_val_1075_);
lean_dec(v_type_x3f_1066_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1080_; 
if (v_isShared_1078_ == 0)
{
v___x_1080_ = v___x_1077_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_val_1075_);
v___x_1080_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; 
v___x_1081_ = l_Lean_Fmt_fmtMHaveLike(v_mhaveTk_1063_, v___x_1057_, v_typeAscriptionTk_x3f_1065_, v___x_1080_, v_colonEqTk_1070_, v___x_1072_, v___y_1067_, v___y_1068_);
return v___x_1081_;
}
}
}
else
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_box(0);
v___x_1074_ = l_Lean_Fmt_fmtMHaveLike(v_mhaveTk_1063_, v___x_1057_, v_typeAscriptionTk_x3f_1065_, v___x_1073_, v_colonEqTk_1070_, v___x_1072_, v___y_1067_, v___y_1068_);
return v___x_1074_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMHave___boxed(lean_object* v_x_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_Fmt_fmtMHave(v_x_1095_, v_a_1096_, v_a_1097_);
lean_dec_ref(v_a_1096_);
return v_res_1098_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1(){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1105_ = l_Lean_Fmt_fmtAttribute;
v___x_1106_ = ((lean_object*)(l_Lean_Fmt_fmtMHave___closed__1));
v___x_1107_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___closed__1));
v___x_1108_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMHave___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1105_, v___x_1106_, v___x_1107_, v___x_1108_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___boxed(lean_object* v_a_1111_){
_start:
{
lean_object* v_res_1112_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1();
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMReplace(lean_object* v_x_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1122_ = ((lean_object*)(l_Lean_Fmt_fmtMReplace___closed__1));
lean_inc(v_x_1119_);
v___x_1123_ = l_Lean_Syntax_isOfKind(v_x_1119_, v___x_1122_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
lean_dec(v_x_1119_);
v___x_1124_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1124_);
lean_ctor_set(v___x_1125_, 1, v_a_1121_);
return v___x_1125_;
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1126_ = lean_unsigned_to_nat(1u);
v___x_1127_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1126_);
v___x_1128_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_1127_);
v___x_1129_ = l_Lean_Syntax_isOfKind(v___x_1127_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
lean_dec(v___x_1127_);
lean_dec(v_x_1119_);
v___x_1130_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_a_1121_);
return v___x_1131_;
}
else
{
lean_object* v___x_1132_; lean_object* v_mreplaceTk_1133_; lean_object* v_typeAscriptionTk_x3f_1135_; lean_object* v_type_x3f_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1132_ = lean_unsigned_to_nat(0u);
v_mreplaceTk_1133_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1132_);
v___x_1154_ = lean_unsigned_to_nat(2u);
v___x_1155_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1154_);
v___x_1156_ = l_Lean_Syntax_isNone(v___x_1155_);
if (v___x_1156_ == 0)
{
uint8_t v___x_1157_; 
lean_inc(v___x_1155_);
v___x_1157_ = l_Lean_Syntax_matchesNull(v___x_1155_, v___x_1154_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec(v___x_1155_);
lean_dec(v_mreplaceTk_1133_);
lean_dec(v___x_1127_);
lean_dec(v_x_1119_);
v___x_1158_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v_a_1121_);
return v___x_1159_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1160_; lean_object* v_type_x3f_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v_typeAscriptionTk_x3f_1160_ = l_Lean_Syntax_getArg(v___x_1155_, v___x_1132_);
v_type_x3f_1161_ = l_Lean_Syntax_getArg(v___x_1155_, v___x_1126_);
lean_dec(v___x_1155_);
v___x_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1162_, 0, v_typeAscriptionTk_x3f_1160_);
v___x_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1163_, 0, v_type_x3f_1161_);
v_typeAscriptionTk_x3f_1135_ = v___x_1162_;
v_type_x3f_1136_ = v___x_1163_;
v___y_1137_ = v_a_1120_;
v___y_1138_ = v_a_1121_;
goto v___jp_1134_;
}
}
else
{
lean_object* v___x_1164_; 
lean_dec(v___x_1155_);
v___x_1164_ = lean_box(0);
v_typeAscriptionTk_x3f_1135_ = v___x_1164_;
v_type_x3f_1136_ = v___x_1164_;
v___y_1137_ = v_a_1120_;
v___y_1138_ = v_a_1121_;
goto v___jp_1134_;
}
v___jp_1134_:
{
lean_object* v___x_1139_; lean_object* v_colonEqTk_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1139_ = lean_unsigned_to_nat(3u);
v_colonEqTk_1140_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1139_);
v___x_1141_ = lean_unsigned_to_nat(4u);
v___x_1142_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1141_);
lean_dec(v_x_1119_);
if (!lean_is_scalar(v_type_x3f_1136_))
{
lean_object* v_val_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1153_; 
v_val_1145_ = lean_ctor_get(v_type_x3f_1136_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_type_x3f_1136_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1147_ = v_type_x3f_1136_;
v_isShared_1148_ = v_isSharedCheck_1153_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_val_1145_);
lean_dec(v_type_x3f_1136_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1153_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_val_1145_);
v___x_1150_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_Fmt_fmtMHaveLike(v_mreplaceTk_1133_, v___x_1127_, v_typeAscriptionTk_x3f_1135_, v___x_1150_, v_colonEqTk_1140_, v___x_1142_, v___y_1137_, v___y_1138_);
return v___x_1151_;
}
}
}
else
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = lean_box(0);
v___x_1144_ = l_Lean_Fmt_fmtMHaveLike(v_mreplaceTk_1133_, v___x_1127_, v_typeAscriptionTk_x3f_1135_, v___x_1143_, v_colonEqTk_1140_, v___x_1142_, v___y_1137_, v___y_1138_);
return v___x_1144_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMReplace___boxed(lean_object* v_x_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_Fmt_fmtMReplace(v_x_1165_, v_a_1166_, v_a_1167_);
lean_dec_ref(v_a_1166_);
return v_res_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1(){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1175_ = l_Lean_Fmt_fmtAttribute;
v___x_1176_ = ((lean_object*)(l_Lean_Fmt_fmtMReplace___closed__1));
v___x_1177_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___closed__1));
v___x_1178_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMReplace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1175_, v___x_1176_, v___x_1177_, v___x_1178_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___boxed(lean_object* v_a_1181_){
_start:
{
lean_object* v_res_1182_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1();
v_res_1182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1182_, 0, _res.v0);
}
return v_res_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatAlts(lean_object* v_x_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v___x_1192_; uint8_t v___x_1193_; 
v___x_1192_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatAlts___closed__1));
lean_inc(v_x_1189_);
v___x_1193_ = l_Lean_Syntax_isOfKind(v_x_1189_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
lean_dec(v_x_1189_);
v___x_1194_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v_a_1191_);
return v___x_1195_;
}
else
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v_pats_1198_; lean_object* v___x_1199_; 
v___x_1196_ = lean_unsigned_to_nat(0u);
v___x_1197_ = l_Lean_Syntax_getArg(v_x_1189_, v___x_1196_);
lean_dec(v_x_1189_);
v_pats_1198_ = l_Lean_Syntax_getArgs(v___x_1197_);
lean_dec(v___x_1197_);
v___x_1199_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_1198_, v_a_1190_, v_a_1191_);
if (lean_ptr_tag(v___x_1199_) == 0)
{
lean_object* v_a_1200_; lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1212_; 
v_a_1200_ = lean_ctor_get(v___x_1199_, 0);
v_a_1201_ = lean_ctor_get(v___x_1199_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1199_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1203_ = v___x_1199_;
v_isShared_1204_ = v_isSharedCheck_1212_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_inc(v_a_1200_);
lean_dec(v___x_1199_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1212_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1205_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_1206_ = l_Lean_Fmt_joinAltPats___redArg(v___x_1205_, v_a_1200_);
lean_dec(v_a_1200_);
v___x_1207_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_1206_, v___x_1193_);
lean_dec_ref(v___x_1206_);
v___x_1208_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1207_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 0, v___x_1208_);
v___x_1210_ = v___x_1203_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_a_1201_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
else
{
lean_object* v_a_1213_; lean_object* v_a_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1221_; 
v_a_1213_ = lean_ctor_get(v___x_1199_, 0);
v_a_1214_ = lean_ctor_get(v___x_1199_, 1);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1199_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1216_ = v___x_1199_;
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_a_1214_);
lean_inc(v_a_1213_);
lean_dec(v___x_1199_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1219_; 
if (v_isShared_1217_ == 0)
{
v___x_1219_ = v___x_1216_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v_a_1213_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_a_1214_);
v___x_1219_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
return v___x_1219_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatAlts___boxed(lean_object* v_x_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l_Lean_Fmt_fmtMCasesPatAlts(v_x_1222_, v_a_1223_, v_a_1224_);
lean_dec_ref(v_a_1223_);
return v_res_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1(){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1232_ = l_Lean_Fmt_fmtAttribute;
v___x_1233_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatAlts___closed__1));
v___x_1234_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___closed__1));
v___x_1235_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatAlts___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1232_, v___x_1233_, v___x_1234_, v___x_1235_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___boxed(lean_object* v_a_1238_){
_start:
{
lean_object* v_res_1239_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1();
v_res_1239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1239_, 0, _res.v0);
}
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatOne(lean_object* v_x_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
lean_object* v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__1));
lean_inc(v_x_1250_);
v___x_1254_ = l_Lean_Syntax_isOfKind(v_x_1250_, v___x_1253_);
if (v___x_1254_ == 0)
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
lean_dec(v_x_1250_);
v___x_1255_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v_a_1252_);
return v___x_1256_;
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; uint8_t v___x_1260_; 
v___x_1257_ = lean_unsigned_to_nat(0u);
v___x_1258_ = l_Lean_Syntax_getArg(v_x_1250_, v___x_1257_);
lean_dec(v_x_1250_);
v___x_1259_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1258_);
v___x_1260_ = l_Lean_Syntax_isOfKind(v___x_1258_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_dec(v___x_1258_);
v___x_1261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
lean_ctor_set(v___x_1262_, 1, v_a_1252_);
return v___x_1262_;
}
else
{
lean_object* v___x_1263_; 
v___x_1263_ = l_Lean_Fmt_fmt(v___x_1258_, v_a_1251_, v_a_1252_);
return v___x_1263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatOne___boxed(lean_object* v_x_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_Fmt_fmtMCasesPatOne(v_x_1264_, v_a_1265_, v_a_1266_);
lean_dec_ref(v_a_1265_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1(){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1274_ = l_Lean_Fmt_fmtAttribute;
v___x_1275_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__1));
v___x_1276_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___closed__1));
v___x_1277_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatOne___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1274_, v___x_1275_, v___x_1276_, v___x_1277_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___boxed(lean_object* v_a_1280_){
_start:
{
lean_object* v_res_1281_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1();
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatClear(lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_Fmt_fmtAtomic(v_a_1282_, v_a_1283_, v_a_1284_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatClear___boxed(lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_Lean_Fmt_fmtMCasesPatClear(v_a_1286_, v_a_1287_, v_a_1288_);
lean_dec_ref(v_a_1287_);
return v_res_1289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1(){
_start:
{
lean_object* v___f_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___f_1303_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__0));
v___x_1304_ = l_Lean_Fmt_fmtAttribute;
v___x_1305_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__2));
v___x_1306_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1304_, v___x_1305_, v___x_1306_, v___f_1303_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___boxed(lean_object* v_a_1309_){
_start:
{
lean_object* v_res_1310_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1();
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatTuple(lean_object* v_x_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1320_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatTuple___closed__1));
lean_inc(v_x_1317_);
v___x_1321_ = l_Lean_Syntax_isOfKind(v_x_1317_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
lean_dec(v_x_1317_);
v___x_1322_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1322_);
lean_ctor_set(v___x_1323_, 1, v_a_1319_);
return v___x_1323_;
}
else
{
lean_object* v___x_1324_; lean_object* v_lbTk_1325_; lean_object* v___x_1326_; 
v___x_1324_ = lean_unsigned_to_nat(0u);
v_lbTk_1325_ = l_Lean_Syntax_getArg(v_x_1317_, v___x_1324_);
v___x_1326_ = l_Lean_Fmt_fmt(v_lbTk_1325_, v_a_1318_, v_a_1319_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; lean_object* v_a_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v_pats_1331_; lean_object* v___x_1332_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_a_1327_);
v_a_1328_ = lean_ctor_get(v___x_1326_, 1);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___x_1326_, 2);
v___x_1329_ = lean_unsigned_to_nat(1u);
v___x_1330_ = l_Lean_Syntax_getArg(v_x_1317_, v___x_1329_);
v_pats_1331_ = l_Lean_Syntax_getArgs(v___x_1330_);
lean_dec(v___x_1330_);
v___x_1332_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_1331_, v_a_1318_, v_a_1328_);
if (lean_ptr_tag(v___x_1332_) == 0)
{
lean_object* v_a_1333_; lean_object* v_a_1334_; lean_object* v___x_1335_; lean_object* v_rbTk_1336_; lean_object* v___x_1337_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_a_1333_);
v_a_1334_ = lean_ctor_get(v___x_1332_, 1);
lean_inc(v_a_1334_);
lean_dec_ref_known(v___x_1332_, 2);
v___x_1335_ = lean_unsigned_to_nat(2u);
v_rbTk_1336_ = l_Lean_Syntax_getArg(v_x_1317_, v___x_1335_);
lean_dec(v_x_1317_);
v___x_1337_ = l_Lean_Fmt_fmt(v_rbTk_1336_, v_a_1318_, v_a_1334_);
if (lean_ptr_tag(v___x_1337_) == 0)
{
lean_object* v_a_1338_; lean_object* v_a_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1348_; 
v_a_1338_ = lean_ctor_get(v___x_1337_, 0);
v_a_1339_ = lean_ctor_get(v___x_1337_, 1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1341_ = v___x_1337_;
v_isShared_1342_ = v_isSharedCheck_1348_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_a_1339_);
lean_inc(v_a_1338_);
lean_dec(v___x_1337_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1348_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1346_; 
v___x_1343_ = ((lean_object*)(l_Lean_Fmt_fmtMExists___closed__2));
v___x_1344_ = l_Lean_Fmt_Layouts_tuple(v___x_1343_, v_a_1327_, v_a_1333_, v_a_1338_);
lean_dec(v_a_1333_);
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 0, v___x_1344_);
v___x_1346_ = v___x_1341_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_a_1339_);
v___x_1346_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
return v___x_1346_;
}
}
}
else
{
lean_dec(v_a_1333_);
lean_dec(v_a_1327_);
return v___x_1337_;
}
}
else
{
lean_object* v_a_1349_; lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
lean_dec(v_a_1327_);
lean_dec(v_x_1317_);
v_a_1349_ = lean_ctor_get(v___x_1332_, 0);
v_a_1350_ = lean_ctor_get(v___x_1332_, 1);
v_isSharedCheck_1357_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v___x_1332_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_inc(v_a_1349_);
lean_dec(v___x_1332_);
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
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_a_1349_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v_a_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
else
{
lean_dec(v_x_1317_);
return v___x_1326_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatTuple___boxed(lean_object* v_x_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_Lean_Fmt_fmtMCasesPatTuple(v_x_1358_, v_a_1359_, v_a_1360_);
lean_dec_ref(v_a_1359_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1(){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1368_ = l_Lean_Fmt_fmtAttribute;
v___x_1369_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatTuple___closed__1));
v___x_1370_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___closed__1));
v___x_1371_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatTuple___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1368_, v___x_1369_, v___x_1370_, v___x_1371_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___boxed(lean_object* v_a_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1();
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatParen(lean_object* v_x_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v___x_1385_; uint8_t v___x_1386_; 
v___x_1385_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatParen___closed__1));
lean_inc(v_x_1382_);
v___x_1386_ = l_Lean_Syntax_isOfKind(v_x_1382_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
lean_dec(v_x_1382_);
v___x_1387_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
lean_ctor_set(v___x_1388_, 1, v_a_1384_);
return v___x_1388_;
}
else
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1389_ = lean_unsigned_to_nat(1u);
v___x_1390_ = l_Lean_Syntax_getArg(v_x_1382_, v___x_1389_);
v___x_1391_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatAlts___closed__1));
lean_inc(v___x_1390_);
v___x_1392_ = l_Lean_Syntax_isOfKind(v___x_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_dec(v___x_1390_);
lean_dec(v_x_1382_);
v___x_1393_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
lean_ctor_set(v___x_1394_, 1, v_a_1384_);
return v___x_1394_;
}
else
{
lean_object* v___x_1395_; lean_object* v_lbTk_1396_; lean_object* v___x_1397_; 
v___x_1395_ = lean_unsigned_to_nat(0u);
v_lbTk_1396_ = l_Lean_Syntax_getArg(v_x_1382_, v___x_1395_);
v___x_1397_ = l_Lean_Fmt_fmt(v_lbTk_1396_, v_a_1383_, v_a_1384_);
if (lean_ptr_tag(v___x_1397_) == 0)
{
lean_object* v_a_1398_; lean_object* v_a_1399_; lean_object* v___x_1400_; 
v_a_1398_ = lean_ctor_get(v___x_1397_, 0);
lean_inc(v_a_1398_);
v_a_1399_ = lean_ctor_get(v___x_1397_, 1);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1397_, 2);
v___x_1400_ = l_Lean_Fmt_fmt(v___x_1390_, v_a_1383_, v_a_1399_);
if (lean_ptr_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v_a_1402_; lean_object* v___x_1403_; lean_object* v_rbTk_1404_; lean_object* v___x_1405_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
v_a_1402_ = lean_ctor_get(v___x_1400_, 1);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1400_, 2);
v___x_1403_ = lean_unsigned_to_nat(2u);
v_rbTk_1404_ = l_Lean_Syntax_getArg(v_x_1382_, v___x_1403_);
lean_dec(v_x_1382_);
v___x_1405_ = l_Lean_Fmt_fmt(v_rbTk_1404_, v_a_1383_, v_a_1402_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v_a_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1415_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_a_1407_ = lean_ctor_get(v___x_1405_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1409_ = v___x_1405_;
v_isShared_1410_ = v_isSharedCheck_1415_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_a_1407_);
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1415_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1411_ = l_Lean_Fmt_Layouts_parens(v_a_1398_, v_a_1401_, v_a_1406_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 0, v___x_1411_);
v___x_1413_ = v___x_1409_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_a_1407_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
else
{
lean_dec(v_a_1401_);
lean_dec(v_a_1398_);
return v___x_1405_;
}
}
else
{
lean_dec(v_a_1398_);
lean_dec(v_x_1382_);
return v___x_1400_;
}
}
else
{
lean_dec(v___x_1390_);
lean_dec(v_x_1382_);
return v___x_1397_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatParen___boxed(lean_object* v_x_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l_Lean_Fmt_fmtMCasesPatParen(v_x_1416_, v_a_1417_, v_a_1418_);
lean_dec_ref(v_a_1417_);
return v_res_1419_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1(){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1426_ = l_Lean_Fmt_fmtAttribute;
v___x_1427_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatParen___closed__1));
v___x_1428_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___closed__1));
v___x_1429_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1426_, v___x_1427_, v___x_1428_, v___x_1429_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___boxed(lean_object* v_a_1432_){
_start:
{
lean_object* v_res_1433_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1();
v_res_1433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1433_, 0, _res.v0);
}
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPure(lean_object* v_x_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatPure___closed__1));
lean_inc(v_x_1440_);
v___x_1444_ = l_Lean_Syntax_isOfKind(v_x_1440_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_dec(v_x_1440_);
v___x_1445_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1445_);
lean_ctor_set(v___x_1446_, 1, v_a_1442_);
return v___x_1446_;
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; 
v___x_1447_ = lean_unsigned_to_nat(1u);
v___x_1448_ = l_Lean_Syntax_getArg(v_x_1440_, v___x_1447_);
v___x_1449_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1448_);
v___x_1450_ = l_Lean_Syntax_isOfKind(v___x_1448_, v___x_1449_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
lean_dec(v___x_1448_);
lean_dec(v_x_1440_);
v___x_1451_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
lean_ctor_set(v___x_1452_, 1, v_a_1442_);
return v___x_1452_;
}
else
{
lean_object* v___x_1453_; lean_object* v_lbTk_1454_; lean_object* v___x_1455_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
v_lbTk_1454_ = l_Lean_Syntax_getArg(v_x_1440_, v___x_1453_);
v___x_1455_ = l_Lean_Fmt_fmt(v_lbTk_1454_, v_a_1441_, v_a_1442_);
if (lean_ptr_tag(v___x_1455_) == 0)
{
lean_object* v_a_1456_; lean_object* v_a_1457_; lean_object* v___x_1458_; 
v_a_1456_ = lean_ctor_get(v___x_1455_, 0);
lean_inc(v_a_1456_);
v_a_1457_ = lean_ctor_get(v___x_1455_, 1);
lean_inc(v_a_1457_);
lean_dec_ref_known(v___x_1455_, 2);
v___x_1458_ = l_Lean_Fmt_fmt(v___x_1448_, v_a_1441_, v_a_1457_);
if (lean_ptr_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v_a_1460_; lean_object* v___x_1461_; lean_object* v_rbTk_1462_; lean_object* v___x_1463_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
lean_inc(v_a_1459_);
v_a_1460_ = lean_ctor_get(v___x_1458_, 1);
lean_inc(v_a_1460_);
lean_dec_ref_known(v___x_1458_, 2);
v___x_1461_ = lean_unsigned_to_nat(2u);
v_rbTk_1462_ = l_Lean_Syntax_getArg(v_x_1440_, v___x_1461_);
lean_dec(v_x_1440_);
v___x_1463_ = l_Lean_Fmt_fmt(v_rbTk_1462_, v_a_1441_, v_a_1460_);
if (lean_ptr_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v_a_1465_; lean_object* v___x_1467_; uint8_t v_isShared_1468_; uint8_t v_isSharedCheck_1473_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_a_1465_ = lean_ctor_get(v___x_1463_, 1);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1467_ = v___x_1463_;
v_isShared_1468_ = v_isSharedCheck_1473_;
goto v_resetjp_1466_;
}
else
{
lean_inc(v_a_1465_);
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1467_ = lean_box(0);
v_isShared_1468_ = v_isSharedCheck_1473_;
goto v_resetjp_1466_;
}
v_resetjp_1466_:
{
lean_object* v___x_1469_; lean_object* v___x_1471_; 
v___x_1469_ = l_Lean_Fmt_Layouts_parens(v_a_1456_, v_a_1459_, v_a_1464_);
if (v_isShared_1468_ == 0)
{
lean_ctor_set(v___x_1467_, 0, v___x_1469_);
v___x_1471_ = v___x_1467_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1469_);
lean_ctor_set(v_reuseFailAlloc_1472_, 1, v_a_1465_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
else
{
lean_dec(v_a_1459_);
lean_dec(v_a_1456_);
return v___x_1463_;
}
}
else
{
lean_dec(v_a_1456_);
lean_dec(v_x_1440_);
return v___x_1458_;
}
}
else
{
lean_dec(v___x_1448_);
lean_dec(v_x_1440_);
return v___x_1455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPure___boxed(lean_object* v_x_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l_Lean_Fmt_fmtMCasesPatPure(v_x_1474_, v_a_1475_, v_a_1476_);
lean_dec_ref(v_a_1475_);
return v_res_1477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1(){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1484_ = l_Lean_Fmt_fmtAttribute;
v___x_1485_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatPure___closed__1));
v___x_1486_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___closed__1));
v___x_1487_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatPure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1484_, v___x_1485_, v___x_1486_, v___x_1487_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___boxed(lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1();
v_res_1491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1491_, 0, _res.v0);
}
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStateful(lean_object* v_x_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatStateful___closed__1));
lean_inc(v_x_1498_);
v___x_1502_ = l_Lean_Syntax_isOfKind(v_x_1498_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
lean_dec(v_x_1498_);
v___x_1503_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
lean_ctor_set(v___x_1504_, 1, v_a_1500_);
return v___x_1504_;
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1505_ = lean_unsigned_to_nat(1u);
v___x_1506_ = l_Lean_Syntax_getArg(v_x_1498_, v___x_1505_);
v___x_1507_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1506_);
v___x_1508_ = l_Lean_Syntax_isOfKind(v___x_1506_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_dec(v___x_1506_);
lean_dec(v_x_1498_);
v___x_1509_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
lean_ctor_set(v___x_1510_, 1, v_a_1500_);
return v___x_1510_;
}
else
{
lean_object* v___x_1511_; lean_object* v_boxTk_1512_; lean_object* v___x_1513_; 
v___x_1511_ = lean_unsigned_to_nat(0u);
v_boxTk_1512_ = l_Lean_Syntax_getArg(v_x_1498_, v___x_1511_);
lean_dec(v_x_1498_);
v___x_1513_ = l_Lean_Fmt_fmt(v_boxTk_1512_, v_a_1499_, v_a_1500_);
if (lean_ptr_tag(v___x_1513_) == 0)
{
lean_object* v_a_1514_; lean_object* v_a_1515_; lean_object* v___x_1516_; 
v_a_1514_ = lean_ctor_get(v___x_1513_, 0);
lean_inc(v_a_1514_);
v_a_1515_ = lean_ctor_get(v___x_1513_, 1);
lean_inc(v_a_1515_);
lean_dec_ref_known(v___x_1513_, 2);
v___x_1516_ = l_Lean_Fmt_fmt(v___x_1506_, v_a_1499_, v_a_1515_);
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1527_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
v_a_1518_ = lean_ctor_get(v___x_1516_, 1);
v_isSharedCheck_1527_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1520_ = v___x_1516_;
v_isShared_1521_ = v_isSharedCheck_1527_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_inc(v_a_1517_);
lean_dec(v___x_1516_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1527_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
uint8_t v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1525_; 
v___x_1522_ = 1;
v___x_1523_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1514_, v_a_1517_, v___x_1522_);
if (v_isShared_1521_ == 0)
{
lean_ctor_set(v___x_1520_, 0, v___x_1523_);
v___x_1525_ = v___x_1520_;
goto v_reusejp_1524_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v_a_1518_);
v___x_1525_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1524_;
}
v_reusejp_1524_:
{
return v___x_1525_;
}
}
}
else
{
lean_dec(v_a_1514_);
return v___x_1516_;
}
}
else
{
lean_dec(v___x_1506_);
return v___x_1513_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStateful___boxed(lean_object* v_x_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l_Lean_Fmt_fmtMCasesPatStateful(v_x_1528_, v_a_1529_, v_a_1530_);
lean_dec_ref(v_a_1529_);
return v_res_1531_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1(){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; 
v___x_1538_ = l_Lean_Fmt_fmtAttribute;
v___x_1539_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatStateful___closed__1));
v___x_1540_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___closed__1));
v___x_1541_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatStateful___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1538_, v___x_1539_, v___x_1540_, v___x_1541_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___boxed(lean_object* v_a_1544_){
_start:
{
lean_object* v_res_1545_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1();
v_res_1545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1545_, 0, _res.v0);
}
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev(lean_object* v_x_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_){
_start:
{
lean_object* v___x_1555_; uint8_t v___x_1556_; 
v___x_1555_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1));
lean_inc(v_x_1552_);
v___x_1556_ = l_Lean_Syntax_isOfKind(v_x_1552_, v___x_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
lean_dec(v_x_1552_);
v___x_1557_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
lean_ctor_set(v___x_1558_, 1, v_a_1554_);
return v___x_1558_;
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v___x_1559_ = lean_unsigned_to_nat(1u);
v___x_1560_ = l_Lean_Syntax_getArg(v_x_1552_, v___x_1559_);
v___x_1561_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1560_);
v___x_1562_ = l_Lean_Syntax_isOfKind(v___x_1560_, v___x_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
lean_dec(v___x_1560_);
lean_dec(v_x_1552_);
v___x_1563_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v_a_1554_);
return v___x_1564_;
}
else
{
lean_object* v___x_1565_; lean_object* v_percentTk_1566_; lean_object* v___x_1567_; 
v___x_1565_ = lean_unsigned_to_nat(0u);
v_percentTk_1566_ = l_Lean_Syntax_getArg(v_x_1552_, v___x_1565_);
lean_dec(v_x_1552_);
v___x_1567_ = l_Lean_Fmt_fmt(v_percentTk_1566_, v_a_1553_, v_a_1554_);
if (lean_ptr_tag(v___x_1567_) == 0)
{
lean_object* v_a_1568_; lean_object* v_a_1569_; lean_object* v___x_1570_; 
v_a_1568_ = lean_ctor_get(v___x_1567_, 0);
lean_inc(v_a_1568_);
v_a_1569_ = lean_ctor_get(v___x_1567_, 1);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1567_, 2);
v___x_1570_ = l_Lean_Fmt_fmt(v___x_1560_, v_a_1553_, v_a_1569_);
if (lean_ptr_tag(v___x_1570_) == 0)
{
lean_object* v_a_1571_; lean_object* v_a_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1581_; 
v_a_1571_ = lean_ctor_get(v___x_1570_, 0);
v_a_1572_ = lean_ctor_get(v___x_1570_, 1);
v_isSharedCheck_1581_ = !lean_is_exclusive(v___x_1570_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1574_ = v___x_1570_;
v_isShared_1575_ = v_isSharedCheck_1581_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_a_1572_);
lean_inc(v_a_1571_);
lean_dec(v___x_1570_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1581_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
uint8_t v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
v___x_1576_ = 1;
v___x_1577_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1568_, v_a_1571_, v___x_1576_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 0, v___x_1577_);
v___x_1579_ = v___x_1574_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_a_1572_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
}
else
{
lean_dec(v_a_1568_);
return v___x_1570_;
}
}
else
{
lean_dec(v___x_1560_);
return v___x_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatPureAbbrev___boxed(lean_object* v_x_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Lean_Fmt_fmtMCasesPatPureAbbrev(v_x_1582_, v_a_1583_, v_a_1584_);
lean_dec_ref(v_a_1583_);
return v_res_1585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1(){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1592_ = l_Lean_Fmt_fmtAttribute;
v___x_1593_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatPureAbbrev___closed__1));
v___x_1594_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___closed__1));
v___x_1595_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatPureAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1592_, v___x_1593_, v___x_1594_, v___x_1595_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___boxed(lean_object* v_a_1598_){
_start:
{
lean_object* v_res_1599_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1();
v_res_1599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1599_, 0, _res.v0);
}
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev(lean_object* v_x_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_){
_start:
{
lean_object* v___x_1609_; uint8_t v___x_1610_; 
v___x_1609_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1));
lean_inc(v_x_1606_);
v___x_1610_ = l_Lean_Syntax_isOfKind(v_x_1606_, v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
lean_dec(v_x_1606_);
v___x_1611_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1611_);
lean_ctor_set(v___x_1612_, 1, v_a_1608_);
return v___x_1612_;
}
else
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1613_ = lean_unsigned_to_nat(1u);
v___x_1614_ = l_Lean_Syntax_getArg(v_x_1606_, v___x_1613_);
v___x_1615_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1614_);
v___x_1616_ = l_Lean_Syntax_isOfKind(v___x_1614_, v___x_1615_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
lean_dec(v___x_1614_);
lean_dec(v_x_1606_);
v___x_1617_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1617_);
lean_ctor_set(v___x_1618_, 1, v_a_1608_);
return v___x_1618_;
}
else
{
lean_object* v___x_1619_; lean_object* v_hashTk_1620_; lean_object* v___x_1621_; 
v___x_1619_ = lean_unsigned_to_nat(0u);
v_hashTk_1620_ = l_Lean_Syntax_getArg(v_x_1606_, v___x_1619_);
lean_dec(v_x_1606_);
v___x_1621_ = l_Lean_Fmt_fmt(v_hashTk_1620_, v_a_1607_, v_a_1608_);
if (lean_ptr_tag(v___x_1621_) == 0)
{
lean_object* v_a_1622_; lean_object* v_a_1623_; lean_object* v___x_1624_; 
v_a_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc(v_a_1622_);
v_a_1623_ = lean_ctor_get(v___x_1621_, 1);
lean_inc(v_a_1623_);
lean_dec_ref_known(v___x_1621_, 2);
v___x_1624_ = l_Lean_Fmt_fmt(v___x_1614_, v_a_1607_, v_a_1623_);
if (lean_ptr_tag(v___x_1624_) == 0)
{
lean_object* v_a_1625_; lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1635_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 0);
v_a_1626_ = lean_ctor_get(v___x_1624_, 1);
v_isSharedCheck_1635_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1628_ = v___x_1624_;
v_isShared_1629_ = v_isSharedCheck_1635_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_inc(v_a_1625_);
lean_dec(v___x_1624_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1635_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
uint8_t v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1633_; 
v___x_1630_ = 1;
v___x_1631_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1622_, v_a_1625_, v___x_1630_);
if (v_isShared_1629_ == 0)
{
lean_ctor_set(v___x_1628_, 0, v___x_1631_);
v___x_1633_ = v___x_1628_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_a_1626_);
v___x_1633_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
return v___x_1633_;
}
}
}
else
{
lean_dec(v_a_1622_);
return v___x_1624_;
}
}
else
{
lean_dec(v___x_1614_);
return v___x_1621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___boxed(lean_object* v_x_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v_res_1639_; 
v_res_1639_ = l_Lean_Fmt_fmtMCasesPatStatefulAbbrev(v_x_1636_, v_a_1637_, v_a_1638_);
lean_dec_ref(v_a_1637_);
return v_res_1639_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1(){
_start:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1646_ = l_Lean_Fmt_fmtAttribute;
v___x_1647_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___closed__1));
v___x_1648_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___closed__1));
v___x_1649_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCasesPatStatefulAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1646_, v___x_1647_, v___x_1648_, v___x_1649_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___boxed(lean_object* v_a_1652_){
_start:
{
lean_object* v_res_1653_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1();
v_res_1653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1653_, 0, _res.v0);
}
return v_res_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCases(lean_object* v_x_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_){
_start:
{
lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = ((lean_object*)(l_Lean_Fmt_fmtMCases___closed__1));
lean_inc(v_x_1660_);
v___x_1664_ = l_Lean_Syntax_isOfKind(v_x_1660_, v___x_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
lean_dec(v_x_1660_);
v___x_1665_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
lean_ctor_set(v___x_1666_, 1, v_a_1662_);
return v___x_1666_;
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v___x_1667_ = lean_unsigned_to_nat(1u);
v___x_1668_ = l_Lean_Syntax_getArg(v_x_1660_, v___x_1667_);
v___x_1669_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_1668_);
v___x_1670_ = l_Lean_Syntax_isOfKind(v___x_1668_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_dec(v___x_1668_);
lean_dec(v_x_1660_);
v___x_1671_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
lean_ctor_set(v___x_1672_, 1, v_a_1662_);
return v___x_1672_;
}
else
{
lean_object* v___x_1673_; lean_object* v_mcasesTk_1674_; lean_object* v___x_1675_; 
v___x_1673_ = lean_unsigned_to_nat(0u);
v_mcasesTk_1674_ = l_Lean_Syntax_getArg(v_x_1660_, v___x_1673_);
v___x_1675_ = l_Lean_Fmt_fmt(v_mcasesTk_1674_, v_a_1661_, v_a_1662_);
if (lean_ptr_tag(v___x_1675_) == 0)
{
lean_object* v_a_1676_; lean_object* v_a_1677_; lean_object* v___x_1678_; 
v_a_1676_ = lean_ctor_get(v___x_1675_, 0);
lean_inc(v_a_1676_);
v_a_1677_ = lean_ctor_get(v___x_1675_, 1);
lean_inc(v_a_1677_);
lean_dec_ref_known(v___x_1675_, 2);
v___x_1678_ = l_Lean_Fmt_fmt(v___x_1668_, v_a_1661_, v_a_1677_);
if (lean_ptr_tag(v___x_1678_) == 0)
{
lean_object* v_a_1679_; lean_object* v_a_1680_; lean_object* v___x_1681_; lean_object* v_withTk_1682_; lean_object* v___x_1683_; 
v_a_1679_ = lean_ctor_get(v___x_1678_, 0);
lean_inc(v_a_1679_);
v_a_1680_ = lean_ctor_get(v___x_1678_, 1);
lean_inc(v_a_1680_);
lean_dec_ref_known(v___x_1678_, 2);
v___x_1681_ = lean_unsigned_to_nat(2u);
v_withTk_1682_ = l_Lean_Syntax_getArg(v_x_1660_, v___x_1681_);
v___x_1683_ = l_Lean_Fmt_fmt(v_withTk_1682_, v_a_1661_, v_a_1680_);
if (lean_ptr_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; lean_object* v_a_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1684_);
v_a_1685_ = lean_ctor_get(v___x_1683_, 1);
lean_inc(v_a_1685_);
lean_dec_ref_known(v___x_1683_, 2);
v___x_1686_ = lean_unsigned_to_nat(3u);
v___x_1687_ = l_Lean_Syntax_getArg(v_x_1660_, v___x_1686_);
lean_dec(v_x_1660_);
v___x_1688_ = l_Lean_Fmt_fmt(v___x_1687_, v_a_1661_, v_a_1685_);
if (lean_ptr_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1708_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
v_a_1690_ = lean_ctor_get(v___x_1688_, 1);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1692_ = v___x_1688_;
v_isShared_1693_ = v_isSharedCheck_1708_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_inc(v_a_1689_);
lean_dec(v___x_1688_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1708_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; uint8_t v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1706_; 
v___x_1694_ = lean_mk_empty_array_with_capacity(v___x_1681_);
lean_inc_ref(v___x_1694_);
v___x_1695_ = lean_array_push(v___x_1694_, v_a_1676_);
v___x_1696_ = lean_array_push(v___x_1695_, v_a_1679_);
v___x_1697_ = 0;
v___x_1698_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1698_, 0, v___x_1670_);
lean_ctor_set_uint8(v___x_1698_, 1, v___x_1697_);
lean_ctor_set_uint8(v___x_1698_, 2, v___x_1697_);
lean_ctor_set_uint8(v___x_1698_, 3, v___x_1697_);
lean_inc_ref(v___x_1698_);
v___x_1699_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1696_, v___x_1698_);
v___x_1700_ = 0;
v___x_1701_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_1684_, v_a_1689_, v___x_1700_);
v___x_1702_ = lean_array_push(v___x_1694_, v___x_1699_);
v___x_1703_ = lean_array_push(v___x_1702_, v___x_1701_);
v___x_1704_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1703_, v___x_1698_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1704_);
v___x_1706_ = v___x_1692_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v_a_1690_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
else
{
lean_dec(v_a_1684_);
lean_dec(v_a_1679_);
lean_dec(v_a_1676_);
return v___x_1688_;
}
}
else
{
lean_dec(v_a_1679_);
lean_dec(v_a_1676_);
lean_dec(v_x_1660_);
return v___x_1683_;
}
}
else
{
lean_dec(v_a_1676_);
lean_dec(v_x_1660_);
return v___x_1678_;
}
}
else
{
lean_dec(v___x_1668_);
lean_dec(v_x_1660_);
return v___x_1675_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMCases___boxed(lean_object* v_x_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_Fmt_fmtMCases(v_x_1709_, v_a_1710_, v_a_1711_);
lean_dec_ref(v_a_1710_);
return v_res_1712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1(){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1719_ = l_Lean_Fmt_fmtAttribute;
v___x_1720_ = ((lean_object*)(l_Lean_Fmt_fmtMCases___closed__1));
v___x_1721_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___closed__1));
v___x_1722_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMCases___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1719_, v___x_1720_, v___x_1721_, v___x_1722_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___boxed(lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1();
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatOne(lean_object* v_x_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_){
_start:
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatOne___closed__1));
lean_inc(v_x_1733_);
v___x_1737_ = l_Lean_Syntax_isOfKind(v_x_1733_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; lean_object* v___x_1739_; 
lean_dec(v_x_1733_);
v___x_1738_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1738_);
lean_ctor_set(v___x_1739_, 1, v_a_1735_);
return v___x_1739_;
}
else
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; 
v___x_1740_ = lean_unsigned_to_nat(0u);
v___x_1741_ = l_Lean_Syntax_getArg(v_x_1733_, v___x_1740_);
lean_dec(v_x_1733_);
v___x_1742_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1741_);
v___x_1743_ = l_Lean_Syntax_isOfKind(v___x_1741_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v___x_1741_);
v___x_1744_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v_a_1735_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Lean_Fmt_fmt(v___x_1741_, v_a_1734_, v_a_1735_);
return v___x_1746_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatOne___boxed(lean_object* v_x_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = l_Lean_Fmt_fmtMRefinePatOne(v_x_1747_, v_a_1748_, v_a_1749_);
lean_dec_ref(v_a_1748_);
return v_res_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1(){
_start:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1757_ = l_Lean_Fmt_fmtAttribute;
v___x_1758_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatOne___closed__1));
v___x_1759_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___closed__1));
v___x_1760_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatOne___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1757_, v___x_1758_, v___x_1759_, v___x_1760_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___boxed(lean_object* v_a_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1();
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatTuple(lean_object* v_x_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatTuple___closed__1));
lean_inc(v_x_1777_);
v___x_1781_ = l_Lean_Syntax_isOfKind(v_x_1777_, v___x_1780_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
lean_dec(v_x_1777_);
v___x_1782_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___x_1782_);
lean_ctor_set(v___x_1783_, 1, v_a_1779_);
return v___x_1783_;
}
else
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1784_ = lean_unsigned_to_nat(1u);
v___x_1785_ = l_Lean_Syntax_getArg(v_x_1777_, v___x_1784_);
v___x_1786_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatTuple___closed__3));
lean_inc(v___x_1785_);
v___x_1787_ = l_Lean_Syntax_isOfKind(v___x_1785_, v___x_1786_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
lean_dec(v___x_1785_);
lean_dec(v_x_1777_);
v___x_1788_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
lean_ctor_set(v___x_1789_, 1, v_a_1779_);
return v___x_1789_;
}
else
{
lean_object* v___x_1790_; lean_object* v_lbTk_1791_; lean_object* v___x_1792_; 
v___x_1790_ = lean_unsigned_to_nat(0u);
v_lbTk_1791_ = l_Lean_Syntax_getArg(v_x_1777_, v___x_1790_);
v___x_1792_ = l_Lean_Fmt_fmt(v_lbTk_1791_, v_a_1778_, v_a_1779_);
if (lean_ptr_tag(v___x_1792_) == 0)
{
lean_object* v_a_1793_; lean_object* v_a_1794_; lean_object* v___x_1795_; lean_object* v_pats_1796_; lean_object* v___x_1797_; 
v_a_1793_ = lean_ctor_get(v___x_1792_, 0);
lean_inc(v_a_1793_);
v_a_1794_ = lean_ctor_get(v___x_1792_, 1);
lean_inc(v_a_1794_);
lean_dec_ref_known(v___x_1792_, 2);
v___x_1795_ = l_Lean_Syntax_getArg(v___x_1785_, v___x_1790_);
lean_dec(v___x_1785_);
v_pats_1796_ = l_Lean_Syntax_getArgs(v___x_1795_);
lean_dec(v___x_1795_);
v___x_1797_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_1796_, v_a_1778_, v_a_1794_);
if (lean_ptr_tag(v___x_1797_) == 0)
{
lean_object* v_a_1798_; lean_object* v_a_1799_; lean_object* v___x_1800_; lean_object* v_rbTk_1801_; lean_object* v___x_1802_; 
v_a_1798_ = lean_ctor_get(v___x_1797_, 0);
lean_inc(v_a_1798_);
v_a_1799_ = lean_ctor_get(v___x_1797_, 1);
lean_inc(v_a_1799_);
lean_dec_ref_known(v___x_1797_, 2);
v___x_1800_ = lean_unsigned_to_nat(2u);
v_rbTk_1801_ = l_Lean_Syntax_getArg(v_x_1777_, v___x_1800_);
lean_dec(v_x_1777_);
v___x_1802_ = l_Lean_Fmt_fmt(v_rbTk_1801_, v_a_1778_, v_a_1799_);
if (lean_ptr_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v_a_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1813_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
v_a_1804_ = lean_ctor_get(v___x_1802_, 1);
v_isSharedCheck_1813_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1806_ = v___x_1802_;
v_isShared_1807_ = v_isSharedCheck_1813_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_a_1804_);
lean_inc(v_a_1803_);
lean_dec(v___x_1802_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1813_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1811_; 
v___x_1808_ = ((lean_object*)(l_Lean_Fmt_fmtMExists___closed__2));
v___x_1809_ = l_Lean_Fmt_Layouts_tuple(v___x_1808_, v_a_1793_, v_a_1798_, v_a_1803_);
lean_dec(v_a_1798_);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 0, v___x_1809_);
v___x_1811_ = v___x_1806_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1809_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v_a_1804_);
v___x_1811_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
return v___x_1811_;
}
}
}
else
{
lean_dec(v_a_1798_);
lean_dec(v_a_1793_);
return v___x_1802_;
}
}
else
{
lean_object* v_a_1814_; lean_object* v_a_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1822_; 
lean_dec(v_a_1793_);
lean_dec(v_x_1777_);
v_a_1814_ = lean_ctor_get(v___x_1797_, 0);
v_a_1815_ = lean_ctor_get(v___x_1797_, 1);
v_isSharedCheck_1822_ = !lean_is_exclusive(v___x_1797_);
if (v_isSharedCheck_1822_ == 0)
{
v___x_1817_ = v___x_1797_;
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_a_1815_);
lean_inc(v_a_1814_);
lean_dec(v___x_1797_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1820_; 
if (v_isShared_1818_ == 0)
{
v___x_1820_ = v___x_1817_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_a_1814_);
lean_ctor_set(v_reuseFailAlloc_1821_, 1, v_a_1815_);
v___x_1820_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
return v___x_1820_;
}
}
}
}
else
{
lean_dec(v___x_1785_);
lean_dec(v_x_1777_);
return v___x_1792_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatTuple___boxed(lean_object* v_x_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_){
_start:
{
lean_object* v_res_1826_; 
v_res_1826_ = l_Lean_Fmt_fmtMRefinePatTuple(v_x_1823_, v_a_1824_, v_a_1825_);
lean_dec_ref(v_a_1824_);
return v_res_1826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1(){
_start:
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1833_ = l_Lean_Fmt_fmtAttribute;
v___x_1834_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatTuple___closed__1));
v___x_1835_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___closed__1));
v___x_1836_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatTuple___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1833_, v___x_1834_, v___x_1835_, v___x_1836_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___boxed(lean_object* v_a_1839_){
_start:
{
lean_object* v_res_1840_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1();
v_res_1840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1840_, 0, _res.v0);
}
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatParen(lean_object* v_x_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_){
_start:
{
lean_object* v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatParen___closed__1));
lean_inc(v_x_1847_);
v___x_1851_ = l_Lean_Syntax_isOfKind(v_x_1847_, v___x_1850_);
if (v___x_1851_ == 0)
{
lean_object* v___x_1852_; lean_object* v___x_1853_; 
lean_dec(v_x_1847_);
v___x_1852_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1852_);
lean_ctor_set(v___x_1853_, 1, v_a_1849_);
return v___x_1853_;
}
else
{
lean_object* v___x_1854_; lean_object* v_lbTk_1855_; lean_object* v___x_1856_; 
v___x_1854_ = lean_unsigned_to_nat(0u);
v_lbTk_1855_ = l_Lean_Syntax_getArg(v_x_1847_, v___x_1854_);
v___x_1856_ = l_Lean_Fmt_fmt(v_lbTk_1855_, v_a_1848_, v_a_1849_);
if (lean_ptr_tag(v___x_1856_) == 0)
{
lean_object* v_a_1857_; lean_object* v_a_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v_a_1857_ = lean_ctor_get(v___x_1856_, 0);
lean_inc(v_a_1857_);
v_a_1858_ = lean_ctor_get(v___x_1856_, 1);
lean_inc(v_a_1858_);
lean_dec_ref_known(v___x_1856_, 2);
v___x_1859_ = lean_unsigned_to_nat(1u);
v___x_1860_ = l_Lean_Syntax_getArg(v_x_1847_, v___x_1859_);
v___x_1861_ = l_Lean_Fmt_fmt(v___x_1860_, v_a_1848_, v_a_1858_);
if (lean_ptr_tag(v___x_1861_) == 0)
{
lean_object* v_a_1862_; lean_object* v_a_1863_; lean_object* v___x_1864_; lean_object* v_rbTk_1865_; lean_object* v___x_1866_; 
v_a_1862_ = lean_ctor_get(v___x_1861_, 0);
lean_inc(v_a_1862_);
v_a_1863_ = lean_ctor_get(v___x_1861_, 1);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1861_, 2);
v___x_1864_ = lean_unsigned_to_nat(2u);
v_rbTk_1865_ = l_Lean_Syntax_getArg(v_x_1847_, v___x_1864_);
lean_dec(v_x_1847_);
v___x_1866_ = l_Lean_Fmt_fmt(v_rbTk_1865_, v_a_1848_, v_a_1863_);
if (lean_ptr_tag(v___x_1866_) == 0)
{
lean_object* v_a_1867_; lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1876_; 
v_a_1867_ = lean_ctor_get(v___x_1866_, 0);
v_a_1868_ = lean_ctor_get(v___x_1866_, 1);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1870_ = v___x_1866_;
v_isShared_1871_ = v_isSharedCheck_1876_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_inc(v_a_1867_);
lean_dec(v___x_1866_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1876_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1872_; lean_object* v___x_1874_; 
v___x_1872_ = l_Lean_Fmt_Layouts_parens(v_a_1857_, v_a_1862_, v_a_1867_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 0, v___x_1872_);
v___x_1874_ = v___x_1870_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v_a_1868_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
return v___x_1874_;
}
}
}
else
{
lean_dec(v_a_1862_);
lean_dec(v_a_1857_);
return v___x_1866_;
}
}
else
{
lean_dec(v_a_1857_);
lean_dec(v_x_1847_);
return v___x_1861_;
}
}
else
{
lean_dec(v_x_1847_);
return v___x_1856_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatParen___boxed(lean_object* v_x_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Lean_Fmt_fmtMRefinePatParen(v_x_1877_, v_a_1878_, v_a_1879_);
lean_dec_ref(v_a_1878_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1(){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1887_ = l_Lean_Fmt_fmtAttribute;
v___x_1888_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatParen___closed__1));
v___x_1889_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___closed__1));
v___x_1890_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1887_, v___x_1888_, v___x_1889_, v___x_1890_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___boxed(lean_object* v_a_1893_){
_start:
{
lean_object* v_res_1894_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1();
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPure(lean_object* v_x_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1904_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatPure___closed__1));
lean_inc(v_x_1901_);
v___x_1905_ = l_Lean_Syntax_isOfKind(v_x_1901_, v___x_1904_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
lean_dec(v_x_1901_);
v___x_1906_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
lean_ctor_set(v___x_1907_, 1, v_a_1903_);
return v___x_1907_;
}
else
{
lean_object* v___x_1908_; lean_object* v_lbTk_1909_; lean_object* v___x_1910_; 
v___x_1908_ = lean_unsigned_to_nat(0u);
v_lbTk_1909_ = l_Lean_Syntax_getArg(v_x_1901_, v___x_1908_);
v___x_1910_ = l_Lean_Fmt_fmt(v_lbTk_1909_, v_a_1902_, v_a_1903_);
if (lean_ptr_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; lean_object* v_a_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
v_a_1912_ = lean_ctor_get(v___x_1910_, 1);
lean_inc(v_a_1912_);
lean_dec_ref_known(v___x_1910_, 2);
v___x_1913_ = lean_unsigned_to_nat(1u);
v___x_1914_ = l_Lean_Syntax_getArg(v_x_1901_, v___x_1913_);
v___x_1915_ = l_Lean_Fmt_fmt(v___x_1914_, v_a_1902_, v_a_1912_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v_a_1917_; lean_object* v___x_1918_; lean_object* v_rbTk_1919_; lean_object* v___x_1920_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1916_);
v_a_1917_ = lean_ctor_get(v___x_1915_, 1);
lean_inc(v_a_1917_);
lean_dec_ref_known(v___x_1915_, 2);
v___x_1918_ = lean_unsigned_to_nat(2u);
v_rbTk_1919_ = l_Lean_Syntax_getArg(v_x_1901_, v___x_1918_);
lean_dec(v_x_1901_);
v___x_1920_ = l_Lean_Fmt_fmt(v_rbTk_1919_, v_a_1902_, v_a_1917_);
if (lean_ptr_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v_a_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1930_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_a_1922_ = lean_ctor_get(v___x_1920_, 1);
v_isSharedCheck_1930_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1930_ == 0)
{
v___x_1924_ = v___x_1920_;
v_isShared_1925_ = v_isSharedCheck_1930_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_a_1922_);
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1930_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1926_; lean_object* v___x_1928_; 
v___x_1926_ = l_Lean_Fmt_Layouts_parens(v_a_1911_, v_a_1916_, v_a_1921_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 0, v___x_1926_);
v___x_1928_ = v___x_1924_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1929_, 1, v_a_1922_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
else
{
lean_dec(v_a_1916_);
lean_dec(v_a_1911_);
return v___x_1920_;
}
}
else
{
lean_dec(v_a_1911_);
lean_dec(v_x_1901_);
return v___x_1915_;
}
}
else
{
lean_dec(v_x_1901_);
return v___x_1910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPure___boxed(lean_object* v_x_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Lean_Fmt_fmtMRefinePatPure(v_x_1931_, v_a_1932_, v_a_1933_);
lean_dec_ref(v_a_1932_);
return v_res_1934_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1(){
_start:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1941_ = l_Lean_Fmt_fmtAttribute;
v___x_1942_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatPure___closed__1));
v___x_1943_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___closed__1));
v___x_1944_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatPure___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1941_, v___x_1942_, v___x_1943_, v___x_1944_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___boxed(lean_object* v_a_1947_){
_start:
{
lean_object* v_res_1948_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1();
v_res_1948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1948_, 0, _res.v0);
}
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStateful(lean_object* v_x_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1958_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatStateful___closed__1));
lean_inc(v_x_1955_);
v___x_1959_ = l_Lean_Syntax_isOfKind(v_x_1955_, v___x_1958_);
if (v___x_1959_ == 0)
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
lean_dec(v_x_1955_);
v___x_1960_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
lean_ctor_set(v___x_1961_, 1, v_a_1957_);
return v___x_1961_;
}
else
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1962_ = lean_unsigned_to_nat(1u);
v___x_1963_ = l_Lean_Syntax_getArg(v_x_1955_, v___x_1962_);
v___x_1964_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_1963_);
v___x_1965_ = l_Lean_Syntax_isOfKind(v___x_1963_, v___x_1964_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
lean_dec(v___x_1963_);
lean_dec(v_x_1955_);
v___x_1966_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
lean_ctor_set(v___x_1967_, 1, v_a_1957_);
return v___x_1967_;
}
else
{
lean_object* v___x_1968_; lean_object* v_boxTk_1969_; lean_object* v___x_1970_; 
v___x_1968_ = lean_unsigned_to_nat(0u);
v_boxTk_1969_ = l_Lean_Syntax_getArg(v_x_1955_, v___x_1968_);
lean_dec(v_x_1955_);
v___x_1970_ = l_Lean_Fmt_fmt(v_boxTk_1969_, v_a_1956_, v_a_1957_);
if (lean_ptr_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; lean_object* v_a_1972_; lean_object* v___x_1973_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_a_1971_);
v_a_1972_ = lean_ctor_get(v___x_1970_, 1);
lean_inc(v_a_1972_);
lean_dec_ref_known(v___x_1970_, 2);
v___x_1973_ = l_Lean_Fmt_fmt(v___x_1963_, v_a_1956_, v_a_1972_);
if (lean_ptr_tag(v___x_1973_) == 0)
{
lean_object* v_a_1974_; lean_object* v_a_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1984_; 
v_a_1974_ = lean_ctor_get(v___x_1973_, 0);
v_a_1975_ = lean_ctor_get(v___x_1973_, 1);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1973_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1977_ = v___x_1973_;
v_isShared_1978_ = v_isSharedCheck_1984_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_a_1975_);
lean_inc(v_a_1974_);
lean_dec(v___x_1973_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1984_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
uint8_t v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1979_ = 1;
v___x_1980_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1971_, v_a_1974_, v___x_1979_);
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 0, v___x_1980_);
v___x_1982_ = v___x_1977_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1983_, 1, v_a_1975_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
return v___x_1982_;
}
}
}
else
{
lean_dec(v_a_1971_);
return v___x_1973_;
}
}
else
{
lean_dec(v___x_1963_);
return v___x_1970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStateful___boxed(lean_object* v_x_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l_Lean_Fmt_fmtMRefinePatStateful(v_x_1985_, v_a_1986_, v_a_1987_);
lean_dec_ref(v_a_1986_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1(){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1995_ = l_Lean_Fmt_fmtAttribute;
v___x_1996_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatStateful___closed__1));
v___x_1997_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___closed__1));
v___x_1998_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatStateful___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1995_, v___x_1996_, v___x_1997_, v___x_1998_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___boxed(lean_object* v_a_2001_){
_start:
{
lean_object* v_res_2002_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1();
v_res_2002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2002_, 0, _res.v0);
}
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatHole(lean_object* v_x_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2012_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatHole___closed__1));
lean_inc(v_x_2009_);
v___x_2013_ = l_Lean_Syntax_isOfKind(v_x_2009_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
lean_dec(v_x_2009_);
v___x_2014_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
lean_ctor_set(v___x_2015_, 1, v_a_2011_);
return v___x_2015_;
}
else
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2016_ = lean_unsigned_to_nat(1u);
v___x_2017_ = l_Lean_Syntax_getArg(v_x_2009_, v___x_2016_);
v___x_2018_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_2017_);
v___x_2019_ = l_Lean_Syntax_isOfKind(v___x_2017_, v___x_2018_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec(v___x_2017_);
lean_dec(v_x_2009_);
v___x_2020_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2020_);
lean_ctor_set(v___x_2021_, 1, v_a_2011_);
return v___x_2021_;
}
else
{
lean_object* v___x_2022_; lean_object* v_questionTk_2023_; lean_object* v___x_2024_; 
v___x_2022_ = lean_unsigned_to_nat(0u);
v_questionTk_2023_ = l_Lean_Syntax_getArg(v_x_2009_, v___x_2022_);
lean_dec(v_x_2009_);
v___x_2024_ = l_Lean_Fmt_fmt(v_questionTk_2023_, v_a_2010_, v_a_2011_);
if (lean_ptr_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; lean_object* v_a_2026_; lean_object* v___x_2027_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2025_);
v_a_2026_ = lean_ctor_get(v___x_2024_, 1);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2024_, 2);
v___x_2027_ = l_Lean_Fmt_fmt(v___x_2017_, v_a_2010_, v_a_2026_);
if (lean_ptr_tag(v___x_2027_) == 0)
{
lean_object* v_a_2028_; lean_object* v_a_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2038_; 
v_a_2028_ = lean_ctor_get(v___x_2027_, 0);
v_a_2029_ = lean_ctor_get(v___x_2027_, 1);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_2027_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2031_ = v___x_2027_;
v_isShared_2032_ = v_isSharedCheck_2038_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_a_2029_);
lean_inc(v_a_2028_);
lean_dec(v___x_2027_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2038_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
uint8_t v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2036_; 
v___x_2033_ = 1;
v___x_2034_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_2025_, v_a_2028_, v___x_2033_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 0, v___x_2034_);
v___x_2036_ = v___x_2031_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v___x_2034_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_a_2029_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
else
{
lean_dec(v_a_2025_);
return v___x_2027_;
}
}
else
{
lean_dec(v___x_2017_);
return v___x_2024_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatHole___boxed(lean_object* v_x_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_){
_start:
{
lean_object* v_res_2042_; 
v_res_2042_ = l_Lean_Fmt_fmtMRefinePatHole(v_x_2039_, v_a_2040_, v_a_2041_);
lean_dec_ref(v_a_2040_);
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1(){
_start:
{
lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2049_ = l_Lean_Fmt_fmtAttribute;
v___x_2050_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatHole___closed__1));
v___x_2051_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___closed__1));
v___x_2052_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatHole___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2049_, v___x_2050_, v___x_2051_, v___x_2052_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___boxed(lean_object* v_a_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1();
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev(lean_object* v_x_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v___x_2066_; uint8_t v___x_2067_; 
v___x_2066_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1));
lean_inc(v_x_2063_);
v___x_2067_ = l_Lean_Syntax_isOfKind(v_x_2063_, v___x_2066_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; lean_object* v___x_2069_; 
lean_dec(v_x_2063_);
v___x_2068_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v_a_2065_);
return v___x_2069_;
}
else
{
lean_object* v___x_2070_; lean_object* v_percentTk_2071_; lean_object* v___x_2072_; 
v___x_2070_ = lean_unsigned_to_nat(0u);
v_percentTk_2071_ = l_Lean_Syntax_getArg(v_x_2063_, v___x_2070_);
v___x_2072_ = l_Lean_Fmt_fmt(v_percentTk_2071_, v_a_2064_, v_a_2065_);
if (lean_ptr_tag(v___x_2072_) == 0)
{
lean_object* v_a_2073_; lean_object* v_a_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v_a_2073_ = lean_ctor_get(v___x_2072_, 0);
lean_inc(v_a_2073_);
v_a_2074_ = lean_ctor_get(v___x_2072_, 1);
lean_inc(v_a_2074_);
lean_dec_ref_known(v___x_2072_, 2);
v___x_2075_ = lean_unsigned_to_nat(1u);
v___x_2076_ = l_Lean_Syntax_getArg(v_x_2063_, v___x_2075_);
lean_dec(v_x_2063_);
v___x_2077_ = l_Lean_Fmt_fmt(v___x_2076_, v_a_2064_, v_a_2074_);
if (lean_ptr_tag(v___x_2077_) == 0)
{
lean_object* v_a_2078_; lean_object* v_a_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2088_; 
v_a_2078_ = lean_ctor_get(v___x_2077_, 0);
v_a_2079_ = lean_ctor_get(v___x_2077_, 1);
v_isSharedCheck_2088_ = !lean_is_exclusive(v___x_2077_);
if (v_isSharedCheck_2088_ == 0)
{
v___x_2081_ = v___x_2077_;
v_isShared_2082_ = v_isSharedCheck_2088_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_a_2079_);
lean_inc(v_a_2078_);
lean_dec(v___x_2077_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2088_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
uint8_t v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2086_; 
v___x_2083_ = 1;
v___x_2084_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_2073_, v_a_2078_, v___x_2083_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set(v___x_2081_, 0, v___x_2084_);
v___x_2086_ = v___x_2081_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v___x_2084_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_a_2079_);
v___x_2086_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
return v___x_2086_;
}
}
}
else
{
lean_dec(v_a_2073_);
return v___x_2077_;
}
}
else
{
lean_dec(v_x_2063_);
return v___x_2072_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatPureAbbrev___boxed(lean_object* v_x_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l_Lean_Fmt_fmtMRefinePatPureAbbrev(v_x_2089_, v_a_2090_, v_a_2091_);
lean_dec_ref(v_a_2090_);
return v_res_2092_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1(){
_start:
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2099_ = l_Lean_Fmt_fmtAttribute;
v___x_2100_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatPureAbbrev___closed__1));
v___x_2101_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___closed__1));
v___x_2102_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatPureAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2099_, v___x_2100_, v___x_2101_, v___x_2102_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___boxed(lean_object* v_a_2105_){
_start:
{
lean_object* v_res_2106_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1();
v_res_2106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2106_, 0, _res.v0);
}
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev(lean_object* v_x_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_){
_start:
{
lean_object* v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1));
lean_inc(v_x_2113_);
v___x_2117_ = l_Lean_Syntax_isOfKind(v_x_2113_, v___x_2116_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2118_; lean_object* v___x_2119_; 
lean_dec(v_x_2113_);
v___x_2118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
lean_ctor_set(v___x_2119_, 1, v_a_2115_);
return v___x_2119_;
}
else
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; 
v___x_2120_ = lean_unsigned_to_nat(1u);
v___x_2121_ = l_Lean_Syntax_getArg(v_x_2113_, v___x_2120_);
v___x_2122_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_2121_);
v___x_2123_ = l_Lean_Syntax_isOfKind(v___x_2121_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_object* v___x_2124_; lean_object* v___x_2125_; 
lean_dec(v___x_2121_);
lean_dec(v_x_2113_);
v___x_2124_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2124_);
lean_ctor_set(v___x_2125_, 1, v_a_2115_);
return v___x_2125_;
}
else
{
lean_object* v___x_2126_; lean_object* v_hashTk_2127_; lean_object* v___x_2128_; 
v___x_2126_ = lean_unsigned_to_nat(0u);
v_hashTk_2127_ = l_Lean_Syntax_getArg(v_x_2113_, v___x_2126_);
lean_dec(v_x_2113_);
v___x_2128_ = l_Lean_Fmt_fmt(v_hashTk_2127_, v_a_2114_, v_a_2115_);
if (lean_ptr_tag(v___x_2128_) == 0)
{
lean_object* v_a_2129_; lean_object* v_a_2130_; lean_object* v___x_2131_; 
v_a_2129_ = lean_ctor_get(v___x_2128_, 0);
lean_inc(v_a_2129_);
v_a_2130_ = lean_ctor_get(v___x_2128_, 1);
lean_inc(v_a_2130_);
lean_dec_ref_known(v___x_2128_, 2);
v___x_2131_ = l_Lean_Fmt_fmt(v___x_2121_, v_a_2114_, v_a_2130_);
if (lean_ptr_tag(v___x_2131_) == 0)
{
lean_object* v_a_2132_; lean_object* v_a_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2142_; 
v_a_2132_ = lean_ctor_get(v___x_2131_, 0);
v_a_2133_ = lean_ctor_get(v___x_2131_, 1);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2131_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2135_ = v___x_2131_;
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_a_2133_);
lean_inc(v_a_2132_);
lean_dec(v___x_2131_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
uint8_t v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2137_ = 1;
v___x_2138_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_2129_, v_a_2132_, v___x_2137_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v___x_2138_);
v___x_2140_ = v___x_2135_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2138_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v_a_2133_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
return v___x_2140_;
}
}
}
else
{
lean_dec(v_a_2129_);
return v___x_2131_;
}
}
else
{
lean_dec(v___x_2121_);
return v___x_2128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___boxed(lean_object* v_x_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v_res_2146_; 
v_res_2146_ = l_Lean_Fmt_fmtMRefinePatStatefulAbbrev(v_x_2143_, v_a_2144_, v_a_2145_);
lean_dec_ref(v_a_2144_);
return v_res_2146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1(){
_start:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2153_ = l_Lean_Fmt_fmtAttribute;
v___x_2154_ = ((lean_object*)(l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___closed__1));
v___x_2155_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___closed__1));
v___x_2156_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRefinePatStatefulAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2153_, v___x_2154_, v___x_2155_, v___x_2156_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___boxed(lean_object* v_a_2159_){
_start:
{
lean_object* v_res_2160_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1();
v_res_2160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2160_, 0, _res.v0);
}
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatCases(lean_object* v_x_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = ((lean_object*)(l_Lean_Fmt_fmtMIntroPatCases___closed__1));
lean_inc(v_x_2167_);
v___x_2171_ = l_Lean_Syntax_isOfKind(v_x_2167_, v___x_2170_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
lean_dec(v_x_2167_);
v___x_2172_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2172_);
lean_ctor_set(v___x_2173_, 1, v_a_2169_);
return v___x_2173_;
}
else
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2174_ = lean_unsigned_to_nat(0u);
v___x_2175_ = l_Lean_Syntax_getArg(v_x_2167_, v___x_2174_);
lean_dec(v_x_2167_);
v___x_2176_ = l_Lean_Fmt_fmt(v___x_2175_, v_a_2168_, v_a_2169_);
return v___x_2176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatCases___boxed(lean_object* v_x_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l_Lean_Fmt_fmtMIntroPatCases(v_x_2177_, v_a_2178_, v_a_2179_);
lean_dec_ref(v_a_2178_);
return v_res_2180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1(){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2187_ = l_Lean_Fmt_fmtAttribute;
v___x_2188_ = ((lean_object*)(l_Lean_Fmt_fmtMIntroPatCases___closed__1));
v___x_2189_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___closed__1));
v___x_2190_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMIntroPatCases___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2187_, v___x_2188_, v___x_2189_, v___x_2190_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___boxed(lean_object* v_a_2193_){
_start:
{
lean_object* v_res_2194_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1();
v_res_2194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2194_, 0, _res.v0);
}
return v_res_2194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatForall(lean_object* v_x_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v___x_2204_; uint8_t v___x_2205_; 
v___x_2204_ = ((lean_object*)(l_Lean_Fmt_fmtMIntroPatForall___closed__1));
lean_inc(v_x_2201_);
v___x_2205_ = l_Lean_Syntax_isOfKind(v_x_2201_, v___x_2204_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
lean_dec(v_x_2201_);
v___x_2206_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
lean_ctor_set(v___x_2207_, 1, v_a_2203_);
return v___x_2207_;
}
else
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2208_ = lean_unsigned_to_nat(1u);
v___x_2209_ = l_Lean_Syntax_getArg(v_x_2201_, v___x_2208_);
v___x_2210_ = ((lean_object*)(l_Lean_Fmt_fmtMCasesPatOne___closed__3));
lean_inc(v___x_2209_);
v___x_2211_ = l_Lean_Syntax_isOfKind(v___x_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec(v___x_2209_);
lean_dec(v_x_2201_);
v___x_2212_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v_a_2203_);
return v___x_2213_;
}
else
{
lean_object* v___x_2214_; lean_object* v_forallTk_2215_; lean_object* v___x_2216_; 
v___x_2214_ = lean_unsigned_to_nat(0u);
v_forallTk_2215_ = l_Lean_Syntax_getArg(v_x_2201_, v___x_2214_);
lean_dec(v_x_2201_);
v___x_2216_ = l_Lean_Fmt_fmt(v_forallTk_2215_, v_a_2202_, v_a_2203_);
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v_a_2217_; lean_object* v_a_2218_; lean_object* v___x_2219_; 
v_a_2217_ = lean_ctor_get(v___x_2216_, 0);
lean_inc(v_a_2217_);
v_a_2218_ = lean_ctor_get(v___x_2216_, 1);
lean_inc(v_a_2218_);
lean_dec_ref_known(v___x_2216_, 2);
v___x_2219_ = l_Lean_Fmt_fmt(v___x_2209_, v_a_2202_, v_a_2218_);
if (lean_ptr_tag(v___x_2219_) == 0)
{
lean_object* v_a_2220_; lean_object* v_a_2221_; lean_object* v___x_2223_; uint8_t v_isShared_2224_; uint8_t v_isSharedCheck_2230_; 
v_a_2220_ = lean_ctor_get(v___x_2219_, 0);
v_a_2221_ = lean_ctor_get(v___x_2219_, 1);
v_isSharedCheck_2230_ = !lean_is_exclusive(v___x_2219_);
if (v_isSharedCheck_2230_ == 0)
{
v___x_2223_ = v___x_2219_;
v_isShared_2224_ = v_isSharedCheck_2230_;
goto v_resetjp_2222_;
}
else
{
lean_inc(v_a_2221_);
lean_inc(v_a_2220_);
lean_dec(v___x_2219_);
v___x_2223_ = lean_box(0);
v_isShared_2224_ = v_isSharedCheck_2230_;
goto v_resetjp_2222_;
}
v_resetjp_2222_:
{
uint8_t v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2228_; 
v___x_2225_ = 2;
v___x_2226_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_2217_, v_a_2220_, v___x_2225_);
if (v_isShared_2224_ == 0)
{
lean_ctor_set(v___x_2223_, 0, v___x_2226_);
v___x_2228_ = v___x_2223_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2226_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v_a_2221_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
else
{
lean_dec(v_a_2217_);
return v___x_2219_;
}
}
else
{
lean_dec(v___x_2209_);
return v___x_2216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMIntroPatForall___boxed(lean_object* v_x_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_){
_start:
{
lean_object* v_res_2234_; 
v_res_2234_ = l_Lean_Fmt_fmtMIntroPatForall(v_x_2231_, v_a_2232_, v_a_2233_);
lean_dec_ref(v_a_2232_);
return v_res_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1(){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2241_ = l_Lean_Fmt_fmtAttribute;
v___x_2242_ = ((lean_object*)(l_Lean_Fmt_fmtMIntroPatForall___closed__1));
v___x_2243_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___closed__1));
v___x_2244_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMIntroPatForall___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2241_, v___x_2242_, v___x_2243_, v___x_2244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___boxed(lean_object* v_a_2247_){
_start:
{
lean_object* v_res_2248_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1();
v_res_2248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2248_, 0, _res.v0);
}
return v_res_2248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatOne(lean_object* v_x_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v___x_2258_; uint8_t v___x_2259_; 
v___x_2258_ = ((lean_object*)(l_Lean_Fmt_fmtMRevertPatOne___closed__1));
lean_inc(v_x_2255_);
v___x_2259_ = l_Lean_Syntax_isOfKind(v_x_2255_, v___x_2258_);
if (v___x_2259_ == 0)
{
lean_object* v___x_2260_; lean_object* v___x_2261_; 
lean_dec(v_x_2255_);
v___x_2260_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2261_, 0, v___x_2260_);
lean_ctor_set(v___x_2261_, 1, v_a_2257_);
return v___x_2261_;
}
else
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; uint8_t v___x_2265_; 
v___x_2262_ = lean_unsigned_to_nat(0u);
v___x_2263_ = l_Lean_Syntax_getArg(v_x_2255_, v___x_2262_);
lean_dec(v_x_2255_);
v___x_2264_ = ((lean_object*)(l_Lean_Fmt_fmtMClear___closed__6));
lean_inc(v___x_2263_);
v___x_2265_ = l_Lean_Syntax_isOfKind(v___x_2263_, v___x_2264_);
if (v___x_2265_ == 0)
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
lean_dec(v___x_2263_);
v___x_2266_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2266_);
lean_ctor_set(v___x_2267_, 1, v_a_2257_);
return v___x_2267_;
}
else
{
lean_object* v___x_2268_; 
v___x_2268_ = l_Lean_Fmt_fmt(v___x_2263_, v_a_2256_, v_a_2257_);
return v___x_2268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatOne___boxed(lean_object* v_x_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l_Lean_Fmt_fmtMRevertPatOne(v_x_2269_, v_a_2270_, v_a_2271_);
lean_dec_ref(v_a_2270_);
return v_res_2272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1(){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2279_ = l_Lean_Fmt_fmtAttribute;
v___x_2280_ = ((lean_object*)(l_Lean_Fmt_fmtMRevertPatOne___closed__1));
v___x_2281_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___closed__1));
v___x_2282_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRevertPatOne___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2279_, v___x_2280_, v___x_2281_, v___x_2282_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___boxed(lean_object* v_a_2285_){
_start:
{
lean_object* v_res_2286_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1();
v_res_2286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2286_, 0, _res.v0);
}
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatForall(lean_object* v_x_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___x_2316_; uint8_t v___x_2317_; 
v___x_2316_ = ((lean_object*)(l_Lean_Fmt_fmtMRevertPatForall___closed__1));
lean_inc(v_x_2296_);
v___x_2317_ = l_Lean_Syntax_isOfKind(v_x_2296_, v___x_2316_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; lean_object* v___x_2319_; 
lean_dec(v_x_2296_);
v___x_2318_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
lean_ctor_set(v___x_2319_, 1, v_a_2298_);
return v___x_2319_;
}
else
{
lean_object* v___x_2320_; lean_object* v_forallTk_2321_; lean_object* v_n_x3f_2323_; lean_object* v___y_2324_; lean_object* v___y_2325_; lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v___x_2342_; 
v___x_2320_ = lean_unsigned_to_nat(0u);
v_forallTk_2321_ = l_Lean_Syntax_getArg(v_x_2296_, v___x_2320_);
v___x_2340_ = lean_unsigned_to_nat(1u);
v___x_2341_ = l_Lean_Syntax_getArg(v_x_2296_, v___x_2340_);
lean_dec(v_x_2296_);
v___x_2342_ = l_Lean_Syntax_isNone(v___x_2341_);
if (v___x_2342_ == 0)
{
uint8_t v___x_2343_; 
lean_inc(v___x_2341_);
v___x_2343_ = l_Lean_Syntax_matchesNull(v___x_2341_, v___x_2340_);
if (v___x_2343_ == 0)
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
lean_dec(v___x_2341_);
lean_dec(v_forallTk_2321_);
v___x_2344_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
lean_ctor_set(v___x_2345_, 1, v_a_2298_);
return v___x_2345_;
}
else
{
lean_object* v_n_x3f_2346_; lean_object* v___x_2347_; uint8_t v___x_2348_; 
v_n_x3f_2346_ = l_Lean_Syntax_getArg(v___x_2341_, v___x_2320_);
lean_dec(v___x_2341_);
v___x_2347_ = ((lean_object*)(l_Lean_Fmt_fmtMRevertPatForall___closed__3));
lean_inc(v_n_x3f_2346_);
v___x_2348_ = l_Lean_Syntax_isOfKind(v_n_x3f_2346_, v___x_2347_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
lean_dec(v_n_x3f_2346_);
lean_dec(v_forallTk_2321_);
v___x_2349_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2349_);
lean_ctor_set(v___x_2350_, 1, v_a_2298_);
return v___x_2350_;
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2351_, 0, v_n_x3f_2346_);
v_n_x3f_2323_ = v___x_2351_;
v___y_2324_ = v_a_2297_;
v___y_2325_ = v_a_2298_;
goto v___jp_2322_;
}
}
}
else
{
lean_object* v___x_2352_; 
lean_dec(v___x_2341_);
v___x_2352_ = lean_box(0);
v_n_x3f_2323_ = v___x_2352_;
v___y_2324_ = v_a_2297_;
v___y_2325_ = v_a_2298_;
goto v___jp_2322_;
}
v___jp_2322_:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Lean_Fmt_fmt(v_forallTk_2321_, v___y_2324_, v___y_2325_);
if (lean_ptr_tag(v___x_2326_) == 0)
{
if (!lean_is_scalar(v_n_x3f_2323_))
{
lean_object* v_a_2330_; lean_object* v_a_2331_; lean_object* v_val_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2339_; 
v_a_2330_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_a_2330_);
v_a_2331_ = lean_ctor_get(v___x_2326_, 1);
lean_inc(v_a_2331_);
lean_dec_ref_known(v___x_2326_, 2);
v_val_2332_ = lean_ctor_get(v_n_x3f_2323_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_n_x3f_2323_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2334_ = v_n_x3f_2323_;
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_val_2332_);
lean_dec(v_n_x3f_2323_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v_val_2332_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
v___y_2300_ = v_a_2330_;
v___y_2301_ = v_a_2331_;
v___y_2302_ = v___y_2324_;
v___y_2303_ = v___x_2337_;
goto v___jp_2299_;
}
}
}
else
{
lean_object* v_a_2327_; lean_object* v_a_2328_; lean_object* v___x_2329_; 
v_a_2327_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_a_2327_);
v_a_2328_ = lean_ctor_get(v___x_2326_, 1);
lean_inc(v_a_2328_);
lean_dec_ref_known(v___x_2326_, 2);
v___x_2329_ = lean_box(0);
v___y_2300_ = v_a_2327_;
v___y_2301_ = v_a_2328_;
v___y_2302_ = v___y_2324_;
v___y_2303_ = v___x_2329_;
goto v___jp_2299_;
}
}
else
{
lean_dec(v_n_x3f_2323_);
return v___x_2326_;
}
}
}
v___jp_2299_:
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Lean_Fmt_fmt_x3f(v___y_2303_, v___y_2302_, v___y_2301_);
if (lean_ptr_tag(v___x_2304_) == 0)
{
lean_object* v_a_2305_; lean_object* v_a_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2315_; 
v_a_2305_ = lean_ctor_get(v___x_2304_, 0);
v_a_2306_ = lean_ctor_get(v___x_2304_, 1);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2304_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2308_ = v___x_2304_;
v_isShared_2309_ = v_isSharedCheck_2315_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_a_2306_);
lean_inc(v_a_2305_);
lean_dec(v___x_2304_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2315_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
uint8_t v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2313_; 
v___x_2310_ = 2;
v___x_2311_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_2300_, v_a_2305_, v___x_2310_);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 0, v___x_2311_);
v___x_2313_ = v___x_2308_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2314_, 1, v_a_2306_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
else
{
lean_dec_ref(v___y_2300_);
return v___x_2304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMRevertPatForall___boxed(lean_object* v_x_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l_Lean_Fmt_fmtMRevertPatForall(v_x_2353_, v_a_2354_, v_a_2355_);
lean_dec_ref(v_a_2354_);
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1(){
_start:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2363_ = l_Lean_Fmt_fmtAttribute;
v___x_2364_ = ((lean_object*)(l_Lean_Fmt_fmtMRevertPatForall___closed__1));
v___x_2365_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___closed__1));
v___x_2366_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMRevertPatForall___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2363_, v___x_2364_, v___x_2365_, v___x_2366_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___boxed(lean_object* v_a_2369_){
_start:
{
lean_object* v_res_2370_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1();
v_res_2370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2370_, 0, _res.v0);
}
return v_res_2370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlt(lean_object* v_x_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_){
_start:
{
lean_object* v___x_2386_; uint8_t v___x_2387_; 
v___x_2386_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlt___closed__1));
lean_inc(v_x_2383_);
v___x_2387_ = l_Lean_Syntax_isOfKind(v_x_2383_, v___x_2386_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
lean_dec(v_x_2383_);
v___x_2388_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2388_);
lean_ctor_set(v___x_2389_, 1, v_a_2385_);
return v___x_2389_;
}
else
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; uint8_t v___x_2393_; 
v___x_2390_ = lean_unsigned_to_nat(3u);
v___x_2391_ = l_Lean_Syntax_getArg(v_x_2383_, v___x_2390_);
v___x_2392_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlt___closed__3));
lean_inc(v___x_2391_);
v___x_2393_ = l_Lean_Syntax_isOfKind(v___x_2391_, v___x_2392_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec(v___x_2391_);
lean_dec(v_x_2383_);
v___x_2394_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2394_);
lean_ctor_set(v___x_2395_, 1, v_a_2385_);
return v___x_2395_;
}
else
{
lean_object* v___x_2396_; lean_object* v_pipeTk_2397_; lean_object* v___x_2398_; 
v___x_2396_ = lean_unsigned_to_nat(0u);
v_pipeTk_2397_ = l_Lean_Syntax_getArg(v_x_2383_, v___x_2396_);
v___x_2398_ = l_Lean_Fmt_fmt(v_pipeTk_2397_, v_a_2384_, v_a_2385_);
if (lean_ptr_tag(v___x_2398_) == 0)
{
lean_object* v_a_2399_; lean_object* v_a_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v_args_2403_; lean_object* v___x_2404_; 
v_a_2399_ = lean_ctor_get(v___x_2398_, 0);
lean_inc(v_a_2399_);
v_a_2400_ = lean_ctor_get(v___x_2398_, 1);
lean_inc(v_a_2400_);
lean_dec_ref_known(v___x_2398_, 2);
v___x_2401_ = lean_unsigned_to_nat(1u);
v___x_2402_ = l_Lean_Syntax_getArg(v_x_2383_, v___x_2401_);
v_args_2403_ = l_Lean_Syntax_getArgs(v___x_2402_);
lean_dec(v___x_2402_);
v___x_2404_ = l_Lean_Fmt_fmtTSepArray___redArg(v_args_2403_, v_a_2384_, v_a_2400_);
if (lean_ptr_tag(v___x_2404_) == 0)
{
lean_object* v_a_2405_; lean_object* v_a_2406_; lean_object* v___x_2407_; lean_object* v_arrowTk_2408_; lean_object* v___x_2409_; 
v_a_2405_ = lean_ctor_get(v___x_2404_, 0);
lean_inc(v_a_2405_);
v_a_2406_ = lean_ctor_get(v___x_2404_, 1);
lean_inc(v_a_2406_);
lean_dec_ref_known(v___x_2404_, 2);
v___x_2407_ = lean_unsigned_to_nat(2u);
v_arrowTk_2408_ = l_Lean_Syntax_getArg(v_x_2383_, v___x_2407_);
lean_dec(v_x_2383_);
v___x_2409_ = l_Lean_Fmt_fmt(v_arrowTk_2408_, v_a_2384_, v_a_2406_);
if (lean_ptr_tag(v___x_2409_) == 0)
{
lean_object* v_a_2410_; lean_object* v_a_2411_; lean_object* v___x_2412_; 
v_a_2410_ = lean_ctor_get(v___x_2409_, 0);
lean_inc(v_a_2410_);
v_a_2411_ = lean_ctor_get(v___x_2409_, 1);
lean_inc(v_a_2411_);
lean_dec_ref_known(v___x_2409_, 2);
v___x_2412_ = l_Lean_Fmt_fmt(v___x_2391_, v_a_2384_, v_a_2411_);
if (lean_ptr_tag(v___x_2412_) == 0)
{
lean_object* v_a_2413_; lean_object* v_a_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2424_; 
v_a_2413_ = lean_ctor_get(v___x_2412_, 0);
v_a_2414_ = lean_ctor_get(v___x_2412_, 1);
v_isSharedCheck_2424_ = !lean_is_exclusive(v___x_2412_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2416_ = v___x_2412_;
v_isShared_2417_ = v_isSharedCheck_2424_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_a_2414_);
lean_inc(v_a_2413_);
lean_dec(v___x_2412_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2424_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2418_; uint8_t v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v___x_2418_ = l_Lean_Fmt_joinAltPats___redArg(v_a_2399_, v_a_2405_);
lean_dec(v_a_2405_);
v___x_2419_ = 0;
v___x_2420_ = l_Lean_Fmt_Layouts_alt(v___x_2418_, v_a_2410_, v_a_2413_, v___x_2419_);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 0, v___x_2420_);
v___x_2422_ = v___x_2416_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v___x_2420_);
lean_ctor_set(v_reuseFailAlloc_2423_, 1, v_a_2414_);
v___x_2422_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
return v___x_2422_;
}
}
}
else
{
lean_object* v_a_2425_; lean_object* v_a_2426_; lean_object* v___x_2428_; uint8_t v_isShared_2429_; uint8_t v_isSharedCheck_2433_; 
lean_dec(v_a_2410_);
lean_dec(v_a_2405_);
lean_dec(v_a_2399_);
v_a_2425_ = lean_ctor_get(v___x_2412_, 0);
v_a_2426_ = lean_ctor_get(v___x_2412_, 1);
v_isSharedCheck_2433_ = !lean_is_exclusive(v___x_2412_);
if (v_isSharedCheck_2433_ == 0)
{
v___x_2428_ = v___x_2412_;
v_isShared_2429_ = v_isSharedCheck_2433_;
goto v_resetjp_2427_;
}
else
{
lean_inc(v_a_2426_);
lean_inc(v_a_2425_);
lean_dec(v___x_2412_);
v___x_2428_ = lean_box(0);
v_isShared_2429_ = v_isSharedCheck_2433_;
goto v_resetjp_2427_;
}
v_resetjp_2427_:
{
lean_object* v___x_2431_; 
if (v_isShared_2429_ == 0)
{
v___x_2431_ = v___x_2428_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_a_2425_);
lean_ctor_set(v_reuseFailAlloc_2432_, 1, v_a_2426_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
}
}
else
{
lean_object* v_a_2434_; lean_object* v_a_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2442_; 
lean_dec(v_a_2405_);
lean_dec(v_a_2399_);
lean_dec(v___x_2391_);
v_a_2434_ = lean_ctor_get(v___x_2409_, 0);
v_a_2435_ = lean_ctor_get(v___x_2409_, 1);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2409_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2437_ = v___x_2409_;
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_a_2435_);
lean_inc(v_a_2434_);
lean_dec(v___x_2409_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v___x_2440_; 
if (v_isShared_2438_ == 0)
{
v___x_2440_ = v___x_2437_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_a_2434_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v_a_2435_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
return v___x_2440_;
}
}
}
}
else
{
lean_object* v_a_2443_; lean_object* v_a_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2451_; 
lean_dec(v_a_2399_);
lean_dec(v___x_2391_);
lean_dec(v_x_2383_);
v_a_2443_ = lean_ctor_get(v___x_2404_, 0);
v_a_2444_ = lean_ctor_get(v___x_2404_, 1);
v_isSharedCheck_2451_ = !lean_is_exclusive(v___x_2404_);
if (v_isSharedCheck_2451_ == 0)
{
v___x_2446_ = v___x_2404_;
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_a_2444_);
lean_inc(v_a_2443_);
lean_dec(v___x_2404_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2449_; 
if (v_isShared_2447_ == 0)
{
v___x_2449_ = v___x_2446_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_a_2443_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_a_2444_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
else
{
lean_object* v_a_2452_; lean_object* v_a_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2460_; 
lean_dec(v___x_2391_);
lean_dec(v_x_2383_);
v_a_2452_ = lean_ctor_get(v___x_2398_, 0);
v_a_2453_ = lean_ctor_get(v___x_2398_, 1);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2398_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2455_ = v___x_2398_;
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_a_2453_);
lean_inc(v_a_2452_);
lean_dec(v___x_2398_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2458_; 
if (v_isShared_2456_ == 0)
{
v___x_2458_ = v___x_2455_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_a_2452_);
lean_ctor_set(v_reuseFailAlloc_2459_, 1, v_a_2453_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return v___x_2458_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlt___boxed(lean_object* v_x_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_){
_start:
{
lean_object* v_res_2464_; 
v_res_2464_ = l_Lean_Fmt_fmtVCAlt(v_x_2461_, v_a_2462_, v_a_2463_);
lean_dec_ref(v_a_2462_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0(size_t v_sz_2465_, size_t v_i_2466_, lean_object* v_bs_2467_){
_start:
{
uint8_t v___x_2468_; 
v___x_2468_ = lean_usize_dec_lt(v_i_2466_, v_sz_2465_);
if (v___x_2468_ == 0)
{
lean_object* v___x_2469_; 
v___x_2469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2469_, 0, v_bs_2467_);
return v___x_2469_;
}
else
{
lean_object* v_v_2470_; lean_object* v___x_2471_; uint8_t v___x_2472_; 
v_v_2470_ = lean_array_uget(v_bs_2467_, v_i_2466_);
v___x_2471_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlt___closed__1));
lean_inc(v_v_2470_);
v___x_2472_ = l_Lean_Syntax_isOfKind(v_v_2470_, v___x_2471_);
if (v___x_2472_ == 0)
{
lean_object* v___x_2473_; 
lean_dec(v_v_2470_);
lean_dec_ref(v_bs_2467_);
v___x_2473_ = lean_box(0);
return v___x_2473_;
}
else
{
lean_object* v___x_2474_; lean_object* v_bs_x27_2475_; size_t v___x_2476_; size_t v___x_2477_; lean_object* v___x_2478_; 
v___x_2474_ = lean_unsigned_to_nat(0u);
v_bs_x27_2475_ = lean_array_uset(v_bs_2467_, v_i_2466_, v___x_2474_);
v___x_2476_ = ((size_t)1ULL);
v___x_2477_ = lean_usize_add(v_i_2466_, v___x_2476_);
v___x_2478_ = lean_array_uset(v_bs_x27_2475_, v_i_2466_, v_v_2470_);
v_i_2466_ = v___x_2477_;
v_bs_2467_ = v___x_2478_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0___boxed(lean_object* v_sz_2480_, lean_object* v_i_2481_, lean_object* v_bs_2482_){
_start:
{
size_t v_sz_boxed_2483_; size_t v_i_boxed_2484_; lean_object* v_res_2485_; 
v_sz_boxed_2483_ = lean_unbox_usize(v_sz_2480_);
lean_dec(v_sz_2480_);
v_i_boxed_2484_ = lean_unbox_usize(v_i_2481_);
lean_dec(v_i_2481_);
v_res_2485_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0(v_sz_boxed_2483_, v_i_boxed_2484_, v_bs_2482_);
return v_res_2485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1(size_t v_sz_2486_, size_t v_i_2487_, lean_object* v_bs_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_){
_start:
{
uint8_t v___x_2491_; 
v___x_2491_ = lean_usize_dec_lt(v_i_2487_, v_sz_2486_);
if (v___x_2491_ == 0)
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2492_, 0, v_bs_2488_);
lean_ctor_set(v___x_2492_, 1, v___y_2490_);
return v___x_2492_;
}
else
{
lean_object* v_v_2493_; lean_object* v___x_2494_; 
v_v_2493_ = lean_array_uget_borrowed(v_bs_2488_, v_i_2487_);
lean_inc(v_v_2493_);
v___x_2494_ = l_Lean_Fmt_fmtVCAlt(v_v_2493_, v___y_2489_, v___y_2490_);
if (lean_ptr_tag(v___x_2494_) == 0)
{
lean_object* v_a_2495_; lean_object* v_a_2496_; lean_object* v___x_2497_; lean_object* v_bs_x27_2498_; size_t v___x_2499_; size_t v___x_2500_; lean_object* v___x_2501_; 
v_a_2495_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_a_2495_);
v_a_2496_ = lean_ctor_get(v___x_2494_, 1);
lean_inc(v_a_2496_);
lean_dec_ref_known(v___x_2494_, 2);
v___x_2497_ = lean_unsigned_to_nat(0u);
v_bs_x27_2498_ = lean_array_uset(v_bs_2488_, v_i_2487_, v___x_2497_);
v___x_2499_ = ((size_t)1ULL);
v___x_2500_ = lean_usize_add(v_i_2487_, v___x_2499_);
v___x_2501_ = lean_array_uset(v_bs_x27_2498_, v_i_2487_, v_a_2495_);
v_i_2487_ = v___x_2500_;
v_bs_2488_ = v___x_2501_;
v___y_2490_ = v_a_2496_;
goto _start;
}
else
{
lean_object* v_a_2503_; lean_object* v_a_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2511_; 
lean_dec_ref(v_bs_2488_);
v_a_2503_ = lean_ctor_get(v___x_2494_, 0);
v_a_2504_ = lean_ctor_get(v___x_2494_, 1);
v_isSharedCheck_2511_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2506_ = v___x_2494_;
v_isShared_2507_ = v_isSharedCheck_2511_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_a_2504_);
lean_inc(v_a_2503_);
lean_dec(v___x_2494_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2511_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2509_; 
if (v_isShared_2507_ == 0)
{
v___x_2509_ = v___x_2506_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_a_2503_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v_a_2504_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1___boxed(lean_object* v_sz_2512_, lean_object* v_i_2513_, lean_object* v_bs_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
size_t v_sz_boxed_2517_; size_t v_i_boxed_2518_; lean_object* v_res_2519_; 
v_sz_boxed_2517_ = lean_unbox_usize(v_sz_2512_);
lean_dec(v_sz_2512_);
v_i_boxed_2518_ = lean_unbox_usize(v_i_2513_);
lean_dec(v_i_2513_);
v_res_2519_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1(v_sz_boxed_2517_, v_i_boxed_2518_, v_bs_2514_, v___y_2515_, v___y_2516_);
lean_dec_ref(v___y_2515_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlts(lean_object* v_x_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_){
_start:
{
lean_object* v___x_2529_; uint8_t v___x_2530_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2536_; size_t v___y_2537_; lean_object* v___y_2538_; 
v___x_2529_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlts___closed__1));
lean_inc(v_x_2526_);
v___x_2530_ = l_Lean_Syntax_isOfKind(v_x_2526_, v___x_2529_);
if (v___x_2530_ == 0)
{
lean_object* v___x_2570_; lean_object* v___x_2571_; 
lean_dec(v_x_2526_);
v___x_2570_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2570_);
lean_ctor_set(v___x_2571_, 1, v_a_2528_);
return v___x_2571_;
}
else
{
lean_object* v___x_2572_; lean_object* v_withTk_2573_; lean_object* v_tac_x3f_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___x_2601_; lean_object* v___x_2602_; uint8_t v___x_2603_; 
v___x_2572_ = lean_unsigned_to_nat(0u);
v_withTk_2573_ = l_Lean_Syntax_getArg(v_x_2526_, v___x_2572_);
v___x_2601_ = lean_unsigned_to_nat(1u);
v___x_2602_ = l_Lean_Syntax_getArg(v_x_2526_, v___x_2601_);
v___x_2603_ = l_Lean_Syntax_isNone(v___x_2602_);
if (v___x_2603_ == 0)
{
uint8_t v___x_2604_; 
lean_inc(v___x_2602_);
v___x_2604_ = l_Lean_Syntax_matchesNull(v___x_2602_, v___x_2601_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
lean_dec(v___x_2602_);
lean_dec(v_withTk_2573_);
lean_dec(v_x_2526_);
v___x_2605_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
lean_ctor_set(v___x_2606_, 1, v_a_2528_);
return v___x_2606_;
}
else
{
lean_object* v_tac_x3f_2607_; lean_object* v___x_2608_; 
v_tac_x3f_2607_ = l_Lean_Syntax_getArg(v___x_2602_, v___x_2572_);
lean_dec(v___x_2602_);
v___x_2608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2608_, 0, v_tac_x3f_2607_);
v_tac_x3f_2575_ = v___x_2608_;
v___y_2576_ = v_a_2527_;
v___y_2577_ = v_a_2528_;
goto v___jp_2574_;
}
}
else
{
lean_object* v___x_2609_; 
lean_dec(v___x_2602_);
v___x_2609_ = lean_box(0);
v_tac_x3f_2575_ = v___x_2609_;
v___y_2576_ = v_a_2527_;
v___y_2577_ = v_a_2528_;
goto v___jp_2574_;
}
v___jp_2574_:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; size_t v_sz_2581_; size_t v___x_2582_; lean_object* v___x_2583_; 
v___x_2578_ = lean_unsigned_to_nat(2u);
v___x_2579_ = l_Lean_Syntax_getArg(v_x_2526_, v___x_2578_);
lean_dec(v_x_2526_);
v___x_2580_ = l_Lean_Syntax_getArgs(v___x_2579_);
lean_dec(v___x_2579_);
v_sz_2581_ = lean_array_size(v___x_2580_);
v___x_2582_ = ((size_t)0ULL);
v___x_2583_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__0(v_sz_2581_, v___x_2582_, v___x_2580_);
if (!lean_is_scalar(v___x_2583_))
{
lean_object* v_val_2586_; lean_object* v___x_2587_; 
v_val_2586_ = lean_ctor_get(v___x_2583_, 0);
lean_inc(v_val_2586_);
lean_dec_ref_known(v___x_2583_, 1);
v___x_2587_ = l_Lean_Fmt_fmt(v_withTk_2573_, v___y_2576_, v___y_2577_);
if (lean_ptr_tag(v___x_2587_) == 0)
{
if (!lean_is_scalar(v_tac_x3f_2575_))
{
lean_object* v_a_2591_; lean_object* v_a_2592_; lean_object* v_val_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2600_; 
v_a_2591_ = lean_ctor_get(v___x_2587_, 0);
lean_inc(v_a_2591_);
v_a_2592_ = lean_ctor_get(v___x_2587_, 1);
lean_inc(v_a_2592_);
lean_dec_ref_known(v___x_2587_, 2);
v_val_2593_ = lean_ctor_get(v_tac_x3f_2575_, 0);
v_isSharedCheck_2600_ = !lean_is_exclusive(v_tac_x3f_2575_);
if (v_isSharedCheck_2600_ == 0)
{
v___x_2595_ = v_tac_x3f_2575_;
v_isShared_2596_ = v_isSharedCheck_2600_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_val_2593_);
lean_dec(v_tac_x3f_2575_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2600_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2598_; 
if (v_isShared_2596_ == 0)
{
v___x_2598_ = v___x_2595_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v_val_2593_);
v___x_2598_ = v_reuseFailAlloc_2599_;
goto v_reusejp_2597_;
}
v_reusejp_2597_:
{
v___y_2532_ = v_a_2592_;
v___y_2533_ = v___x_2578_;
v___y_2534_ = v_a_2591_;
v___y_2535_ = v_val_2586_;
v___y_2536_ = v___y_2576_;
v___y_2537_ = v___x_2582_;
v___y_2538_ = v___x_2598_;
goto v___jp_2531_;
}
}
}
else
{
lean_object* v_a_2588_; lean_object* v_a_2589_; lean_object* v___x_2590_; 
v_a_2588_ = lean_ctor_get(v___x_2587_, 0);
lean_inc(v_a_2588_);
v_a_2589_ = lean_ctor_get(v___x_2587_, 1);
lean_inc(v_a_2589_);
lean_dec_ref_known(v___x_2587_, 2);
v___x_2590_ = lean_box(0);
v___y_2532_ = v_a_2589_;
v___y_2533_ = v___x_2578_;
v___y_2534_ = v_a_2588_;
v___y_2535_ = v_val_2586_;
v___y_2536_ = v___y_2576_;
v___y_2537_ = v___x_2582_;
v___y_2538_ = v___x_2590_;
goto v___jp_2531_;
}
}
else
{
lean_dec(v_val_2586_);
lean_dec(v_tac_x3f_2575_);
return v___x_2587_;
}
}
else
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
lean_dec(v_tac_x3f_2575_);
lean_dec(v_withTk_2573_);
v___x_2584_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
lean_ctor_set(v___x_2585_, 1, v___y_2577_);
return v___x_2585_;
}
}
}
v___jp_2531_:
{
lean_object* v___x_2539_; 
v___x_2539_ = l_Lean_Fmt_fmt_x3f(v___y_2538_, v___y_2536_, v___y_2532_);
if (lean_ptr_tag(v___x_2539_) == 0)
{
lean_object* v_a_2540_; lean_object* v_a_2541_; size_t v_sz_2542_; lean_object* v___x_2543_; 
v_a_2540_ = lean_ctor_get(v___x_2539_, 0);
lean_inc(v_a_2540_);
v_a_2541_ = lean_ctor_get(v___x_2539_, 1);
lean_inc(v_a_2541_);
lean_dec_ref_known(v___x_2539_, 2);
v_sz_2542_ = lean_array_size(v___y_2535_);
v___x_2543_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCAlts_spec__1(v_sz_2542_, v___y_2537_, v___y_2535_, v___y_2536_, v_a_2541_);
if (lean_ptr_tag(v___x_2543_) == 0)
{
lean_object* v_a_2544_; lean_object* v_a_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2560_; 
v_a_2544_ = lean_ctor_get(v___x_2543_, 0);
v_a_2545_ = lean_ctor_get(v___x_2543_, 1);
v_isSharedCheck_2560_ = !lean_is_exclusive(v___x_2543_);
if (v_isSharedCheck_2560_ == 0)
{
v___x_2547_ = v___x_2543_;
v_isShared_2548_ = v_isSharedCheck_2560_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_a_2545_);
lean_inc(v_a_2544_);
lean_dec(v___x_2543_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2560_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; uint8_t v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
v___x_2549_ = lean_mk_empty_array_with_capacity(v___y_2533_);
v___x_2550_ = lean_array_push(v___x_2549_, v___y_2534_);
v___x_2551_ = lean_array_push(v___x_2550_, v_a_2540_);
v___x_2552_ = 0;
v___x_2553_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2553_, 0, v___x_2530_);
lean_ctor_set_uint8(v___x_2553_, 1, v___x_2552_);
lean_ctor_set_uint8(v___x_2553_, 2, v___x_2552_);
lean_ctor_set_uint8(v___x_2553_, 3, v___x_2552_);
v___x_2554_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2551_, v___x_2553_);
v___x_2555_ = 0;
v___x_2556_ = l_Lean_Fmt_Layouts_keywordPrefixedAlts(v___x_2554_, v_a_2544_, v___x_2555_);
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 0, v___x_2556_);
v___x_2558_ = v___x_2547_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_a_2545_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
else
{
lean_object* v_a_2561_; lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2569_; 
lean_dec(v_a_2540_);
lean_dec_ref(v___y_2534_);
v_a_2561_ = lean_ctor_get(v___x_2543_, 0);
v_a_2562_ = lean_ctor_get(v___x_2543_, 1);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2543_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2564_ = v___x_2543_;
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_inc(v_a_2561_);
lean_dec(v___x_2543_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2567_; 
if (v_isShared_2565_ == 0)
{
v___x_2567_ = v___x_2564_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2568_; 
v_reuseFailAlloc_2568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2568_, 0, v_a_2561_);
lean_ctor_set(v_reuseFailAlloc_2568_, 1, v_a_2562_);
v___x_2567_ = v_reuseFailAlloc_2568_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
return v___x_2567_;
}
}
}
}
else
{
lean_dec_ref(v___y_2535_);
lean_dec_ref(v___y_2534_);
return v___x_2539_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCAlts___boxed(lean_object* v_x_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v_res_2613_; 
v_res_2613_ = l_Lean_Fmt_fmtVCAlts(v_x_2610_, v_a_2611_, v_a_2612_);
lean_dec_ref(v_a_2611_);
return v_res_2613_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1(){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2620_ = l_Lean_Fmt_fmtAttribute;
v___x_2621_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlts___closed__1));
v___x_2622_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___closed__1));
v___x_2623_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtVCAlts___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2620_, v___x_2621_, v___x_2622_, v___x_2623_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___boxed(lean_object* v_a_2626_){
_start:
{
lean_object* v_res_2627_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1();
v_res_2627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2627_, 0, _res.v0);
}
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGen(lean_object* v_x_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_){
_start:
{
lean_object* v___x_2649_; uint8_t v___x_2650_; 
v___x_2649_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGen___closed__1));
lean_inc(v_x_2646_);
v___x_2650_ = l_Lean_Syntax_isOfKind(v_x_2646_, v___x_2649_);
if (v___x_2650_ == 0)
{
lean_object* v___x_2651_; lean_object* v___x_2652_; 
lean_dec(v_x_2646_);
v___x_2651_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
lean_ctor_set(v___x_2652_, 1, v_a_2648_);
return v___x_2652_;
}
else
{
lean_object* v___x_2653_; lean_object* v_cfg_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; 
v___x_2653_ = lean_unsigned_to_nat(1u);
v_cfg_2654_ = l_Lean_Syntax_getArg(v_x_2646_, v___x_2653_);
v___x_2655_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGen___closed__3));
lean_inc(v_cfg_2654_);
v___x_2656_ = l_Lean_Syntax_isOfKind(v_cfg_2654_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2730_; lean_object* v___x_2731_; 
lean_dec(v_cfg_2654_);
lean_dec(v_x_2646_);
v___x_2730_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2730_);
lean_ctor_set(v___x_2731_, 1, v_a_2648_);
return v___x_2731_;
}
else
{
lean_object* v___x_2732_; lean_object* v_mvcgenTk_2733_; lean_object* v___y_2735_; lean_object* v___y_2736_; lean_object* v___y_2737_; lean_object* v___y_2738_; lean_object* v_vcAlts_x3f_2739_; lean_object* v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v_invariantAlts_x3f_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v_lbTk_x3f_2777_; lean_object* v_args_x3f_2778_; lean_object* v_rbTk_x3f_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___x_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2732_ = lean_unsigned_to_nat(0u);
v_mvcgenTk_2733_ = l_Lean_Syntax_getArg(v_x_2646_, v___x_2732_);
v___x_2795_ = lean_unsigned_to_nat(2u);
v___x_2796_ = l_Lean_Syntax_getArg(v_x_2646_, v___x_2795_);
v___x_2797_ = l_Lean_Syntax_isNone(v___x_2796_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; uint8_t v___x_2799_; 
v___x_2798_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_2796_);
v___x_2799_ = l_Lean_Syntax_matchesNull(v___x_2796_, v___x_2798_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
lean_dec(v___x_2796_);
lean_dec(v_mvcgenTk_2733_);
lean_dec(v_cfg_2654_);
lean_dec(v_x_2646_);
v___x_2800_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2801_, 0, v___x_2800_);
lean_ctor_set(v___x_2801_, 1, v_a_2648_);
return v___x_2801_;
}
else
{
lean_object* v_lbTk_x3f_2802_; lean_object* v___x_2803_; lean_object* v_rbTk_x3f_2804_; lean_object* v_args_x3f_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; 
v_lbTk_x3f_2802_ = l_Lean_Syntax_getArg(v___x_2796_, v___x_2732_);
v___x_2803_ = l_Lean_Syntax_getArg(v___x_2796_, v___x_2653_);
v_rbTk_x3f_2804_ = l_Lean_Syntax_getArg(v___x_2796_, v___x_2795_);
lean_dec(v___x_2796_);
v_args_x3f_2805_ = l_Lean_Syntax_getArgs(v___x_2803_);
lean_dec(v___x_2803_);
v___x_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2806_, 0, v_lbTk_x3f_2802_);
v___x_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2807_, 0, v_args_x3f_2805_);
v___x_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2808_, 0, v_rbTk_x3f_2804_);
v_lbTk_x3f_2777_ = v___x_2806_;
v_args_x3f_2778_ = v___x_2807_;
v_rbTk_x3f_2779_ = v___x_2808_;
v___y_2780_ = v_a_2647_;
v___y_2781_ = v_a_2648_;
goto v___jp_2776_;
}
}
else
{
lean_object* v___x_2809_; 
lean_dec(v___x_2796_);
v___x_2809_ = lean_box(0);
v_lbTk_x3f_2777_ = v___x_2809_;
v_args_x3f_2778_ = v___x_2809_;
v_rbTk_x3f_2779_ = v___x_2809_;
v___y_2780_ = v_a_2647_;
v___y_2781_ = v_a_2648_;
goto v___jp_2776_;
}
v___jp_2734_:
{
lean_object* v___x_2742_; 
v___x_2742_ = l_Lean_Fmt_fmtVCGenHead(v_mvcgenTk_2733_, v_cfg_2654_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2742_) == 0)
{
if (!lean_is_scalar(v___y_2737_))
{
lean_object* v_a_2746_; lean_object* v_a_2747_; lean_object* v_val_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2755_; 
v_a_2746_ = lean_ctor_get(v___x_2742_, 0);
lean_inc(v_a_2746_);
v_a_2747_ = lean_ctor_get(v___x_2742_, 1);
lean_inc(v_a_2747_);
lean_dec_ref_known(v___x_2742_, 2);
v_val_2748_ = lean_ctor_get(v___y_2737_, 0);
v_isSharedCheck_2755_ = !lean_is_exclusive(v___y_2737_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2750_ = v___y_2737_;
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_val_2748_);
lean_dec(v___y_2737_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2753_; 
if (v_isShared_2751_ == 0)
{
v___x_2753_ = v___x_2750_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v_val_2748_);
v___x_2753_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
v___y_2708_ = v___y_2735_;
v___y_2709_ = v_vcAlts_x3f_2739_;
v___y_2710_ = v___y_2736_;
v___y_2711_ = v___y_2740_;
v___y_2712_ = v_a_2746_;
v___y_2713_ = v___y_2738_;
v___y_2714_ = v_a_2747_;
v___y_2715_ = v___x_2753_;
goto v___jp_2707_;
}
}
}
else
{
lean_object* v_a_2743_; lean_object* v_a_2744_; lean_object* v___x_2745_; 
v_a_2743_ = lean_ctor_get(v___x_2742_, 0);
lean_inc(v_a_2743_);
v_a_2744_ = lean_ctor_get(v___x_2742_, 1);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2742_, 2);
v___x_2745_ = lean_box(0);
v___y_2708_ = v___y_2735_;
v___y_2709_ = v_vcAlts_x3f_2739_;
v___y_2710_ = v___y_2736_;
v___y_2711_ = v___y_2740_;
v___y_2712_ = v_a_2743_;
v___y_2713_ = v___y_2738_;
v___y_2714_ = v_a_2744_;
v___y_2715_ = v___x_2745_;
goto v___jp_2707_;
}
}
else
{
lean_dec(v_vcAlts_x3f_2739_);
lean_dec(v___y_2738_);
lean_dec(v___y_2737_);
lean_dec(v___y_2736_);
lean_dec(v___y_2735_);
return v___x_2742_;
}
}
v___jp_2756_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; uint8_t v___x_2765_; 
v___x_2763_ = lean_unsigned_to_nat(4u);
v___x_2764_ = l_Lean_Syntax_getArg(v_x_2646_, v___x_2763_);
lean_dec(v_x_2646_);
v___x_2765_ = l_Lean_Syntax_isNone(v___x_2764_);
if (v___x_2765_ == 0)
{
uint8_t v___x_2766_; 
lean_inc(v___x_2764_);
v___x_2766_ = l_Lean_Syntax_matchesNull(v___x_2764_, v___x_2653_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
lean_dec(v___x_2764_);
lean_dec(v_invariantAlts_x3f_2760_);
lean_dec(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v_mvcgenTk_2733_);
lean_dec(v_cfg_2654_);
v___x_2767_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___x_2767_);
lean_ctor_set(v___x_2768_, 1, v___y_2762_);
return v___x_2768_;
}
else
{
lean_object* v_vcAlts_x3f_2769_; lean_object* v___x_2770_; uint8_t v___x_2771_; 
v_vcAlts_x3f_2769_ = l_Lean_Syntax_getArg(v___x_2764_, v___x_2732_);
lean_dec(v___x_2764_);
v___x_2770_ = ((lean_object*)(l_Lean_Fmt_fmtVCAlts___closed__1));
lean_inc(v_vcAlts_x3f_2769_);
v___x_2771_ = l_Lean_Syntax_isOfKind(v_vcAlts_x3f_2769_, v___x_2770_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; lean_object* v___x_2773_; 
lean_dec(v_vcAlts_x3f_2769_);
lean_dec(v_invariantAlts_x3f_2760_);
lean_dec(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v_mvcgenTk_2733_);
lean_dec(v_cfg_2654_);
v___x_2772_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2772_);
lean_ctor_set(v___x_2773_, 1, v___y_2762_);
return v___x_2773_;
}
else
{
lean_object* v___x_2774_; 
v___x_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2774_, 0, v_vcAlts_x3f_2769_);
v___y_2735_ = v_invariantAlts_x3f_2760_;
v___y_2736_ = v___y_2757_;
v___y_2737_ = v___y_2758_;
v___y_2738_ = v___y_2759_;
v_vcAlts_x3f_2739_ = v___x_2774_;
v___y_2740_ = v___y_2761_;
v___y_2741_ = v___y_2762_;
goto v___jp_2734_;
}
}
}
else
{
lean_object* v___x_2775_; 
lean_dec(v___x_2764_);
v___x_2775_ = lean_box(0);
v___y_2735_ = v_invariantAlts_x3f_2760_;
v___y_2736_ = v___y_2757_;
v___y_2737_ = v___y_2758_;
v___y_2738_ = v___y_2759_;
v_vcAlts_x3f_2739_ = v___x_2775_;
v___y_2740_ = v___y_2761_;
v___y_2741_ = v___y_2762_;
goto v___jp_2734_;
}
}
v___jp_2776_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2782_ = lean_unsigned_to_nat(3u);
v___x_2783_ = l_Lean_Syntax_getArg(v_x_2646_, v___x_2782_);
v___x_2784_ = l_Lean_Syntax_isNone(v___x_2783_);
if (v___x_2784_ == 0)
{
uint8_t v___x_2785_; 
lean_inc(v___x_2783_);
v___x_2785_ = l_Lean_Syntax_matchesNull(v___x_2783_, v___x_2653_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
lean_dec(v___x_2783_);
lean_dec(v_rbTk_x3f_2779_);
lean_dec(v_args_x3f_2778_);
lean_dec(v_lbTk_x3f_2777_);
lean_dec(v_mvcgenTk_2733_);
lean_dec(v_cfg_2654_);
lean_dec(v_x_2646_);
v___x_2786_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
lean_ctor_set(v___x_2787_, 1, v___y_2781_);
return v___x_2787_;
}
else
{
lean_object* v_invariantAlts_x3f_2788_; lean_object* v___x_2789_; uint8_t v___x_2790_; 
v_invariantAlts_x3f_2788_ = l_Lean_Syntax_getArg(v___x_2783_, v___x_2732_);
lean_dec(v___x_2783_);
v___x_2789_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGen___closed__5));
lean_inc(v_invariantAlts_x3f_2788_);
v___x_2790_ = l_Lean_Syntax_isOfKind(v_invariantAlts_x3f_2788_, v___x_2789_);
if (v___x_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
lean_dec(v_invariantAlts_x3f_2788_);
lean_dec(v_rbTk_x3f_2779_);
lean_dec(v_args_x3f_2778_);
lean_dec(v_lbTk_x3f_2777_);
lean_dec(v_mvcgenTk_2733_);
lean_dec(v_cfg_2654_);
lean_dec(v_x_2646_);
v___x_2791_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2792_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2791_);
lean_ctor_set(v___x_2792_, 1, v___y_2781_);
return v___x_2792_;
}
else
{
lean_object* v___x_2793_; 
v___x_2793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2793_, 0, v_invariantAlts_x3f_2788_);
v___y_2757_ = v_rbTk_x3f_2779_;
v___y_2758_ = v_args_x3f_2778_;
v___y_2759_ = v_lbTk_x3f_2777_;
v_invariantAlts_x3f_2760_ = v___x_2793_;
v___y_2761_ = v___y_2780_;
v___y_2762_ = v___y_2781_;
goto v___jp_2756_;
}
}
}
else
{
lean_object* v___x_2794_; 
lean_dec(v___x_2783_);
v___x_2794_ = lean_box(0);
v___y_2757_ = v_rbTk_x3f_2779_;
v___y_2758_ = v_args_x3f_2778_;
v___y_2759_ = v_lbTk_x3f_2777_;
v_invariantAlts_x3f_2760_ = v___x_2794_;
v___y_2761_ = v___y_2780_;
v___y_2762_ = v___y_2781_;
goto v___jp_2756_;
}
}
}
v___jp_2657_:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Lean_Fmt_fmt_x3f(v___y_2663_, v___y_2659_, v___y_2662_);
if (lean_ptr_tag(v___x_2664_) == 0)
{
lean_object* v_a_2665_; lean_object* v_a_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2685_; 
v_a_2665_ = lean_ctor_get(v___x_2664_, 0);
v_a_2666_ = lean_ctor_get(v___x_2664_, 1);
v_isSharedCheck_2685_ = !lean_is_exclusive(v___x_2664_);
if (v_isSharedCheck_2685_ == 0)
{
v___x_2668_ = v___x_2664_;
v_isShared_2669_ = v_isSharedCheck_2685_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_a_2666_);
lean_inc(v_a_2665_);
lean_dec(v___x_2664_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2685_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
uint8_t v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2683_; 
v___x_2670_ = 0;
v___x_2671_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2671_, 0, v___y_2658_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*1, v___x_2670_);
v___x_2672_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2672_, 0, v_a_2665_);
lean_ctor_set_uint8(v___x_2672_, sizeof(void*)*1, v___x_2670_);
v___x_2673_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2673_, 0, v___y_2660_);
lean_ctor_set_uint8(v___x_2673_, sizeof(void*)*1, v___x_2656_);
v___x_2674_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2674_, 0, v___y_2661_);
lean_ctor_set_uint8(v___x_2674_, sizeof(void*)*1, v___x_2656_);
v___x_2675_ = lean_unsigned_to_nat(4u);
v___x_2676_ = lean_mk_empty_array_with_capacity(v___x_2675_);
v___x_2677_ = lean_array_push(v___x_2676_, v___x_2673_);
v___x_2678_ = lean_array_push(v___x_2677_, v___x_2674_);
v___x_2679_ = lean_array_push(v___x_2678_, v___x_2671_);
v___x_2680_ = lean_array_push(v___x_2679_, v___x_2672_);
v___x_2681_ = l_Lean_Fmt_Layouts_blocks(v___x_2680_, v___x_2656_);
lean_dec_ref(v___x_2680_);
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v___x_2681_);
v___x_2683_ = v___x_2668_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v___x_2681_);
lean_ctor_set(v_reuseFailAlloc_2684_, 1, v_a_2666_);
v___x_2683_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
return v___x_2683_;
}
}
}
else
{
lean_dec_ref(v___y_2661_);
lean_dec_ref(v___y_2660_);
lean_dec_ref(v___y_2658_);
return v___x_2664_;
}
}
v___jp_2686_:
{
lean_object* v___x_2693_; 
v___x_2693_ = l_Lean_Fmt_fmt_x3f(v___y_2692_, v___y_2688_, v___y_2691_);
if (lean_ptr_tag(v___x_2693_) == 0)
{
if (!lean_is_scalar(v___y_2687_))
{
lean_object* v_a_2697_; lean_object* v_a_2698_; lean_object* v_val_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2706_; 
v_a_2697_ = lean_ctor_get(v___x_2693_, 0);
lean_inc(v_a_2697_);
v_a_2698_ = lean_ctor_get(v___x_2693_, 1);
lean_inc(v_a_2698_);
lean_dec_ref_known(v___x_2693_, 2);
v_val_2699_ = lean_ctor_get(v___y_2687_, 0);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___y_2687_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2701_ = v___y_2687_;
v_isShared_2702_ = v_isSharedCheck_2706_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_val_2699_);
lean_dec(v___y_2687_);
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
v_reuseFailAlloc_2705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v_val_2699_);
v___x_2704_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
v___y_2658_ = v_a_2697_;
v___y_2659_ = v___y_2688_;
v___y_2660_ = v___y_2689_;
v___y_2661_ = v___y_2690_;
v___y_2662_ = v_a_2698_;
v___y_2663_ = v___x_2704_;
goto v___jp_2657_;
}
}
}
else
{
lean_object* v_a_2694_; lean_object* v_a_2695_; lean_object* v___x_2696_; 
v_a_2694_ = lean_ctor_get(v___x_2693_, 0);
lean_inc(v_a_2694_);
v_a_2695_ = lean_ctor_get(v___x_2693_, 1);
lean_inc(v_a_2695_);
lean_dec_ref_known(v___x_2693_, 2);
v___x_2696_ = lean_box(0);
v___y_2658_ = v_a_2694_;
v___y_2659_ = v___y_2688_;
v___y_2660_ = v___y_2689_;
v___y_2661_ = v___y_2690_;
v___y_2662_ = v_a_2695_;
v___y_2663_ = v___x_2696_;
goto v___jp_2657_;
}
}
else
{
lean_dec_ref(v___y_2690_);
lean_dec_ref(v___y_2689_);
lean_dec(v___y_2687_);
return v___x_2693_;
}
}
v___jp_2707_:
{
lean_object* v___x_2716_; 
v___x_2716_ = l_Lean_Fmt_fmtVCGenSimpArgs(v___y_2713_, v___y_2715_, v___y_2710_, v___y_2711_, v___y_2714_);
if (lean_ptr_tag(v___x_2716_) == 0)
{
if (!lean_is_scalar(v___y_2708_))
{
lean_object* v_a_2720_; lean_object* v_a_2721_; lean_object* v_val_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2729_; 
v_a_2720_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2720_);
v_a_2721_ = lean_ctor_get(v___x_2716_, 1);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2716_, 2);
v_val_2722_ = lean_ctor_get(v___y_2708_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___y_2708_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2724_ = v___y_2708_;
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_val_2722_);
lean_dec(v___y_2708_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2727_; 
if (v_isShared_2725_ == 0)
{
v___x_2727_ = v___x_2724_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_val_2722_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
v___y_2687_ = v___y_2709_;
v___y_2688_ = v___y_2711_;
v___y_2689_ = v___y_2712_;
v___y_2690_ = v_a_2720_;
v___y_2691_ = v_a_2721_;
v___y_2692_ = v___x_2727_;
goto v___jp_2686_;
}
}
}
else
{
lean_object* v_a_2717_; lean_object* v_a_2718_; lean_object* v___x_2719_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2717_);
v_a_2718_ = lean_ctor_get(v___x_2716_, 1);
lean_inc(v_a_2718_);
lean_dec_ref_known(v___x_2716_, 2);
v___x_2719_ = lean_box(0);
v___y_2687_ = v___y_2709_;
v___y_2688_ = v___y_2711_;
v___y_2689_ = v___y_2712_;
v___y_2690_ = v_a_2717_;
v___y_2691_ = v_a_2718_;
v___y_2692_ = v___x_2719_;
goto v___jp_2686_;
}
}
else
{
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
return v___x_2716_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGen___boxed(lean_object* v_x_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_){
_start:
{
lean_object* v_res_2813_; 
v_res_2813_ = l_Lean_Fmt_fmtMVCGen(v_x_2810_, v_a_2811_, v_a_2812_);
lean_dec_ref(v_a_2811_);
return v_res_2813_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1(){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; 
v___x_2820_ = l_Lean_Fmt_fmtAttribute;
v___x_2821_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGen___closed__1));
v___x_2822_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___closed__1));
v___x_2823_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMVCGen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2820_, v___x_2821_, v___x_2822_, v___x_2823_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___boxed(lean_object* v_a_2826_){
_start:
{
lean_object* v_res_2827_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1();
v_res_2827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2827_, 0, _res.v0);
}
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGenHint(lean_object* v_x_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_){
_start:
{
lean_object* v___x_2837_; uint8_t v___x_2838_; 
v___x_2837_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGenHint___closed__1));
lean_inc(v_x_2834_);
v___x_2838_ = l_Lean_Syntax_isOfKind(v_x_2834_, v___x_2837_);
if (v___x_2838_ == 0)
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
lean_dec(v_x_2834_);
v___x_2839_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
lean_ctor_set(v___x_2840_, 1, v_a_2836_);
return v___x_2840_;
}
else
{
lean_object* v___x_2841_; lean_object* v_cfg_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; 
v___x_2841_ = lean_unsigned_to_nat(1u);
v_cfg_2842_ = l_Lean_Syntax_getArg(v_x_2834_, v___x_2841_);
v___x_2843_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGen___closed__3));
lean_inc(v_cfg_2842_);
v___x_2844_ = l_Lean_Syntax_isOfKind(v_cfg_2842_, v___x_2843_);
if (v___x_2844_ == 0)
{
lean_object* v___x_2869_; lean_object* v___x_2870_; 
lean_dec(v_cfg_2842_);
lean_dec(v_x_2834_);
v___x_2869_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2869_);
lean_ctor_set(v___x_2870_, 1, v_a_2836_);
return v___x_2870_;
}
else
{
lean_object* v___x_2871_; lean_object* v_mvcgenTk_2872_; lean_object* v_lbTk_x3f_2874_; lean_object* v_args_x3f_2875_; lean_object* v_rbTk_x3f_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v___x_2895_; 
v___x_2871_ = lean_unsigned_to_nat(0u);
v_mvcgenTk_2872_ = l_Lean_Syntax_getArg(v_x_2834_, v___x_2871_);
v___x_2893_ = lean_unsigned_to_nat(2u);
v___x_2894_ = l_Lean_Syntax_getArg(v_x_2834_, v___x_2893_);
lean_dec(v_x_2834_);
v___x_2895_ = l_Lean_Syntax_isNone(v___x_2894_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; uint8_t v___x_2897_; 
v___x_2896_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_2894_);
v___x_2897_ = l_Lean_Syntax_matchesNull(v___x_2894_, v___x_2896_);
if (v___x_2897_ == 0)
{
lean_object* v___x_2898_; lean_object* v___x_2899_; 
lean_dec(v___x_2894_);
lean_dec(v_mvcgenTk_2872_);
lean_dec(v_cfg_2842_);
v___x_2898_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2898_);
lean_ctor_set(v___x_2899_, 1, v_a_2836_);
return v___x_2899_;
}
else
{
lean_object* v_lbTk_x3f_2900_; lean_object* v___x_2901_; lean_object* v_rbTk_x3f_2902_; lean_object* v_args_x3f_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; 
v_lbTk_x3f_2900_ = l_Lean_Syntax_getArg(v___x_2894_, v___x_2871_);
v___x_2901_ = l_Lean_Syntax_getArg(v___x_2894_, v___x_2841_);
v_rbTk_x3f_2902_ = l_Lean_Syntax_getArg(v___x_2894_, v___x_2893_);
lean_dec(v___x_2894_);
v_args_x3f_2903_ = l_Lean_Syntax_getArgs(v___x_2901_);
lean_dec(v___x_2901_);
v___x_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2904_, 0, v_lbTk_x3f_2900_);
v___x_2905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2905_, 0, v_args_x3f_2903_);
v___x_2906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2906_, 0, v_rbTk_x3f_2902_);
v_lbTk_x3f_2874_ = v___x_2904_;
v_args_x3f_2875_ = v___x_2905_;
v_rbTk_x3f_2876_ = v___x_2906_;
v___y_2877_ = v_a_2835_;
v___y_2878_ = v_a_2836_;
goto v___jp_2873_;
}
}
else
{
lean_object* v___x_2907_; 
lean_dec(v___x_2894_);
v___x_2907_ = lean_box(0);
v_lbTk_x3f_2874_ = v___x_2907_;
v_args_x3f_2875_ = v___x_2907_;
v_rbTk_x3f_2876_ = v___x_2907_;
v___y_2877_ = v_a_2835_;
v___y_2878_ = v_a_2836_;
goto v___jp_2873_;
}
v___jp_2873_:
{
lean_object* v___x_2879_; 
v___x_2879_ = l_Lean_Fmt_fmtVCGenHead(v_mvcgenTk_2872_, v_cfg_2842_, v___y_2877_, v___y_2878_);
if (lean_ptr_tag(v___x_2879_) == 0)
{
if (!lean_is_scalar(v_args_x3f_2875_))
{
lean_object* v_a_2883_; lean_object* v_a_2884_; lean_object* v_val_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2892_; 
v_a_2883_ = lean_ctor_get(v___x_2879_, 0);
lean_inc(v_a_2883_);
v_a_2884_ = lean_ctor_get(v___x_2879_, 1);
lean_inc(v_a_2884_);
lean_dec_ref_known(v___x_2879_, 2);
v_val_2885_ = lean_ctor_get(v_args_x3f_2875_, 0);
v_isSharedCheck_2892_ = !lean_is_exclusive(v_args_x3f_2875_);
if (v_isSharedCheck_2892_ == 0)
{
v___x_2887_ = v_args_x3f_2875_;
v_isShared_2888_ = v_isSharedCheck_2892_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_val_2885_);
lean_dec(v_args_x3f_2875_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2892_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2890_; 
if (v_isShared_2888_ == 0)
{
v___x_2890_ = v___x_2887_;
goto v_reusejp_2889_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v_val_2885_);
v___x_2890_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2889_;
}
v_reusejp_2889_:
{
v___y_2846_ = v_rbTk_x3f_2876_;
v___y_2847_ = v_a_2884_;
v___y_2848_ = v___y_2877_;
v___y_2849_ = v_a_2883_;
v___y_2850_ = v_lbTk_x3f_2874_;
v___y_2851_ = v___x_2890_;
goto v___jp_2845_;
}
}
}
else
{
lean_object* v_a_2880_; lean_object* v_a_2881_; lean_object* v___x_2882_; 
v_a_2880_ = lean_ctor_get(v___x_2879_, 0);
lean_inc(v_a_2880_);
v_a_2881_ = lean_ctor_get(v___x_2879_, 1);
lean_inc(v_a_2881_);
lean_dec_ref_known(v___x_2879_, 2);
v___x_2882_ = lean_box(0);
v___y_2846_ = v_rbTk_x3f_2876_;
v___y_2847_ = v_a_2881_;
v___y_2848_ = v___y_2877_;
v___y_2849_ = v_a_2880_;
v___y_2850_ = v_lbTk_x3f_2874_;
v___y_2851_ = v___x_2882_;
goto v___jp_2845_;
}
}
else
{
lean_dec(v_rbTk_x3f_2876_);
lean_dec(v_args_x3f_2875_);
lean_dec(v_lbTk_x3f_2874_);
return v___x_2879_;
}
}
}
v___jp_2845_:
{
lean_object* v___x_2852_; 
v___x_2852_ = l_Lean_Fmt_fmtVCGenSimpArgs(v___y_2850_, v___y_2851_, v___y_2846_, v___y_2848_, v___y_2847_);
if (lean_ptr_tag(v___x_2852_) == 0)
{
lean_object* v_a_2853_; lean_object* v_a_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2868_; 
v_a_2853_ = lean_ctor_get(v___x_2852_, 0);
v_a_2854_ = lean_ctor_get(v___x_2852_, 1);
v_isSharedCheck_2868_ = !lean_is_exclusive(v___x_2852_);
if (v_isSharedCheck_2868_ == 0)
{
v___x_2856_ = v___x_2852_;
v_isShared_2857_ = v_isSharedCheck_2868_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_a_2854_);
lean_inc(v_a_2853_);
lean_dec(v___x_2852_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2868_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2866_; 
v___x_2858_ = lean_unsigned_to_nat(2u);
v___x_2859_ = lean_mk_empty_array_with_capacity(v___x_2858_);
v___x_2860_ = lean_array_push(v___x_2859_, v___y_2849_);
v___x_2861_ = lean_array_push(v___x_2860_, v_a_2853_);
v___x_2862_ = 0;
v___x_2863_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2863_, 0, v___x_2844_);
lean_ctor_set_uint8(v___x_2863_, 1, v___x_2862_);
lean_ctor_set_uint8(v___x_2863_, 2, v___x_2862_);
lean_ctor_set_uint8(v___x_2863_, 3, v___x_2862_);
v___x_2864_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2861_, v___x_2863_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 0, v___x_2864_);
v___x_2866_ = v___x_2856_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_a_2854_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
}
else
{
lean_dec_ref(v___y_2849_);
return v___x_2852_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMVCGenHint___boxed(lean_object* v_x_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_){
_start:
{
lean_object* v_res_2911_; 
v_res_2911_ = l_Lean_Fmt_fmtMVCGenHint(v_x_2908_, v_a_2909_, v_a_2910_);
lean_dec_ref(v_a_2909_);
return v_res_2911_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1(){
_start:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2918_ = l_Lean_Fmt_fmtAttribute;
v___x_2919_ = ((lean_object*)(l_Lean_Fmt_fmtMVCGenHint___closed__1));
v___x_2920_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___closed__1));
v___x_2921_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMVCGenHint___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2918_, v___x_2919_, v___x_2920_, v___x_2921_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___boxed(lean_object* v_a_2924_){
_start:
{
lean_object* v_res_2925_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1();
v_res_2925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2925_, 0, _res.v0);
}
return v_res_2925_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(uint8_t builtin) {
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
res = runtime_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMClear___regBuiltin_Lean_Fmt_fmtMClear__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExact___regBuiltin_Lean_Fmt_fmtMExact__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMPure___regBuiltin_Lean_Fmt_fmtMPure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRenameI___regBuiltin_Lean_Fmt_fmtMRenameI__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecialize___regBuiltin_Lean_Fmt_fmtMSpecialize__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecializePure___regBuiltin_Lean_Fmt_fmtMSpecializePure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefine___regBuiltin_Lean_Fmt_fmtMRefine__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntro___regBuiltin_Lean_Fmt_fmtMIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevert___regBuiltin_Lean_Fmt_fmtMRevert__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoBind___regBuiltin_Lean_Fmt_fmtMSpecNoBind__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpecNoSimp___regBuiltin_Lean_Fmt_fmtMSpecNoSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMSpec___regBuiltin_Lean_Fmt_fmtMSpec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMExists___regBuiltin_Lean_Fmt_fmtMExists__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMDup___regBuiltin_Lean_Fmt_fmtMDup__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMHave___regBuiltin_Lean_Fmt_fmtMHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMReplace___regBuiltin_Lean_Fmt_fmtMReplace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatAlts___regBuiltin_Lean_Fmt_fmtMCasesPatAlts__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatOne___regBuiltin_Lean_Fmt_fmtMCasesPatOne__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatClear___regBuiltin_Lean_Fmt_fmtMCasesPatClear__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatTuple___regBuiltin_Lean_Fmt_fmtMCasesPatTuple__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatParen___regBuiltin_Lean_Fmt_fmtMCasesPatParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPure___regBuiltin_Lean_Fmt_fmtMCasesPatPure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStateful___regBuiltin_Lean_Fmt_fmtMCasesPatStateful__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatPureAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatPureAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCasesPatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMCasesPatStatefulAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMCases___regBuiltin_Lean_Fmt_fmtMCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatOne___regBuiltin_Lean_Fmt_fmtMRefinePatOne__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatTuple___regBuiltin_Lean_Fmt_fmtMRefinePatTuple__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatParen___regBuiltin_Lean_Fmt_fmtMRefinePatParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPure___regBuiltin_Lean_Fmt_fmtMRefinePatPure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStateful___regBuiltin_Lean_Fmt_fmtMRefinePatStateful__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatHole___regBuiltin_Lean_Fmt_fmtMRefinePatHole__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatPureAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatPureAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRefinePatStatefulAbbrev___regBuiltin_Lean_Fmt_fmtMRefinePatStatefulAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatCases___regBuiltin_Lean_Fmt_fmtMIntroPatCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMIntroPatForall___regBuiltin_Lean_Fmt_fmtMIntroPatForall__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatOne___regBuiltin_Lean_Fmt_fmtMRevertPatOne__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMRevertPatForall___regBuiltin_Lean_Fmt_fmtMRevertPatForall__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtVCAlts___regBuiltin_Lean_Fmt_fmtVCAlts__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGen___regBuiltin_Lean_Fmt_fmtMVCGen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax_0__Lean_Fmt_fmtMVCGenHint___regBuiltin_Lean_Fmt_fmtMVCGenHint__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Std_Tactic_Do_Syntax(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Std_Tactic_Do_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Std_WP_Tactic(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Std_Tactic_Do_Syntax(builtin);
}
#ifdef __cplusplus
}
#endif
