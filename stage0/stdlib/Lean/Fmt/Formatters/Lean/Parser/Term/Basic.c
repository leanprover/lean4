// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Term.Basic
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.FmtM.CommonFormatters meta import Lean.Parser.Term.Basic import Init.Data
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
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_identComponents_x3f(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_break;
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepBefore(lean_object*, lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtLocalSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedTaggedDoc_default;
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_propagateMetaData(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_failure;
lean_object* l_Lean_Fmt_TaggedDoc_addMetaData___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHole(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHole___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fmtHole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__7 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(246, 191, 29, 183, 12, 58, 16, 24)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSyntheticHole___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "syntheticHole"};
static const lean_object* l_Lean_Fmt_fmtSyntheticHole___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtSyntheticHole___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__0_value),LEAN_SCALAR_PTR_LITERAL(218, 189, 67, 60, 211, 196, 112, 165)}};
static const lean_object* l_Lean_Fmt_fmtSyntheticHole___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSyntheticHole___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntheticHole(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntheticHole___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtSyntheticHole"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 103, 8, 58, 118, 45, 197, 36)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtOmission(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtOmission___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "omission"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 154, 52, 140, 5, 177, 16, 6)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtOmission"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(211, 210, 31, 8, 229, 167, 237, 121)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExplicitBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "explicitBinder"};
static const lean_object* l_Lean_Fmt_fmtExplicitBinder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtExplicitBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 119, 193, 23, 170, 93, 183, 238)}};
static const lean_object* l_Lean_Fmt_fmtExplicitBinder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtExplicitBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtExplicitBinder___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtExplicitBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtExplicitBinder___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtExplicitBinder___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExplicitBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExplicitBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtExplicitBinder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 205, 34, 192, 92, 189, 176, 204)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtImplicitBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "implicitBinder"};
static const lean_object* l_Lean_Fmt_fmtImplicitBinder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtImplicitBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 181, 62, 102, 86, 14, 161, 96)}};
static const lean_object* l_Lean_Fmt_fmtImplicitBinder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtImplicitBinder___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtImplicitBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtImplicitBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtImplicitBinder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 68, 146, 31, 48, 227, 80, 239)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "strictImplicitBinder"};
static const lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 223, 215, 186, 222, 17, 242, 189)}};
static const lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtStrictImplicitBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtStrictImplicitBinder___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStrictImplicitBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtStrictImplicitBinder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 19, 194, 41, 149, 212, 248, 167)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInstBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instBinder"};
static const lean_object* l_Lean_Fmt_fmtInstBinder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtInstBinder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 219, 89, 171, 221, 95, 22, 227)}};
static const lean_object* l_Lean_Fmt_fmtInstBinder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtInstBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtInstBinder___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtInstBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtInstBinder___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstBinder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstBinder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtInstBinder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 197, 149, 13, 120, 112, 212, 163)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtStructInstArrayRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structInstArrayRef"};
static const lean_object* l_Lean_Fmt_fmtStructInstArrayRef___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 97, 16, 232, 167, 67, 90, 227)}};
static const lean_object* l_Lean_Fmt_fmtStructInstArrayRef___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstArrayRef(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstArrayRef___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtStructInstArrayRef"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 40, 38, 118, 96, 9, 61, 253)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_structInstLValKinds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fieldIdx"};
static const lean_object* l_Lean_Fmt_structInstLValKinds___closed__0 = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_structInstLValKinds___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 141, 165, 29, 238, 211, 61, 163)}};
static const lean_object* l_Lean_Fmt_structInstLValKinds___closed__1 = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_structInstLValKinds___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstArrayRef___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_structInstLValKinds___closed__2 = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_structInstLValKinds___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__1_value),((lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__2_value)}};
static const lean_object* l_Lean_Fmt_structInstLValKinds___closed__3 = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_structInstLValKinds___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInstBinder___closed__3_value),((lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__3_value)}};
static const lean_object* l_Lean_Fmt_structInstLValKinds___closed__4 = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_structInstLValKinds = (const lean_object*)&l_Lean_Fmt_structInstLValKinds___closed__4_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValIdent(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_splitStructInstLValRhs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_splitStructInstLValRhs___closed__0 = (const lean_object*)&l_Lean_Fmt_splitStructInstLValRhs___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValRhs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValRhs___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_fmtStructInstLVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtStructInstLVal___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStructInstLVal___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstLVal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstLVal___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "structInstLVal"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 133, 6, 147, 6, 183, 100, 198)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtStructInstLVal"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(254, 229, 233, 175, 84, 215, 254, 209)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_convertStructInstFieldBinders(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0 = (const lean_object*)&l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default = (const lean_object*)&l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl = (const lean_object*)&l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0_value;
static const lean_string_object l_Lean_Fmt_instImpl___closed__0_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "StructInstFieldDecl"};
static const lean_object* l_Lean_Fmt_instImpl___closed__0_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_instImpl___closed__0_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value;
static const lean_ctor_object l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value_aux_1),((lean_object*)&l_Lean_Fmt_instImpl___closed__0_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value),LEAN_SCALAR_PTR_LITERAL(105, 59, 58, 188, 119, 130, 141, 175)}};
static const lean_object* l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instImpl_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instTypeNameStructInstFieldDecl = (const lean_object*)&l_Lean_Fmt_instImpl___closed__1_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15__value;
LEAN_EXPORT lean_object* l_Lean_Fmt_mkStructInstFieldDecl___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_mkStructInstFieldDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_mkStructInstFieldDecl___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_mkStructInstFieldDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_mkStructInstFieldDecl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_mkStructInstFieldDecl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getStructInstFieldDecl_x3f(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtStructInstField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "structInstField"};
static const lean_object* l_Lean_Fmt_fmtStructInstField___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 77, 20, 88, 28, 210, 230, 84)}};
static const lean_object* l_Lean_Fmt_fmtStructInstField___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtStructInstField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lean_Fmt_fmtStructInstField___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtStructInstField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_Lean_Fmt_fmtStructInstField___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtStructInstField___closed__3_value;
static lean_once_cell_t l_Lean_Fmt_fmtStructInstField___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtStructInstField___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstField___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtStructInstField"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 20, 234, 28, 147, 18, 51, 26)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtTacticSeq1Indented___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq1Indented(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtTacticSeq1Indented"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 122, 210, 101, 43, 32, 77, 197)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticSeqBracketed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeqBracketed"};
static const lean_object* l_Lean_Fmt_fmtTacticSeqBracketed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 80, 121, 250, 245, 54, 71, 145)}};
static const lean_object* l_Lean_Fmt_fmtTacticSeqBracketed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeqBracketed___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeqBracketed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeqBracketed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtTacticSeqBracketed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 254, 246, 119, 214, 151, 212, 47)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtTacticSeq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtTacticSeq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticSeq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtTacticSeq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 4, 37, 161, 220, 49, 233, 28)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHole(lean_object* v_a_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Lean_Fmt_fmtAtomic(v_a_1_, v_a_2_, v_a_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtHole___boxed(lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_Lean_Fmt_fmtHole(v_a_5_, v_a_6_, v_a_7_);
lean_dec_ref(v_a_6_);
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1(){
_start:
{
lean_object* v___f_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___f_26_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__0));
v___x_27_ = l_Lean_Fmt_fmtAttribute;
v___x_28_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__5));
v___x_29_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__8));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_27_, v___x_28_, v___x_29_, v___f_26_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___boxed(lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1();
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntheticHole(lean_object* v_x_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_43_ = ((lean_object*)(l_Lean_Fmt_fmtSyntheticHole___closed__1));
lean_inc(v_x_40_);
v___x_44_ = l_Lean_Syntax_isOfKind(v_x_40_, v___x_43_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; lean_object* v___x_46_; 
lean_dec(v_x_40_);
v___x_45_ = l_Lean_Fmt_Error_partialFormatter;
v___x_46_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
lean_ctor_set(v___x_46_, 1, v_a_42_);
return v___x_46_;
}
else
{
lean_object* v___x_47_; lean_object* v_questionTk_48_; lean_object* v___x_49_; 
v___x_47_ = lean_unsigned_to_nat(0u);
v_questionTk_48_ = l_Lean_Syntax_getArg(v_x_40_, v___x_47_);
v___x_49_ = l_Lean_Fmt_fmt(v_questionTk_48_, v_a_41_, v_a_42_);
if (lean_ptr_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v_a_51_; lean_object* v___x_52_; lean_object* v_holeTk_53_; lean_object* v___x_54_; 
v_a_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_50_);
v_a_51_ = lean_ctor_get(v___x_49_, 1);
lean_inc(v_a_51_);
lean_dec_ref_known(v___x_49_, 2);
v___x_52_ = lean_unsigned_to_nat(1u);
v_holeTk_53_ = l_Lean_Syntax_getArg(v_x_40_, v___x_52_);
lean_dec(v_x_40_);
v___x_54_ = l_Lean_Fmt_fmt(v_holeTk_53_, v_a_41_, v_a_51_);
if (lean_ptr_tag(v___x_54_) == 0)
{
lean_object* v_a_55_; lean_object* v_a_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_68_; 
v_a_55_ = lean_ctor_get(v___x_54_, 0);
v_a_56_ = lean_ctor_get(v___x_54_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v___x_54_);
if (v_isSharedCheck_68_ == 0)
{
v___x_58_ = v___x_54_;
v_isShared_59_ = v_isSharedCheck_68_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_a_56_);
lean_inc(v_a_55_);
lean_dec(v___x_54_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_68_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_60_ = lean_unsigned_to_nat(2u);
v___x_61_ = lean_mk_empty_array_with_capacity(v___x_60_);
v___x_62_ = lean_array_push(v___x_61_, v_a_50_);
v___x_63_ = lean_array_push(v___x_62_, v_a_55_);
v___x_64_ = l_Lean_Fmt_Layouts_atomic(v___x_63_);
lean_dec_ref(v___x_63_);
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_64_);
v___x_66_ = v___x_58_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_64_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v_a_56_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
else
{
lean_dec(v_a_50_);
return v___x_54_;
}
}
else
{
lean_dec(v_x_40_);
return v___x_49_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSyntheticHole___boxed(lean_object* v_x_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_Fmt_fmtSyntheticHole(v_x_69_, v_a_70_, v_a_71_);
lean_dec_ref(v_a_70_);
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1(){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_79_ = l_Lean_Fmt_fmtAttribute;
v___x_80_ = ((lean_object*)(l_Lean_Fmt_fmtSyntheticHole___closed__1));
v___x_81_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___closed__1));
v___x_82_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSyntheticHole___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_79_, v___x_80_, v___x_81_, v___x_82_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___boxed(lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1();
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtOmission(lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_Fmt_fmtAtomic(v_a_87_, v_a_88_, v_a_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtOmission___boxed(lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_Fmt_fmtOmission(v_a_91_, v_a_92_, v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1(){
_start:
{
lean_object* v___f_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___f_107_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___closed__0));
v___x_108_ = l_Lean_Fmt_fmtAttribute;
v___x_109_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__1));
v___x_110_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_108_, v___x_109_, v___x_110_, v___f_107_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___boxed(lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1();
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExplicitBinder(lean_object* v_x_125_, lean_object* v_a_126_, lean_object* v_a_127_){
_start:
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__1));
lean_inc(v_x_125_);
v___x_129_ = l_Lean_Syntax_isOfKind(v_x_125_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; 
lean_dec(v_x_125_);
v___x_130_ = l_Lean_Fmt_Error_partialFormatter;
v___x_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v_a_127_);
return v___x_131_;
}
else
{
lean_object* v___x_132_; lean_object* v_lbTk_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v_tacticOrDefault_x3f_139_; lean_object* v___y_140_; lean_object* v___y_141_; lean_object* v_typeAscriptionTk_x3f_152_; lean_object* v_type_x3f_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_132_ = lean_unsigned_to_nat(0u);
v_lbTk_133_ = l_Lean_Syntax_getArg(v_x_125_, v___x_132_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = l_Lean_Syntax_getArg(v_x_125_, v___x_134_);
v___x_165_ = lean_unsigned_to_nat(2u);
v___x_166_ = l_Lean_Syntax_getArg(v_x_125_, v___x_165_);
v___x_167_ = l_Lean_Syntax_isNone(v___x_166_);
if (v___x_167_ == 0)
{
uint8_t v___x_168_; 
lean_inc(v___x_166_);
v___x_168_ = l_Lean_Syntax_matchesNull(v___x_166_, v___x_165_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; lean_object* v___x_170_; 
lean_dec(v___x_166_);
lean_dec(v___x_135_);
lean_dec(v_lbTk_133_);
lean_dec(v_x_125_);
v___x_169_ = l_Lean_Fmt_Error_partialFormatter;
v___x_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_169_);
lean_ctor_set(v___x_170_, 1, v_a_127_);
return v___x_170_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_171_; lean_object* v_type_x3f_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v_typeAscriptionTk_x3f_171_ = l_Lean_Syntax_getArg(v___x_166_, v___x_132_);
v_type_x3f_172_ = l_Lean_Syntax_getArg(v___x_166_, v___x_134_);
lean_dec(v___x_166_);
v___x_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_173_, 0, v_typeAscriptionTk_x3f_171_);
v___x_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_174_, 0, v_type_x3f_172_);
v_typeAscriptionTk_x3f_152_ = v___x_173_;
v_type_x3f_153_ = v___x_174_;
v___y_154_ = v_a_126_;
v___y_155_ = v_a_127_;
goto v___jp_151_;
}
}
else
{
lean_object* v___x_175_; 
lean_dec(v___x_166_);
v___x_175_ = lean_box(0);
v_typeAscriptionTk_x3f_152_ = v___x_175_;
v_type_x3f_153_ = v___x_175_;
v___y_154_ = v_a_126_;
v___y_155_ = v_a_127_;
goto v___jp_151_;
}
v___jp_136_:
{
lean_object* v___x_142_; lean_object* v_rbTk_143_; lean_object* v_ids_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_142_ = lean_unsigned_to_nat(4u);
v_rbTk_143_ = l_Lean_Syntax_getArg(v_x_125_, v___x_142_);
lean_dec(v_x_125_);
v_ids_144_ = l_Lean_Syntax_getArgs(v___x_135_);
lean_dec(v___x_135_);
v___x_145_ = lean_mk_empty_array_with_capacity(v___x_134_);
lean_inc_ref(v___x_145_);
v___x_146_ = lean_array_push(v___x_145_, v_lbTk_133_);
v___x_147_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_148_ = lean_array_push(v___x_145_, v_rbTk_143_);
v___x_149_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__3));
v___x_150_ = l_Lean_Fmt_fmtBinder(v___x_146_, v_ids_144_, v___x_147_, v___y_138_, v___y_137_, v_tacticOrDefault_x3f_139_, v___x_148_, v___x_149_, v___y_140_, v___y_141_);
return v___x_150_;
}
v___jp_151_:
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_156_ = lean_unsigned_to_nat(3u);
v___x_157_ = l_Lean_Syntax_getArg(v_x_125_, v___x_156_);
v___x_158_ = l_Lean_Syntax_isNone(v___x_157_);
if (v___x_158_ == 0)
{
uint8_t v___x_159_; 
lean_inc(v___x_157_);
v___x_159_ = l_Lean_Syntax_matchesNull(v___x_157_, v___x_134_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; lean_object* v___x_161_; 
lean_dec(v___x_157_);
lean_dec(v_type_x3f_153_);
lean_dec(v_typeAscriptionTk_x3f_152_);
lean_dec(v___x_135_);
lean_dec(v_lbTk_133_);
lean_dec(v_x_125_);
v___x_160_ = l_Lean_Fmt_Error_partialFormatter;
v___x_161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
lean_ctor_set(v___x_161_, 1, v___y_155_);
return v___x_161_;
}
else
{
lean_object* v_tacticOrDefault_x3f_162_; lean_object* v___x_163_; 
v_tacticOrDefault_x3f_162_ = l_Lean_Syntax_getArg(v___x_157_, v___x_132_);
lean_dec(v___x_157_);
v___x_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_163_, 0, v_tacticOrDefault_x3f_162_);
v___y_137_ = v_type_x3f_153_;
v___y_138_ = v_typeAscriptionTk_x3f_152_;
v_tacticOrDefault_x3f_139_ = v___x_163_;
v___y_140_ = v___y_154_;
v___y_141_ = v___y_155_;
goto v___jp_136_;
}
}
else
{
lean_object* v___x_164_; 
lean_dec(v___x_157_);
v___x_164_ = lean_box(0);
v___y_137_ = v_type_x3f_153_;
v___y_138_ = v_typeAscriptionTk_x3f_152_;
v_tacticOrDefault_x3f_139_ = v___x_164_;
v___y_140_ = v___y_154_;
v___y_141_ = v___y_155_;
goto v___jp_136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExplicitBinder___boxed(lean_object* v_x_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Lean_Fmt_fmtExplicitBinder(v_x_176_, v_a_177_, v_a_178_);
lean_dec_ref(v_a_177_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1(){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_186_ = l_Lean_Fmt_fmtAttribute;
v___x_187_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__1));
v___x_188_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___closed__1));
v___x_189_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExplicitBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_186_, v___x_187_, v___x_188_, v___x_189_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___boxed(lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1();
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtImplicitBinder(lean_object* v_x_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = ((lean_object*)(l_Lean_Fmt_fmtImplicitBinder___closed__1));
lean_inc(v_x_200_);
v___x_204_ = l_Lean_Syntax_isOfKind(v_x_200_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec(v_x_200_);
v___x_205_ = l_Lean_Fmt_Error_partialFormatter;
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v_a_202_);
return v___x_206_;
}
else
{
lean_object* v___x_207_; lean_object* v_lbTk_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v_typeAscriptionTk_x3f_212_; lean_object* v_type_x3f_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_207_ = lean_unsigned_to_nat(0u);
v_lbTk_208_ = l_Lean_Syntax_getArg(v_x_200_, v___x_207_);
v___x_209_ = lean_unsigned_to_nat(1u);
v___x_210_ = l_Lean_Syntax_getArg(v_x_200_, v___x_209_);
v___x_226_ = lean_unsigned_to_nat(2u);
v___x_227_ = l_Lean_Syntax_getArg(v_x_200_, v___x_226_);
v___x_228_ = l_Lean_Syntax_isNone(v___x_227_);
if (v___x_228_ == 0)
{
uint8_t v___x_229_; 
lean_inc(v___x_227_);
v___x_229_ = l_Lean_Syntax_matchesNull(v___x_227_, v___x_226_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; lean_object* v___x_231_; 
lean_dec(v___x_227_);
lean_dec(v___x_210_);
lean_dec(v_lbTk_208_);
lean_dec(v_x_200_);
v___x_230_ = l_Lean_Fmt_Error_partialFormatter;
v___x_231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v_a_202_);
return v___x_231_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_232_; lean_object* v_type_x3f_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v_typeAscriptionTk_x3f_232_ = l_Lean_Syntax_getArg(v___x_227_, v___x_207_);
v_type_x3f_233_ = l_Lean_Syntax_getArg(v___x_227_, v___x_209_);
lean_dec(v___x_227_);
v___x_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_234_, 0, v_typeAscriptionTk_x3f_232_);
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v_type_x3f_233_);
v_typeAscriptionTk_x3f_212_ = v___x_234_;
v_type_x3f_213_ = v___x_235_;
v___y_214_ = v_a_201_;
v___y_215_ = v_a_202_;
goto v___jp_211_;
}
}
else
{
lean_object* v___x_236_; 
lean_dec(v___x_227_);
v___x_236_ = lean_box(0);
v_typeAscriptionTk_x3f_212_ = v___x_236_;
v_type_x3f_213_ = v___x_236_;
v___y_214_ = v_a_201_;
v___y_215_ = v_a_202_;
goto v___jp_211_;
}
v___jp_211_:
{
lean_object* v___x_216_; lean_object* v_rbTk_217_; lean_object* v_ids_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_216_ = lean_unsigned_to_nat(3u);
v_rbTk_217_ = l_Lean_Syntax_getArg(v_x_200_, v___x_216_);
lean_dec(v_x_200_);
v_ids_218_ = l_Lean_Syntax_getArgs(v___x_210_);
lean_dec(v___x_210_);
v___x_219_ = lean_mk_empty_array_with_capacity(v___x_209_);
lean_inc_ref(v___x_219_);
v___x_220_ = lean_array_push(v___x_219_, v_lbTk_208_);
v___x_221_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_222_ = lean_box(0);
v___x_223_ = lean_array_push(v___x_219_, v_rbTk_217_);
v___x_224_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__3));
v___x_225_ = l_Lean_Fmt_fmtBinder(v___x_220_, v_ids_218_, v___x_221_, v_typeAscriptionTk_x3f_212_, v_type_x3f_213_, v___x_222_, v___x_223_, v___x_224_, v___y_214_, v___y_215_);
return v___x_225_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtImplicitBinder___boxed(lean_object* v_x_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Lean_Fmt_fmtImplicitBinder(v_x_237_, v_a_238_, v_a_239_);
lean_dec_ref(v_a_238_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1(){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_247_ = l_Lean_Fmt_fmtAttribute;
v___x_248_ = ((lean_object*)(l_Lean_Fmt_fmtImplicitBinder___closed__1));
v___x_249_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___closed__1));
v___x_250_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtImplicitBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_247_, v___x_248_, v___x_249_, v___x_250_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___boxed(lean_object* v_a_253_){
_start:
{
lean_object* v_res_254_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1();
v_res_254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_254_, 0, _res.v0);
}
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStrictImplicitBinder(lean_object* v_x_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = ((lean_object*)(l_Lean_Fmt_fmtStrictImplicitBinder___closed__1));
lean_inc(v_x_264_);
v___x_268_ = l_Lean_Syntax_isOfKind(v_x_264_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v_x_264_);
v___x_269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_266_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v_lbTk_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v_lbTk_272_ = l_Lean_Syntax_getArg(v_x_264_, v___x_271_);
v___x_273_ = ((lean_object*)(l_Lean_Fmt_fmtStrictImplicitBinder___closed__3));
lean_inc(v_lbTk_272_);
v___x_274_ = l_Lean_Syntax_isOfKind(v_lbTk_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v_typeAscriptionTk_x3f_278_; lean_object* v_type_x3f_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = l_Lean_Syntax_getArg(v_x_264_, v___x_275_);
v___x_306_ = lean_unsigned_to_nat(2u);
v___x_307_ = l_Lean_Syntax_getArg(v_x_264_, v___x_306_);
v___x_308_ = l_Lean_Syntax_isNone(v___x_307_);
if (v___x_308_ == 0)
{
uint8_t v___x_309_; 
lean_inc(v___x_307_);
v___x_309_ = l_Lean_Syntax_matchesNull(v___x_307_, v___x_306_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; 
lean_dec(v___x_307_);
lean_dec(v___x_276_);
lean_dec(v_lbTk_272_);
lean_dec(v_x_264_);
v___x_310_ = l_Lean_Fmt_Error_partialFormatter;
v___x_311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
lean_ctor_set(v___x_311_, 1, v_a_266_);
return v___x_311_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_312_; lean_object* v_type_x3f_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v_typeAscriptionTk_x3f_312_ = l_Lean_Syntax_getArg(v___x_307_, v___x_271_);
v_type_x3f_313_ = l_Lean_Syntax_getArg(v___x_307_, v___x_275_);
lean_dec(v___x_307_);
v___x_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_314_, 0, v_typeAscriptionTk_x3f_312_);
v___x_315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_315_, 0, v_type_x3f_313_);
v_typeAscriptionTk_x3f_278_ = v___x_314_;
v_type_x3f_279_ = v___x_315_;
v___y_280_ = v_a_265_;
v___y_281_ = v_a_266_;
goto v___jp_277_;
}
}
else
{
lean_object* v___x_316_; 
lean_dec(v___x_307_);
v___x_316_ = lean_box(0);
v_typeAscriptionTk_x3f_278_ = v___x_316_;
v_type_x3f_279_ = v___x_316_;
v___y_280_ = v_a_265_;
v___y_281_ = v_a_266_;
goto v___jp_277_;
}
v___jp_277_:
{
lean_object* v___x_282_; lean_object* v_rbTk_283_; uint8_t v___x_284_; 
v___x_282_ = lean_unsigned_to_nat(3u);
v_rbTk_283_ = l_Lean_Syntax_getArg(v_x_264_, v___x_282_);
lean_dec(v_x_264_);
lean_inc(v_rbTk_283_);
v___x_284_ = l_Lean_Syntax_isOfKind(v_rbTk_283_, v___x_273_);
if (v___x_284_ == 0)
{
lean_object* v_ids_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v_ids_285_ = l_Lean_Syntax_getArgs(v___x_276_);
lean_dec(v___x_276_);
v___x_286_ = lean_mk_empty_array_with_capacity(v___x_275_);
lean_inc_ref(v___x_286_);
v___x_287_ = lean_array_push(v___x_286_, v_lbTk_272_);
v___x_288_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_289_ = lean_box(0);
v___x_290_ = lean_array_push(v___x_286_, v_rbTk_283_);
v___x_291_ = lean_box(1);
v___x_292_ = l_Lean_Fmt_fmtBinder(v___x_287_, v_ids_285_, v___x_288_, v_typeAscriptionTk_x3f_278_, v_type_x3f_279_, v___x_289_, v___x_290_, v___x_291_, v___y_280_, v___y_281_);
return v___x_292_;
}
else
{
lean_object* v_rbTk1_293_; lean_object* v_rbTk2_294_; lean_object* v_ids_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v_rbTk1_293_ = l_Lean_Syntax_getArg(v_rbTk_283_, v___x_271_);
v_rbTk2_294_ = l_Lean_Syntax_getArg(v_rbTk_283_, v___x_275_);
lean_dec(v_rbTk_283_);
v_ids_295_ = l_Lean_Syntax_getArgs(v___x_276_);
lean_dec(v___x_276_);
v___x_296_ = lean_mk_empty_array_with_capacity(v___x_275_);
v___x_297_ = lean_array_push(v___x_296_, v_lbTk_272_);
v___x_298_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_299_ = lean_box(0);
v___x_300_ = lean_unsigned_to_nat(2u);
v___x_301_ = lean_mk_empty_array_with_capacity(v___x_300_);
v___x_302_ = lean_array_push(v___x_301_, v_rbTk1_293_);
v___x_303_ = lean_array_push(v___x_302_, v_rbTk2_294_);
v___x_304_ = lean_box(1);
v___x_305_ = l_Lean_Fmt_fmtBinder(v___x_297_, v_ids_295_, v___x_298_, v_typeAscriptionTk_x3f_278_, v_type_x3f_279_, v___x_299_, v___x_303_, v___x_304_, v___y_280_, v___y_281_);
return v___x_305_;
}
}
}
else
{
lean_object* v_lbTk1_317_; lean_object* v___x_318_; lean_object* v_lbTk2_319_; lean_object* v___x_320_; lean_object* v_typeAscriptionTk_x3f_322_; lean_object* v_type_x3f_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v_lbTk1_317_ = l_Lean_Syntax_getArg(v_lbTk_272_, v___x_271_);
v___x_318_ = lean_unsigned_to_nat(1u);
v_lbTk2_319_ = l_Lean_Syntax_getArg(v_lbTk_272_, v___x_318_);
lean_dec(v_lbTk_272_);
v___x_320_ = l_Lean_Syntax_getArg(v_x_264_, v___x_318_);
v___x_353_ = lean_unsigned_to_nat(2u);
v___x_354_ = l_Lean_Syntax_getArg(v_x_264_, v___x_353_);
v___x_355_ = l_Lean_Syntax_isNone(v___x_354_);
if (v___x_355_ == 0)
{
uint8_t v___x_356_; 
lean_inc(v___x_354_);
v___x_356_ = l_Lean_Syntax_matchesNull(v___x_354_, v___x_353_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; 
lean_dec(v___x_354_);
lean_dec(v___x_320_);
lean_dec(v_lbTk2_319_);
lean_dec(v_lbTk1_317_);
lean_dec(v_x_264_);
v___x_357_ = l_Lean_Fmt_Error_partialFormatter;
v___x_358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v_a_266_);
return v___x_358_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_359_; lean_object* v_type_x3f_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v_typeAscriptionTk_x3f_359_ = l_Lean_Syntax_getArg(v___x_354_, v___x_271_);
v_type_x3f_360_ = l_Lean_Syntax_getArg(v___x_354_, v___x_318_);
lean_dec(v___x_354_);
v___x_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_361_, 0, v_typeAscriptionTk_x3f_359_);
v___x_362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_362_, 0, v_type_x3f_360_);
v_typeAscriptionTk_x3f_322_ = v___x_361_;
v_type_x3f_323_ = v___x_362_;
v___y_324_ = v_a_265_;
v___y_325_ = v_a_266_;
goto v___jp_321_;
}
}
else
{
lean_object* v___x_363_; 
lean_dec(v___x_354_);
v___x_363_ = lean_box(0);
v_typeAscriptionTk_x3f_322_ = v___x_363_;
v_type_x3f_323_ = v___x_363_;
v___y_324_ = v_a_265_;
v___y_325_ = v_a_266_;
goto v___jp_321_;
}
v___jp_321_:
{
lean_object* v___x_326_; lean_object* v_rbTk_327_; uint8_t v___x_328_; 
v___x_326_ = lean_unsigned_to_nat(3u);
v_rbTk_327_ = l_Lean_Syntax_getArg(v_x_264_, v___x_326_);
lean_dec(v_x_264_);
lean_inc(v_rbTk_327_);
v___x_328_ = l_Lean_Syntax_isOfKind(v_rbTk_327_, v___x_273_);
if (v___x_328_ == 0)
{
lean_object* v_ids_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_ids_329_ = l_Lean_Syntax_getArgs(v___x_320_);
lean_dec(v___x_320_);
v___x_330_ = lean_unsigned_to_nat(2u);
v___x_331_ = lean_mk_empty_array_with_capacity(v___x_330_);
v___x_332_ = lean_array_push(v___x_331_, v_lbTk1_317_);
v___x_333_ = lean_array_push(v___x_332_, v_lbTk2_319_);
v___x_334_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_335_ = lean_box(0);
v___x_336_ = lean_mk_empty_array_with_capacity(v___x_318_);
v___x_337_ = lean_array_push(v___x_336_, v_rbTk_327_);
v___x_338_ = lean_box(1);
v___x_339_ = l_Lean_Fmt_fmtBinder(v___x_333_, v_ids_329_, v___x_334_, v_typeAscriptionTk_x3f_322_, v_type_x3f_323_, v___x_335_, v___x_337_, v___x_338_, v___y_324_, v___y_325_);
return v___x_339_;
}
else
{
lean_object* v_rbTk1_340_; lean_object* v_rbTk2_341_; lean_object* v_ids_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_rbTk1_340_ = l_Lean_Syntax_getArg(v_rbTk_327_, v___x_271_);
v_rbTk2_341_ = l_Lean_Syntax_getArg(v_rbTk_327_, v___x_318_);
lean_dec(v_rbTk_327_);
v_ids_342_ = l_Lean_Syntax_getArgs(v___x_320_);
lean_dec(v___x_320_);
v___x_343_ = lean_unsigned_to_nat(2u);
v___x_344_ = lean_mk_empty_array_with_capacity(v___x_343_);
lean_inc_ref(v___x_344_);
v___x_345_ = lean_array_push(v___x_344_, v_lbTk1_317_);
v___x_346_ = lean_array_push(v___x_345_, v_lbTk2_319_);
v___x_347_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_348_ = lean_box(0);
v___x_349_ = lean_array_push(v___x_344_, v_rbTk1_340_);
v___x_350_ = lean_array_push(v___x_349_, v_rbTk2_341_);
v___x_351_ = lean_box(1);
v___x_352_ = l_Lean_Fmt_fmtBinder(v___x_346_, v_ids_342_, v___x_347_, v_typeAscriptionTk_x3f_322_, v_type_x3f_323_, v___x_348_, v___x_350_, v___x_351_, v___y_324_, v___y_325_);
return v___x_352_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStrictImplicitBinder___boxed(lean_object* v_x_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_Fmt_fmtStrictImplicitBinder(v_x_364_, v_a_365_, v_a_366_);
lean_dec_ref(v_a_365_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1(){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = l_Lean_Fmt_fmtAttribute;
v___x_375_ = ((lean_object*)(l_Lean_Fmt_fmtStrictImplicitBinder___closed__1));
v___x_376_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___closed__1));
v___x_377_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStrictImplicitBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_374_, v___x_375_, v___x_376_, v___x_377_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___boxed(lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1();
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstBinder(lean_object* v_x_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = ((lean_object*)(l_Lean_Fmt_fmtInstBinder___closed__1));
lean_inc(v_x_391_);
v___x_395_ = l_Lean_Syntax_isOfKind(v_x_391_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___x_397_; 
lean_dec(v_x_391_);
v___x_396_ = l_Lean_Fmt_Error_partialFormatter;
v___x_397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v_a_393_);
return v___x_397_;
}
else
{
lean_object* v___x_398_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v_lbTk_414_; lean_object* v_id_x3f_416_; lean_object* v_typeAscriptionTk_x3f_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_398_ = lean_unsigned_to_nat(0u);
v_lbTk_414_ = l_Lean_Syntax_getArg(v_x_391_, v___x_398_);
v___x_430_ = lean_unsigned_to_nat(1u);
v___x_431_ = l_Lean_Syntax_getArg(v_x_391_, v___x_430_);
v___x_432_ = l_Lean_Syntax_isNone(v___x_431_);
if (v___x_432_ == 0)
{
lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_433_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_431_);
v___x_434_ = l_Lean_Syntax_matchesNull(v___x_431_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_436_; 
lean_dec(v___x_431_);
lean_dec(v_lbTk_414_);
lean_dec(v_x_391_);
v___x_435_ = l_Lean_Fmt_Error_partialFormatter;
v___x_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v_a_393_);
return v___x_436_;
}
else
{
lean_object* v_id_x3f_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v_id_x3f_437_ = l_Lean_Syntax_getArg(v___x_431_, v___x_398_);
v___x_438_ = ((lean_object*)(l_Lean_Fmt_fmtInstBinder___closed__3));
lean_inc(v_id_x3f_437_);
v___x_439_ = l_Lean_Syntax_isOfKind(v_id_x3f_437_, v___x_438_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; lean_object* v___x_441_; 
lean_dec(v_id_x3f_437_);
lean_dec(v___x_431_);
lean_dec(v_lbTk_414_);
lean_dec(v_x_391_);
v___x_440_ = l_Lean_Fmt_Error_partialFormatter;
v___x_441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v_a_393_);
return v___x_441_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v_typeAscriptionTk_x3f_442_ = l_Lean_Syntax_getArg(v___x_431_, v___x_430_);
lean_dec(v___x_431_);
v___x_443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_443_, 0, v_id_x3f_437_);
v___x_444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_444_, 0, v_typeAscriptionTk_x3f_442_);
v_id_x3f_416_ = v___x_443_;
v_typeAscriptionTk_x3f_417_ = v___x_444_;
v___y_418_ = v_a_392_;
v___y_419_ = v_a_393_;
goto v___jp_415_;
}
}
}
else
{
lean_object* v___x_445_; 
lean_dec(v___x_431_);
v___x_445_ = lean_box(0);
v_id_x3f_416_ = v___x_445_;
v_typeAscriptionTk_x3f_417_ = v___x_445_;
v___y_418_ = v_a_392_;
v___y_419_ = v_a_393_;
goto v___jp_415_;
}
v___jp_399_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_408_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___x_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_409_, 0, v___y_404_);
v___x_410_ = lean_box(0);
v___x_411_ = lean_array_push(v___y_400_, v___y_403_);
v___x_412_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__3));
v___x_413_ = l_Lean_Fmt_fmtBinder(v___y_405_, v___y_407_, v___x_408_, v___y_406_, v___x_409_, v___x_410_, v___x_411_, v___x_412_, v___y_401_, v___y_402_);
return v___x_413_;
}
v___jp_415_:
{
lean_object* v___x_420_; lean_object* v_classType_421_; lean_object* v___x_422_; lean_object* v_rbTk_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_420_ = lean_unsigned_to_nat(2u);
v_classType_421_ = l_Lean_Syntax_getArg(v_x_391_, v___x_420_);
v___x_422_ = lean_unsigned_to_nat(3u);
v_rbTk_423_ = l_Lean_Syntax_getArg(v_x_391_, v___x_422_);
lean_dec(v_x_391_);
v___x_424_ = lean_unsigned_to_nat(1u);
v___x_425_ = lean_mk_empty_array_with_capacity(v___x_424_);
lean_inc_ref(v___x_425_);
v___x_426_ = lean_array_push(v___x_425_, v_lbTk_414_);
if (!lean_is_scalar(v_id_x3f_416_))
{
lean_object* v_val_428_; lean_object* v___x_429_; 
v_val_428_ = lean_ctor_get(v_id_x3f_416_, 0);
lean_inc(v_val_428_);
lean_dec_ref_known(v_id_x3f_416_, 1);
lean_inc_ref(v___x_425_);
v___x_429_ = lean_array_push(v___x_425_, v_val_428_);
v___y_400_ = v___x_425_;
v___y_401_ = v___y_418_;
v___y_402_ = v___y_419_;
v___y_403_ = v_rbTk_423_;
v___y_404_ = v_classType_421_;
v___y_405_ = v___x_426_;
v___y_406_ = v_typeAscriptionTk_x3f_417_;
v___y_407_ = v___x_429_;
goto v___jp_399_;
}
else
{
lean_object* v___x_427_; 
v___x_427_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v___y_400_ = v___x_425_;
v___y_401_ = v___y_418_;
v___y_402_ = v___y_419_;
v___y_403_ = v_rbTk_423_;
v___y_404_ = v_classType_421_;
v___y_405_ = v___x_426_;
v___y_406_ = v_typeAscriptionTk_x3f_417_;
v___y_407_ = v___x_427_;
goto v___jp_399_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInstBinder___boxed(lean_object* v_x_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Lean_Fmt_fmtInstBinder(v_x_446_, v_a_447_, v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1(){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_456_ = l_Lean_Fmt_fmtAttribute;
v___x_457_ = ((lean_object*)(l_Lean_Fmt_fmtInstBinder___closed__1));
v___x_458_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___closed__1));
v___x_459_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInstBinder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_456_, v___x_457_, v___x_458_, v___x_459_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___boxed(lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1();
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstArrayRef(lean_object* v_x_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstArrayRef___closed__1));
lean_inc(v_x_470_);
v___x_474_ = l_Lean_Syntax_isOfKind(v_x_470_, v___x_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v___x_476_; 
lean_dec(v_x_470_);
v___x_475_ = l_Lean_Fmt_Error_partialFormatter;
v___x_476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
lean_ctor_set(v___x_476_, 1, v_a_472_);
return v___x_476_;
}
else
{
lean_object* v___x_477_; lean_object* v_lbTk_478_; lean_object* v___x_479_; 
v___x_477_ = lean_unsigned_to_nat(0u);
v_lbTk_478_ = l_Lean_Syntax_getArg(v_x_470_, v___x_477_);
v___x_479_ = l_Lean_Fmt_fmt(v_lbTk_478_, v_a_471_, v_a_472_);
if (lean_ptr_tag(v___x_479_) == 0)
{
lean_object* v_a_480_; lean_object* v_a_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v_a_480_ = lean_ctor_get(v___x_479_, 0);
lean_inc(v_a_480_);
v_a_481_ = lean_ctor_get(v___x_479_, 1);
lean_inc(v_a_481_);
lean_dec_ref_known(v___x_479_, 2);
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = l_Lean_Syntax_getArg(v_x_470_, v___x_482_);
v___x_484_ = l_Lean_Fmt_fmt(v___x_483_, v_a_471_, v_a_481_);
if (lean_ptr_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v_a_486_; lean_object* v___x_487_; lean_object* v_rbTk_488_; lean_object* v___x_489_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_a_485_);
v_a_486_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_484_, 2);
v___x_487_ = lean_unsigned_to_nat(2u);
v_rbTk_488_ = l_Lean_Syntax_getArg(v_x_470_, v___x_487_);
lean_dec(v_x_470_);
v___x_489_ = l_Lean_Fmt_fmt(v_rbTk_488_, v_a_471_, v_a_486_);
if (lean_ptr_tag(v___x_489_) == 0)
{
lean_object* v_a_490_; lean_object* v_a_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_501_; 
v_a_490_ = lean_ctor_get(v___x_489_, 0);
v_a_491_ = lean_ctor_get(v___x_489_, 1);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_489_);
if (v_isSharedCheck_501_ == 0)
{
v___x_493_ = v___x_489_;
v_isShared_494_ = v_isSharedCheck_501_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_a_491_);
lean_inc(v_a_490_);
lean_dec(v___x_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_501_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
uint8_t v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_495_ = 0;
v___x_496_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_496_, 0, v___x_495_);
lean_ctor_set_uint8(v___x_496_, 1, v___x_474_);
v___x_497_ = l_Lean_Fmt_Layouts_bracketed(v_a_480_, v_a_485_, v_a_490_, v___x_496_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_497_);
v___x_499_ = v___x_493_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_a_491_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
else
{
lean_dec(v_a_485_);
lean_dec(v_a_480_);
return v___x_489_;
}
}
else
{
lean_dec(v_a_480_);
lean_dec(v_x_470_);
return v___x_484_;
}
}
else
{
lean_dec(v_x_470_);
return v___x_479_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstArrayRef___boxed(lean_object* v_x_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
lean_object* v_res_505_; 
v_res_505_ = l_Lean_Fmt_fmtStructInstArrayRef(v_x_502_, v_a_503_, v_a_504_);
lean_dec_ref(v_a_503_);
return v_res_505_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1(){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_512_ = l_Lean_Fmt_fmtAttribute;
v___x_513_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstArrayRef___closed__1));
v___x_514_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___closed__1));
v___x_515_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStructInstArrayRef___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_512_, v___x_513_, v___x_514_, v___x_515_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___boxed(lean_object* v_a_518_){
_start:
{
lean_object* v_res_519_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1();
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg(lean_object* v_upperBound_533_, lean_object* v_seps_534_, lean_object* v_comps_535_, lean_object* v_a_536_, lean_object* v_b_537_){
_start:
{
uint8_t v___x_538_; 
v___x_538_ = lean_nat_dec_lt(v_a_536_, v_upperBound_533_);
if (v___x_538_ == 0)
{
lean_dec(v_a_536_);
return v_b_537_;
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_539_ = lean_unsigned_to_nat(1u);
v___x_540_ = lean_box(0);
v___x_541_ = lean_nat_sub(v_a_536_, v___x_539_);
v___x_542_ = lean_array_get_borrowed(v___x_540_, v_seps_534_, v___x_541_);
lean_dec(v___x_541_);
lean_inc(v___x_542_);
v___x_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
v___x_544_ = lean_array_get_borrowed(v___x_540_, v_comps_535_, v_a_536_);
lean_inc(v___x_544_);
v___x_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_543_);
lean_ctor_set(v___x_545_, 1, v___x_544_);
v___x_546_ = lean_array_push(v_b_537_, v___x_545_);
v___x_547_ = lean_nat_add(v_a_536_, v___x_539_);
lean_dec(v_a_536_);
v_a_536_ = v___x_547_;
v_b_537_ = v___x_546_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg___boxed(lean_object* v_upperBound_549_, lean_object* v_seps_550_, lean_object* v_comps_551_, lean_object* v_a_552_, lean_object* v_b_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg(v_upperBound_549_, v_seps_550_, v_comps_551_, v_a_552_, v_b_553_);
lean_dec_ref(v_comps_551_);
lean_dec_ref(v_seps_550_);
lean_dec(v_upperBound_549_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValIdent(lean_object* v_id_555_){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = lean_box(0);
lean_inc(v_id_555_);
v___x_557_ = l_Lean_Syntax_identComponents_x3f(v_id_555_, v___x_556_);
if (lean_obj_tag(v___x_557_) == 1)
{
lean_object* v_val_558_; lean_object* v_fst_559_; lean_object* v_snd_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_577_; 
lean_dec(v_id_555_);
v_val_558_ = lean_ctor_get(v___x_557_, 0);
lean_inc(v_val_558_);
lean_dec_ref_known(v___x_557_, 1);
v_fst_559_ = lean_ctor_get(v_val_558_, 0);
v_snd_560_ = lean_ctor_get(v_val_558_, 1);
v_isSharedCheck_577_ = !lean_is_exclusive(v_val_558_);
if (v_isSharedCheck_577_ == 0)
{
v___x_562_ = v_val_558_;
v_isShared_563_ = v_isSharedCheck_577_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_snd_560_);
lean_inc(v_fst_559_);
lean_dec(v_val_558_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_577_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; lean_object* v_comps_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_571_; 
v___x_564_ = lean_box(0);
v_comps_565_ = lean_array_mk(v_fst_559_);
v___x_566_ = lean_unsigned_to_nat(1u);
v___x_567_ = lean_array_get_size(v_comps_565_);
v___x_568_ = lean_unsigned_to_nat(0u);
v___x_569_ = lean_array_get_borrowed(v___x_564_, v_comps_565_, v___x_568_);
lean_inc(v___x_569_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v___x_569_);
lean_ctor_set(v___x_562_, 0, v___x_556_);
v___x_571_ = v___x_562_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v___x_569_);
v___x_571_ = v_reuseFailAlloc_576_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_572_; lean_object* v_r_573_; lean_object* v_seps_574_; lean_object* v___x_575_; 
v___x_572_ = lean_mk_empty_array_with_capacity(v___x_566_);
v_r_573_ = lean_array_push(v___x_572_, v___x_571_);
v_seps_574_ = lean_array_mk(v_snd_560_);
v___x_575_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg(v___x_567_, v_seps_574_, v_comps_565_, v___x_566_, v_r_573_);
lean_dec_ref(v_comps_565_);
lean_dec_ref(v_seps_574_);
return v___x_575_;
}
}
}
else
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
lean_dec(v___x_557_);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_556_);
lean_ctor_set(v___x_578_, 1, v_id_555_);
v___x_579_ = lean_unsigned_to_nat(1u);
v___x_580_ = lean_mk_empty_array_with_capacity(v___x_579_);
v___x_581_ = lean_array_push(v___x_580_, v___x_578_);
return v___x_581_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0(lean_object* v_upperBound_582_, lean_object* v_seps_583_, lean_object* v_comps_584_, lean_object* v_inst_585_, lean_object* v_R_586_, lean_object* v_a_587_, lean_object* v_b_588_, lean_object* v_c_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___redArg(v_upperBound_582_, v_seps_583_, v_comps_584_, v_a_587_, v_b_588_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0___boxed(lean_object* v_upperBound_591_, lean_object* v_seps_592_, lean_object* v_comps_593_, lean_object* v_inst_594_, lean_object* v_R_595_, lean_object* v_a_596_, lean_object* v_b_597_, lean_object* v_c_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_splitStructInstLValIdent_spec__0(v_upperBound_591_, v_seps_592_, v_comps_593_, v_inst_594_, v_R_595_, v_a_596_, v_b_597_, v_c_598_);
lean_dec_ref(v_comps_593_);
lean_dec_ref(v_seps_592_);
lean_dec(v_upperBound_591_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg(lean_object* v_as_600_, size_t v_i_601_, size_t v_stop_602_, lean_object* v_b_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_a_606_; lean_object* v_a_607_; uint8_t v___x_612_; 
v___x_612_ = lean_usize_dec_eq(v_i_601_, v_stop_602_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; lean_object* v_kind_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_613_ = lean_array_uget_borrowed(v_as_600_, v_i_601_);
lean_inc(v___x_613_);
v_kind_614_ = l_Lean_Syntax_getKind(v___x_613_);
v___x_615_ = ((lean_object*)(l_Lean_Fmt_fmtStrictImplicitBinder___closed__3));
v___x_616_ = lean_name_eq(v_kind_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; uint8_t v___x_618_; 
v___x_617_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstArrayRef___closed__1));
v___x_618_ = lean_name_eq(v_kind_614_, v___x_617_);
lean_dec(v_kind_614_);
if (v___x_618_ == 0)
{
lean_object* v___x_619_; lean_object* v___x_620_; 
lean_dec_ref(v_b_603_);
v___x_619_ = l_Lean_Fmt_Error_partialFormatter;
v___x_620_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
lean_ctor_set(v___x_620_, 1, v___y_604_);
return v___x_620_;
}
else
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_621_ = lean_box(0);
lean_inc(v___x_613_);
v___x_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v___x_613_);
v___x_623_ = lean_unsigned_to_nat(1u);
v___x_624_ = lean_mk_empty_array_with_capacity(v___x_623_);
v___x_625_ = lean_array_push(v___x_624_, v___x_622_);
v_a_606_ = v___x_625_;
v_a_607_ = v___y_604_;
goto v___jp_605_;
}
}
else
{
lean_object* v___x_626_; lean_object* v___x_627_; 
lean_dec(v_kind_614_);
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = l_Lean_Fmt_getStxArg_x21___redArg(v___x_613_, v___x_626_, v___y_604_);
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v_a_628_; lean_object* v_a_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_a_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_628_);
v_a_629_ = lean_ctor_get(v___x_627_, 1);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_627_, 2);
v___x_630_ = lean_unsigned_to_nat(1u);
v___x_631_ = l_Lean_Fmt_getStxArg_x21___redArg(v___x_613_, v___x_630_, v_a_629_);
if (lean_ptr_tag(v___x_631_) == 0)
{
lean_object* v_a_632_; lean_object* v_a_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_667_; 
v_a_632_ = lean_ctor_get(v___x_631_, 0);
v_a_633_ = lean_ctor_get(v___x_631_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_667_ == 0)
{
v___x_635_ = v___x_631_;
v_isShared_636_ = v_isSharedCheck_667_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_a_633_);
lean_inc(v_a_632_);
lean_dec(v___x_631_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_667_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
lean_inc(v_a_632_);
v___x_637_ = l_Lean_Syntax_getKind(v_a_632_);
v___x_638_ = ((lean_object*)(l_Lean_Fmt_fmtInstBinder___closed__3));
v___x_639_ = lean_name_eq(v___x_637_, v___x_638_);
if (v___x_639_ == 0)
{
lean_object* v___x_640_; uint8_t v___x_641_; 
v___x_640_ = ((lean_object*)(l_Lean_Fmt_structInstLValKinds___closed__1));
v___x_641_ = lean_name_eq(v___x_637_, v___x_640_);
lean_dec(v___x_637_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_644_; 
lean_dec(v_a_632_);
lean_dec(v_a_628_);
lean_dec_ref(v_b_603_);
v___x_642_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_636_ == 0)
{
lean_ctor_set_tag(v___x_635_, 1);
lean_ctor_set(v___x_635_, 0, v___x_642_);
v___x_644_ = v___x_635_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_a_633_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
lean_del_object(v___x_635_);
v___x_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_646_, 0, v_a_628_);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
lean_ctor_set(v___x_647_, 1, v_a_632_);
v___x_648_ = lean_mk_empty_array_with_capacity(v___x_630_);
v___x_649_ = lean_array_push(v___x_648_, v___x_647_);
v_a_606_ = v___x_649_;
v_a_607_ = v_a_633_;
goto v___jp_605_;
}
}
else
{
lean_object* v___x_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
lean_dec(v___x_637_);
lean_del_object(v___x_635_);
v___x_650_ = l_Lean_Fmt_splitStructInstLValIdent(v_a_632_);
v___x_651_ = lean_array_get_size(v___x_650_);
v___x_652_ = lean_nat_dec_lt(v___x_626_, v___x_651_);
if (v___x_652_ == 0)
{
lean_dec(v_a_628_);
v_a_606_ = v___x_650_;
v_a_607_ = v_a_633_;
goto v___jp_605_;
}
else
{
lean_object* v_v_653_; lean_object* v_elem_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_665_; 
v_v_653_ = lean_array_fget(v___x_650_, v___x_626_);
v_elem_654_ = lean_ctor_get(v_v_653_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_v_653_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; 
v_unused_666_ = lean_ctor_get(v_v_653_, 0);
lean_dec(v_unused_666_);
v___x_656_ = v_v_653_;
v_isShared_657_ = v_isSharedCheck_665_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_elem_654_);
lean_dec(v_v_653_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_665_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_658_; lean_object* v_xs_x27_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_658_ = lean_box(0);
v_xs_x27_659_ = lean_array_fset(v___x_650_, v___x_626_, v___x_658_);
v___x_660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_660_, 0, v_a_628_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 0, v___x_660_);
v___x_662_ = v___x_656_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_elem_654_);
v___x_662_ = v_reuseFailAlloc_664_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; 
v___x_663_ = lean_array_fset(v_xs_x27_659_, v___x_626_, v___x_662_);
v_a_606_ = v___x_663_;
v_a_607_ = v_a_633_;
goto v___jp_605_;
}
}
}
}
}
}
else
{
lean_object* v_a_668_; lean_object* v_a_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_676_; 
lean_dec(v_a_628_);
lean_dec_ref(v_b_603_);
v_a_668_ = lean_ctor_get(v___x_631_, 0);
v_a_669_ = lean_ctor_get(v___x_631_, 1);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_676_ == 0)
{
v___x_671_ = v___x_631_;
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_a_669_);
lean_inc(v_a_668_);
lean_dec(v___x_631_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_a_668_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_a_669_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
else
{
lean_object* v_a_677_; lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_685_; 
lean_dec_ref(v_b_603_);
v_a_677_ = lean_ctor_get(v___x_627_, 0);
v_a_678_ = lean_ctor_get(v___x_627_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_685_ == 0)
{
v___x_680_ = v___x_627_;
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_inc(v_a_677_);
lean_dec(v___x_627_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_a_677_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_a_678_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
}
else
{
lean_object* v___x_686_; 
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v_b_603_);
lean_ctor_set(v___x_686_, 1, v___y_604_);
return v___x_686_;
}
v___jp_605_:
{
lean_object* v___x_608_; size_t v___x_609_; size_t v___x_610_; 
v___x_608_ = l_Array_append___redArg(v_b_603_, v_a_606_);
lean_dec_ref(v_a_606_);
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_add(v_i_601_, v___x_609_);
v_i_601_ = v___x_610_;
v_b_603_ = v___x_608_;
v___y_604_ = v_a_607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg___boxed(lean_object* v_as_687_, lean_object* v_i_688_, lean_object* v_stop_689_, lean_object* v_b_690_, lean_object* v___y_691_){
_start:
{
size_t v_i_boxed_692_; size_t v_stop_boxed_693_; lean_object* v_res_694_; 
v_i_boxed_692_ = lean_unbox_usize(v_i_688_);
lean_dec(v_i_688_);
v_stop_boxed_693_ = lean_unbox_usize(v_stop_689_);
lean_dec(v_stop_689_);
v_res_694_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg(v_as_687_, v_i_boxed_692_, v_stop_boxed_693_, v_b_690_, v___y_691_);
lean_dec_ref(v_as_687_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValRhs(lean_object* v_rhs_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_700_ = l_Lean_Syntax_getArgs(v_rhs_697_);
v___x_701_ = lean_unsigned_to_nat(0u);
v___x_702_ = ((lean_object*)(l_Lean_Fmt_splitStructInstLValRhs___closed__0));
v___x_703_ = lean_array_get_size(v___x_700_);
v___x_704_ = lean_nat_dec_lt(v___x_701_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; 
lean_dec_ref(v___x_700_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_702_);
lean_ctor_set(v___x_705_, 1, v_a_699_);
return v___x_705_;
}
else
{
size_t v___x_706_; size_t v___x_707_; lean_object* v___x_708_; 
v___x_706_ = ((size_t)0ULL);
v___x_707_ = lean_usize_of_nat(v___x_703_);
v___x_708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg(v___x_700_, v___x_706_, v___x_707_, v___x_702_, v_a_699_);
lean_dec_ref(v___x_700_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_splitStructInstLValRhs___boxed(lean_object* v_rhs_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Fmt_splitStructInstLValRhs(v_rhs_709_, v_a_710_, v_a_711_);
lean_dec_ref(v_a_710_);
lean_dec(v_rhs_709_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0(lean_object* v_as_713_, size_t v_i_714_, size_t v_stop_715_, lean_object* v_b_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___redArg(v_as_713_, v_i_714_, v_stop_715_, v_b_716_, v___y_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0___boxed(lean_object* v_as_720_, lean_object* v_i_721_, lean_object* v_stop_722_, lean_object* v_b_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
size_t v_i_boxed_726_; size_t v_stop_boxed_727_; lean_object* v_res_728_; 
v_i_boxed_726_ = lean_unbox_usize(v_i_721_);
lean_dec(v_i_721_);
v_stop_boxed_727_ = lean_unbox_usize(v_stop_722_);
lean_dec(v_stop_722_);
v_res_728_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_splitStructInstLValRhs_spec__0(v_as_720_, v_i_boxed_726_, v_stop_boxed_727_, v_b_723_, v___y_724_, v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec_ref(v_as_720_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0(lean_object* v___y_729_){
_start:
{
lean_inc_ref(v___y_729_);
return v___y_729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0___boxed(lean_object* v___y_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___lam__0(v___y_730_);
lean_dec_ref(v___y_730_);
return v_res_731_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1(void){
_start:
{
lean_object* v___f_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___f_733_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__0));
v___x_734_ = l_Lean_Fmt_TaggedDoc_break;
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v___f_733_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0(lean_object* v_as_736_, size_t v_i_737_, size_t v_stop_738_, lean_object* v_b_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
uint8_t v___x_742_; 
v___x_742_ = lean_usize_dec_eq(v_i_737_, v_stop_738_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v_dotTk_x3f_744_; lean_object* v_elem_745_; lean_object* v___x_746_; 
v___x_743_ = lean_array_uget_borrowed(v_as_736_, v_i_737_);
v_dotTk_x3f_744_ = lean_ctor_get(v___x_743_, 0);
v_elem_745_ = lean_ctor_get(v___x_743_, 1);
lean_inc(v_dotTk_x3f_744_);
v___x_746_ = l_Lean_Fmt_fmt_x3f(v_dotTk_x3f_744_, v___y_740_, v___y_741_);
if (lean_ptr_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v_a_748_; lean_object* v___x_749_; 
v_a_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_747_);
v_a_748_ = lean_ctor_get(v___x_746_, 1);
lean_inc(v_a_748_);
lean_dec_ref_known(v___x_746_, 2);
lean_inc(v_elem_745_);
v___x_749_ = l_Lean_Fmt_fmt(v_elem_745_, v___y_740_, v_a_748_);
if (lean_ptr_tag(v___x_749_) == 0)
{
lean_object* v_a_750_; lean_object* v_a_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; size_t v___x_763_; size_t v___x_764_; 
v_a_750_ = lean_ctor_get(v___x_749_, 0);
lean_inc(v_a_750_);
v_a_751_ = lean_ctor_get(v___x_749_, 1);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_749_, 2);
v___x_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_752_, 0, v_a_747_);
v___x_753_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___closed__1);
v___x_754_ = l_Lean_Fmt_TaggedDoc_Component_withSepBefore(v___x_752_, v___x_753_);
v___x_755_ = lean_box(0);
v___x_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_756_, 0, v_a_750_);
v___x_757_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_757_, 0, v___x_755_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
lean_ctor_set(v___x_757_, 2, v___x_755_);
v___x_758_ = lean_unsigned_to_nat(2u);
v___x_759_ = lean_mk_empty_array_with_capacity(v___x_758_);
v___x_760_ = lean_array_push(v___x_759_, v___x_754_);
v___x_761_ = lean_array_push(v___x_760_, v___x_757_);
v___x_762_ = l_Array_append___redArg(v_b_739_, v___x_761_);
lean_dec_ref(v___x_761_);
v___x_763_ = ((size_t)1ULL);
v___x_764_ = lean_usize_add(v_i_737_, v___x_763_);
v_i_737_ = v___x_764_;
v_b_739_ = v___x_762_;
v___y_741_ = v_a_751_;
goto _start;
}
else
{
lean_object* v_a_766_; lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
lean_dec(v_a_747_);
lean_dec_ref(v_b_739_);
v_a_766_ = lean_ctor_get(v___x_749_, 0);
v_a_767_ = lean_ctor_get(v___x_749_, 1);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_749_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_inc(v_a_766_);
lean_dec(v___x_749_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_766_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
else
{
lean_object* v_a_775_; lean_object* v_a_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_783_; 
lean_dec_ref(v_b_739_);
v_a_775_ = lean_ctor_get(v___x_746_, 0);
v_a_776_ = lean_ctor_get(v___x_746_, 1);
v_isSharedCheck_783_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_783_ == 0)
{
v___x_778_ = v___x_746_;
v_isShared_779_ = v_isSharedCheck_783_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_a_776_);
lean_inc(v_a_775_);
lean_dec(v___x_746_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_783_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_781_; 
if (v_isShared_779_ == 0)
{
v___x_781_ = v___x_778_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_a_775_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_a_776_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
else
{
lean_object* v___x_784_; 
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v_b_739_);
lean_ctor_set(v___x_784_, 1, v___y_741_);
return v___x_784_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0___boxed(lean_object* v_as_785_, lean_object* v_i_786_, lean_object* v_stop_787_, lean_object* v_b_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
size_t v_i_boxed_791_; size_t v_stop_boxed_792_; lean_object* v_res_793_; 
v_i_boxed_791_ = lean_unbox_usize(v_i_786_);
lean_dec(v_i_786_);
v_stop_boxed_792_ = lean_unbox_usize(v_stop_787_);
lean_dec(v_stop_787_);
v_res_793_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0(v_as_785_, v_i_boxed_791_, v_stop_boxed_792_, v_b_788_, v___y_789_, v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec_ref(v_as_785_);
return v_res_793_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1(lean_object* v_a_794_, lean_object* v_x_795_){
_start:
{
if (!lean_is_scalar(v_x_795_))
{
lean_object* v_head_797_; lean_object* v_tail_798_; uint8_t v___x_799_; 
v_head_797_ = lean_ctor_get(v_x_795_, 0);
v_tail_798_ = lean_ctor_get(v_x_795_, 1);
v___x_799_ = lean_name_eq(v_a_794_, v_head_797_);
if (v___x_799_ == 0)
{
v_x_795_ = v_tail_798_;
goto _start;
}
else
{
return v___x_799_;
}
}
else
{
uint8_t v___x_796_; 
v___x_796_ = 0;
return v___x_796_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1___boxed(lean_object* v_a_801_, lean_object* v_x_802_){
_start:
{
uint8_t v_res_803_; lean_object* v_r_804_; 
v_res_803_ = l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1(v_a_801_, v_x_802_);
lean_dec(v_x_802_);
lean_dec(v_a_801_);
v_r_804_ = lean_box(v_res_803_);
return v_r_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstLVal(lean_object* v_stx_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_a_811_; lean_object* v_a_812_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_817_ = lean_unsigned_to_nat(0u);
v___x_818_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_807_, v___x_817_, v_a_809_);
if (lean_ptr_tag(v___x_818_) == 0)
{
lean_object* v_a_819_; lean_object* v_a_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_884_; 
v_a_819_ = lean_ctor_get(v___x_818_, 0);
v_a_820_ = lean_ctor_get(v___x_818_, 1);
v_isSharedCheck_884_ = !lean_is_exclusive(v___x_818_);
if (v_isSharedCheck_884_ == 0)
{
v___x_822_ = v___x_818_;
v_isShared_823_ = v_isSharedCheck_884_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_a_820_);
lean_inc(v_a_819_);
lean_dec(v___x_818_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_884_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___y_825_; lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_869_ = ((lean_object*)(l_Lean_Fmt_structInstLValKinds));
lean_inc(v_a_819_);
v___x_870_ = l_Lean_Syntax_getKind(v_a_819_);
v___x_871_ = l_List_elem___at___00Lean_Fmt_fmtStructInstLVal_spec__1(v___x_870_, v___x_869_);
lean_dec(v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; lean_object* v___x_874_; 
lean_dec(v_a_819_);
v___x_872_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_823_ == 0)
{
lean_ctor_set_tag(v___x_822_, 1);
lean_ctor_set(v___x_822_, 0, v___x_872_);
v___x_874_ = v___x_822_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_a_820_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
else
{
lean_object* v___x_876_; uint8_t v___x_877_; 
lean_del_object(v___x_822_);
v___x_876_ = ((lean_object*)(l_Lean_Fmt_fmtInstBinder___closed__3));
lean_inc(v_a_819_);
v___x_877_ = l_Lean_Syntax_isOfKind(v_a_819_, v___x_876_);
if (v___x_877_ == 0)
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_878_ = lean_box(0);
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
lean_ctor_set(v___x_879_, 1, v_a_819_);
v___x_880_ = lean_unsigned_to_nat(1u);
v___x_881_ = lean_mk_empty_array_with_capacity(v___x_880_);
v___x_882_ = lean_array_push(v___x_881_, v___x_879_);
v___y_825_ = v___x_882_;
goto v___jp_824_;
}
else
{
lean_object* v___x_883_; 
v___x_883_ = l_Lean_Fmt_splitStructInstLValIdent(v_a_819_);
v___y_825_ = v___x_883_;
goto v___jp_824_;
}
}
v___jp_824_:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_unsigned_to_nat(1u);
v___x_827_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_807_, v___x_826_, v_a_820_);
if (lean_ptr_tag(v___x_827_) == 0)
{
lean_object* v_a_828_; lean_object* v_a_829_; lean_object* v___x_830_; 
v_a_828_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_a_828_);
v_a_829_ = lean_ctor_get(v___x_827_, 1);
lean_inc(v_a_829_);
lean_dec_ref_known(v___x_827_, 2);
v___x_830_ = l_Lean_Fmt_splitStructInstLValRhs(v_a_828_, v_a_808_, v_a_829_);
lean_dec(v_a_828_);
if (lean_ptr_tag(v___x_830_) == 0)
{
lean_object* v_a_831_; lean_object* v_a_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v_a_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_a_831_);
v_a_832_ = lean_ctor_get(v___x_830_, 1);
lean_inc(v_a_832_);
lean_dec_ref_known(v___x_830_, 2);
v___x_833_ = l_Array_append___redArg(v___y_825_, v_a_831_);
lean_dec(v_a_831_);
v___x_834_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstLVal___closed__0));
v___x_835_ = lean_array_get_size(v___x_833_);
v___x_836_ = lean_nat_dec_lt(v___x_817_, v___x_835_);
if (v___x_836_ == 0)
{
lean_dec_ref(v___x_833_);
v_a_811_ = v___x_834_;
v_a_812_ = v_a_832_;
goto v___jp_810_;
}
else
{
size_t v___x_837_; size_t v___x_838_; lean_object* v___x_839_; 
v___x_837_ = ((size_t)0ULL);
v___x_838_ = lean_usize_of_nat(v___x_835_);
v___x_839_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtStructInstLVal_spec__0(v___x_833_, v___x_837_, v___x_838_, v___x_834_, v_a_808_, v_a_832_);
lean_dec_ref(v___x_833_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_object* v_a_840_; lean_object* v_a_841_; 
v_a_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc(v_a_840_);
v_a_841_ = lean_ctor_get(v___x_839_, 1);
lean_inc(v_a_841_);
lean_dec_ref_known(v___x_839_, 2);
v_a_811_ = v_a_840_;
v_a_812_ = v_a_841_;
goto v___jp_810_;
}
else
{
lean_object* v_a_842_; lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_850_; 
v_a_842_ = lean_ctor_get(v___x_839_, 0);
v_a_843_ = lean_ctor_get(v___x_839_, 1);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_850_ == 0)
{
v___x_845_ = v___x_839_;
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_inc(v_a_842_);
lean_dec(v___x_839_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_a_842_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_a_843_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v_a_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_859_; 
lean_dec_ref(v___y_825_);
v_a_851_ = lean_ctor_get(v___x_830_, 0);
v_a_852_ = lean_ctor_get(v___x_830_, 1);
v_isSharedCheck_859_ = !lean_is_exclusive(v___x_830_);
if (v_isSharedCheck_859_ == 0)
{
v___x_854_ = v___x_830_;
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_a_852_);
lean_inc(v_a_851_);
lean_dec(v___x_830_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___x_857_; 
if (v_isShared_855_ == 0)
{
v___x_857_ = v___x_854_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_a_851_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_a_852_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
}
else
{
lean_object* v_a_860_; lean_object* v_a_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_868_; 
lean_dec_ref(v___y_825_);
v_a_860_ = lean_ctor_get(v___x_827_, 0);
v_a_861_ = lean_ctor_get(v___x_827_, 1);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_868_ == 0)
{
v___x_863_ = v___x_827_;
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_a_861_);
lean_inc(v_a_860_);
lean_dec(v___x_827_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v___x_866_; 
if (v_isShared_864_ == 0)
{
v___x_866_ = v___x_863_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_a_860_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_a_861_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
}
}
}
else
{
lean_object* v_a_885_; lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_893_; 
v_a_885_ = lean_ctor_get(v___x_818_, 0);
v_a_886_ = lean_ctor_get(v___x_818_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_818_);
if (v_isSharedCheck_893_ == 0)
{
v___x_888_ = v___x_818_;
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_inc(v_a_885_);
lean_dec(v___x_818_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_891_; 
if (v_isShared_889_ == 0)
{
v___x_891_ = v___x_888_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_a_885_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_a_886_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
v___jp_810_:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_813_ = l_Lean_Fmt_TaggedDoc_combine(v_a_811_);
lean_dec_ref(v_a_811_);
v___x_814_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_813_);
v___x_815_ = l_Lean_Fmt_TaggedDoc_nested(v___x_814_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v_a_812_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstLVal___boxed(lean_object* v_stx_894_, lean_object* v_a_895_, lean_object* v_a_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Lean_Fmt_fmtStructInstLVal(v_stx_894_, v_a_895_, v_a_896_);
lean_dec_ref(v_a_895_);
lean_dec(v_stx_894_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1(){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_910_ = l_Lean_Fmt_fmtAttribute;
v___x_911_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1));
v___x_912_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__3));
v___x_913_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStructInstLVal___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_910_, v___x_911_, v___x_912_, v___x_913_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___boxed(lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1();
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0(size_t v_sz_918_, size_t v_i_919_, lean_object* v_bs_920_){
_start:
{
uint8_t v___x_921_; 
v___x_921_ = lean_usize_dec_lt(v_i_919_, v_sz_918_);
if (v___x_921_ == 0)
{
return v_bs_920_;
}
else
{
lean_object* v_v_922_; lean_object* v___x_923_; lean_object* v_bs_x27_924_; size_t v___x_925_; size_t v___x_926_; lean_object* v___x_927_; 
v_v_922_ = lean_array_uget(v_bs_920_, v_i_919_);
v___x_923_ = lean_unsigned_to_nat(0u);
v_bs_x27_924_ = lean_array_uset(v_bs_920_, v_i_919_, v___x_923_);
v___x_925_ = ((size_t)1ULL);
v___x_926_ = lean_usize_add(v_i_919_, v___x_925_);
v___x_927_ = lean_array_uset(v_bs_x27_924_, v_i_919_, v_v_922_);
v_i_919_ = v___x_926_;
v_bs_920_ = v___x_927_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0___boxed(lean_object* v_sz_929_, lean_object* v_i_930_, lean_object* v_bs_931_){
_start:
{
size_t v_sz_boxed_932_; size_t v_i_boxed_933_; lean_object* v_res_934_; 
v_sz_boxed_932_ = lean_unbox_usize(v_sz_929_);
lean_dec(v_sz_929_);
v_i_boxed_933_ = lean_unbox_usize(v_i_930_);
lean_dec(v_i_930_);
v_res_934_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0(v_sz_boxed_932_, v_i_boxed_933_, v_bs_931_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_convertStructInstFieldBinders(lean_object* v_binders_935_){
_start:
{
size_t v_sz_936_; size_t v___x_937_; lean_object* v___x_938_; 
v_sz_936_ = lean_array_size(v_binders_935_);
v___x_937_ = ((size_t)0ULL);
v___x_938_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_convertStructInstFieldBinders_spec__0(v_sz_936_, v___x_937_, v_binders_935_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0(lean_object* v_x_939_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0___boxed(lean_object* v_x_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0(v_x_941_);
lean_dec_ref(v_x_941_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_mkStructInstFieldDecl___lam__0(lean_object* v_v_953_, lean_object* v_f_954_, lean_object* v___y_955_){
_start:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = lean_apply_1(v_v_953_, v___y_955_);
v___x_957_ = l_Lean_Fmt_TaggedDoc_propagateMetaData(v___x_956_, v_f_954_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_mkStructInstFieldDecl(lean_object* v_format_959_){
_start:
{
lean_object* v___f_960_; lean_object* v___f_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
v___f_960_ = ((lean_object*)(l_Lean_Fmt_mkStructInstFieldDecl___closed__0));
v___f_961_ = ((lean_object*)(l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___closed__0));
v___x_962_ = ((lean_object*)(l_Lean_Fmt_instImpl_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15_));
v___x_963_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_964_ = l_Lean_Fmt_TaggedDoc_addMetaData___redArg(v___f_961_, v___x_962_, v___x_963_, v_format_959_, v___f_960_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStructInstFieldDecl_x3f(lean_object* v_doc_965_){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = ((lean_object*)(l_Lean_Fmt_instImpl_00___x40_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_3182002522____hygCtx___hyg_15_));
v___x_967_ = l_Lean_Fmt_TaggedDoc_getMetaData_x3f___redArg(v___x_966_, v_doc_965_);
return v___x_967_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtStructInstField___closed__4(void){
_start:
{
lean_object* v___x_980_; lean_object* v_binders_981_; 
v___x_980_ = ((lean_object*)(l_Lean_Fmt_fmtExplicitBinder___closed__2));
v_binders_981_ = l_Lean_Fmt_convertStructInstFieldBinders(v___x_980_);
return v_binders_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstField(lean_object* v_x_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1011_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstField___closed__1));
lean_inc(v_x_982_);
v___x_1012_ = l_Lean_Syntax_isOfKind(v_x_982_, v___x_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1013_; lean_object* v___x_1014_; 
lean_dec(v_x_982_);
v___x_1013_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
lean_ctor_set(v___x_1014_, 1, v_a_984_);
return v___x_1014_;
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = l_Lean_Syntax_getArg(v_x_982_, v___x_1015_);
v___x_1045_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___closed__1));
lean_inc(v___x_1016_);
v___x_1046_ = l_Lean_Syntax_isOfKind(v___x_1016_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
lean_dec(v___x_1016_);
lean_dec(v_x_982_);
v___x_1047_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set(v___x_1048_, 1, v_a_984_);
return v___x_1048_;
}
else
{
lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1049_ = lean_unsigned_to_nat(1u);
v___x_1050_ = l_Lean_Syntax_getArg(v_x_982_, v___x_1049_);
lean_dec(v_x_982_);
v___x_1051_ = l_Lean_Syntax_isNone(v___x_1050_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1050_);
v___x_1053_ = l_Lean_Syntax_matchesNull(v___x_1050_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
lean_dec(v___x_1050_);
lean_dec(v___x_1016_);
v___x_1054_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1054_);
lean_ctor_set(v___x_1055_, 1, v_a_984_);
return v___x_1055_;
}
else
{
lean_object* v___x_1056_; lean_object* v_typeAscriptionTk_x3f_1058_; lean_object* v_type_x3f_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___x_1075_; uint8_t v___x_1076_; 
v___x_1056_ = l_Lean_Syntax_getArg(v___x_1050_, v___x_1015_);
v___x_1075_ = l_Lean_Syntax_getArg(v___x_1050_, v___x_1049_);
v___x_1076_ = l_Lean_Syntax_isNone(v___x_1075_);
if (v___x_1076_ == 0)
{
uint8_t v___x_1077_; 
lean_inc(v___x_1075_);
v___x_1077_ = l_Lean_Syntax_matchesNull(v___x_1075_, v___x_1049_);
if (v___x_1077_ == 0)
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_dec(v___x_1075_);
lean_dec(v___x_1056_);
lean_dec(v___x_1050_);
lean_dec(v___x_1016_);
v___x_1078_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1078_);
lean_ctor_set(v___x_1079_, 1, v_a_984_);
return v___x_1079_;
}
else
{
lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1080_ = l_Lean_Syntax_getArg(v___x_1075_, v___x_1015_);
lean_dec(v___x_1075_);
v___x_1081_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstField___closed__3));
lean_inc(v___x_1080_);
v___x_1082_ = l_Lean_Syntax_isOfKind(v___x_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
lean_dec(v___x_1080_);
lean_dec(v___x_1056_);
lean_dec(v___x_1050_);
lean_dec(v___x_1016_);
v___x_1083_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1083_);
lean_ctor_set(v___x_1084_, 1, v_a_984_);
return v___x_1084_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1085_; lean_object* v_type_x3f_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v_typeAscriptionTk_x3f_1085_ = l_Lean_Syntax_getArg(v___x_1080_, v___x_1015_);
v_type_x3f_1086_ = l_Lean_Syntax_getArg(v___x_1080_, v___x_1049_);
lean_dec(v___x_1080_);
v___x_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1087_, 0, v_typeAscriptionTk_x3f_1085_);
v___x_1088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1088_, 0, v_type_x3f_1086_);
v_typeAscriptionTk_x3f_1058_ = v___x_1087_;
v_type_x3f_1059_ = v___x_1088_;
v___y_1060_ = v_a_983_;
v___y_1061_ = v_a_984_;
goto v___jp_1057_;
}
}
}
else
{
lean_object* v___x_1089_; 
lean_dec(v___x_1075_);
v___x_1089_ = lean_box(0);
v_typeAscriptionTk_x3f_1058_ = v___x_1089_;
v_type_x3f_1059_ = v___x_1089_;
v___y_1060_ = v_a_983_;
v___y_1061_ = v_a_984_;
goto v___jp_1057_;
}
v___jp_1057_:
{
lean_object* v___x_1062_; lean_object* v_structInstFieldDecl_x3f_1063_; lean_object* v_binders_x3f_1064_; lean_object* v___x_1065_; lean_object* v_binders_1066_; 
v___x_1062_ = lean_unsigned_to_nat(2u);
v_structInstFieldDecl_x3f_1063_ = l_Lean_Syntax_getArg(v___x_1050_, v___x_1062_);
lean_dec(v___x_1050_);
v_binders_x3f_1064_ = l_Lean_Syntax_getArgs(v___x_1056_);
lean_dec(v___x_1056_);
v___x_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_structInstFieldDecl_x3f_1063_);
v_binders_1066_ = l_Lean_Fmt_convertStructInstFieldBinders(v_binders_x3f_1064_);
if (!lean_is_scalar(v_type_x3f_1059_))
{
lean_object* v_val_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1074_; 
v_val_1067_ = lean_ctor_get(v_type_x3f_1059_, 0);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_type_x3f_1059_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1069_ = v_type_x3f_1059_;
v_isShared_1070_ = v_isSharedCheck_1074_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_val_1067_);
lean_dec(v_type_x3f_1059_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1074_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1072_; 
if (v_isShared_1070_ == 0)
{
v___x_1072_ = v___x_1069_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_val_1067_);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
v___y_1018_ = v___y_1060_;
v___y_1019_ = v_typeAscriptionTk_x3f_1058_;
v___y_1020_ = v_binders_1066_;
v___y_1021_ = v___y_1061_;
v___y_1022_ = v___x_1065_;
v___y_1023_ = v___x_1072_;
goto v___jp_1017_;
}
}
}
else
{
v___y_1039_ = v___y_1060_;
v___y_1040_ = v_typeAscriptionTk_x3f_1058_;
v___y_1041_ = v_binders_1066_;
v___y_1042_ = v___y_1061_;
v___y_1043_ = v___x_1065_;
goto v___jp_1038_;
}
}
}
}
else
{
lean_object* v___x_1090_; lean_object* v_binders_1091_; 
lean_dec(v___x_1050_);
v___x_1090_ = lean_box(0);
v_binders_1091_ = lean_obj_once(&l_Lean_Fmt_fmtStructInstField___closed__4, &l_Lean_Fmt_fmtStructInstField___closed__4_once, _init_l_Lean_Fmt_fmtStructInstField___closed__4);
v___y_1039_ = v_a_983_;
v___y_1040_ = v___x_1090_;
v___y_1041_ = v_binders_1091_;
v___y_1042_ = v_a_984_;
v___y_1043_ = v___x_1090_;
goto v___jp_1038_;
}
}
v___jp_1017_:
{
lean_object* v___x_1024_; 
v___x_1024_ = l_Lean_Fmt_fmtLocalSignature(v___x_1016_, v___y_1020_, v___y_1019_, v___y_1023_, v___y_1018_, v___y_1021_);
if (lean_ptr_tag(v___x_1024_) == 0)
{
if (!lean_is_scalar(v___y_1022_))
{
lean_object* v_a_1028_; lean_object* v_a_1029_; lean_object* v_val_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1037_; 
v_a_1028_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1028_);
v_a_1029_ = lean_ctor_get(v___x_1024_, 1);
lean_inc(v_a_1029_);
lean_dec_ref_known(v___x_1024_, 2);
v_val_1030_ = lean_ctor_get(v___y_1022_, 0);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___y_1022_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1032_ = v___y_1022_;
v_isShared_1033_ = v_isSharedCheck_1037_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_val_1030_);
lean_dec(v___y_1022_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1037_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1035_; 
if (v_isShared_1033_ == 0)
{
v___x_1035_ = v___x_1032_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_val_1030_);
v___x_1035_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
v___y_986_ = v___y_1018_;
v___y_987_ = v_a_1029_;
v___y_988_ = v_a_1028_;
v___y_989_ = v___x_1035_;
goto v___jp_985_;
}
}
}
else
{
lean_object* v_a_1025_; lean_object* v_a_1026_; lean_object* v___x_1027_; 
v_a_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1025_);
v_a_1026_ = lean_ctor_get(v___x_1024_, 1);
lean_inc(v_a_1026_);
lean_dec_ref_known(v___x_1024_, 2);
v___x_1027_ = lean_box(0);
v___y_986_ = v___y_1018_;
v___y_987_ = v_a_1026_;
v___y_988_ = v_a_1025_;
v___y_989_ = v___x_1027_;
goto v___jp_985_;
}
}
else
{
lean_dec(v___y_1022_);
return v___x_1024_;
}
}
v___jp_1038_:
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_box(0);
v___y_1018_ = v___y_1039_;
v___y_1019_ = v___y_1040_;
v___y_1020_ = v___y_1041_;
v___y_1021_ = v___y_1042_;
v___y_1022_ = v___y_1043_;
v___y_1023_ = v___x_1044_;
goto v___jp_1017_;
}
}
v___jp_985_:
{
lean_object* v___x_990_; 
v___x_990_ = l_Lean_Fmt_fmt_x3f(v___y_989_, v___y_986_, v___y_987_);
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1010_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
v_a_992_ = lean_ctor_get(v___x_990_, 1);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_990_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_994_ = v___x_990_;
v_isShared_995_ = v_isSharedCheck_1010_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_inc(v_a_991_);
lean_dec(v___x_990_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1010_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
uint8_t v___x_996_; 
v___x_996_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_991_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Fmt_getStructInstFieldDecl_x3f(v_a_991_);
if (lean_obj_tag(v___x_997_) == 1)
{
lean_object* v_val_998_; lean_object* v___x_999_; lean_object* v___x_1001_; 
v_val_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v___x_997_, 1);
v___x_999_ = lean_apply_1(v_val_998_, v___y_988_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 0, v___x_999_);
v___x_1001_ = v___x_994_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_999_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_a_992_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
else
{
lean_object* v___x_1003_; lean_object* v___x_1005_; 
lean_dec(v___x_997_);
lean_dec_ref(v___y_988_);
v___x_1003_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_995_ == 0)
{
lean_ctor_set_tag(v___x_994_, 1);
lean_ctor_set(v___x_994_, 0, v___x_1003_);
v___x_1005_ = v___x_994_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_1003_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_a_992_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
else
{
lean_object* v___x_1008_; 
lean_dec(v_a_991_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 0, v___y_988_);
v___x_1008_ = v___x_994_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___y_988_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_a_992_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
else
{
lean_dec_ref(v___y_988_);
return v___x_990_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtStructInstField___boxed(lean_object* v_x_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_Fmt_fmtStructInstField(v_x_1092_, v_a_1093_, v_a_1094_);
lean_dec_ref(v_a_1093_);
return v_res_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1(){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1102_ = l_Lean_Fmt_fmtAttribute;
v___x_1103_ = ((lean_object*)(l_Lean_Fmt_fmtStructInstField___closed__1));
v___x_1104_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___closed__1));
v___x_1105_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtStructInstField___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1102_, v___x_1103_, v___x_1104_, v___x_1105_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___boxed(lean_object* v_a_1108_){
_start:
{
lean_object* v_res_1109_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1();
v_res_1109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1109_, 0, _res.v0);
}
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq1Indented(lean_object* v_x_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1121_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq1Indented___closed__2));
lean_inc(v_x_1118_);
v___x_1122_ = l_Lean_Syntax_isOfKind(v_x_1118_, v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
lean_dec(v_x_1118_);
v___x_1123_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
lean_ctor_set(v___x_1124_, 1, v_a_1120_);
return v___x_1124_;
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v_tactics_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = l_Lean_Syntax_getArg(v_x_1118_, v___x_1125_);
lean_dec(v_x_1118_);
v___x_1127_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq1Indented___closed__3));
v_tactics_1128_ = l_Lean_Syntax_getArgs(v___x_1126_);
lean_dec(v___x_1126_);
v___x_1129_ = lean_box(0);
v___x_1130_ = l_Lean_Fmt_fmtSeq___redArg(v___x_1127_, v_tactics_1128_, v___x_1129_, v_a_1119_, v_a_1120_);
lean_dec_ref(v_tactics_1128_);
return v___x_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq1Indented___boxed(lean_object* v_x_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l_Lean_Fmt_fmtTacticSeq1Indented(v_x_1131_, v_a_1132_, v_a_1133_);
lean_dec_ref(v_a_1132_);
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1(){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1141_ = l_Lean_Fmt_fmtAttribute;
v___x_1142_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq1Indented___closed__2));
v___x_1143_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___closed__1));
v___x_1144_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticSeq1Indented___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1141_, v___x_1142_, v___x_1143_, v___x_1144_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___boxed(lean_object* v_a_1147_){
_start:
{
lean_object* v_res_1148_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1();
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeqBracketed(lean_object* v_x_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v___x_1158_; uint8_t v___x_1159_; 
v___x_1158_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeqBracketed___closed__1));
lean_inc(v_x_1155_);
v___x_1159_ = l_Lean_Syntax_isOfKind(v_x_1155_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
lean_dec(v_x_1155_);
v___x_1160_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v_a_1157_);
return v___x_1161_;
}
else
{
lean_object* v___x_1162_; lean_object* v_lbTk_1163_; lean_object* v___x_1164_; 
v___x_1162_ = lean_unsigned_to_nat(0u);
v_lbTk_1163_ = l_Lean_Syntax_getArg(v_x_1155_, v___x_1162_);
v___x_1164_ = l_Lean_Fmt_fmt(v_lbTk_1163_, v_a_1156_, v_a_1157_);
if (lean_ptr_tag(v___x_1164_) == 0)
{
lean_object* v_a_1165_; lean_object* v_a_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v_tactics_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v_a_1165_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_a_1165_);
v_a_1166_ = lean_ctor_get(v___x_1164_, 1);
lean_inc(v_a_1166_);
lean_dec_ref_known(v___x_1164_, 2);
v___x_1167_ = lean_unsigned_to_nat(1u);
v___x_1168_ = l_Lean_Syntax_getArg(v_x_1155_, v___x_1167_);
v___x_1169_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq1Indented___closed__3));
v_tactics_1170_ = l_Lean_Syntax_getArgs(v___x_1168_);
lean_dec(v___x_1168_);
v___x_1171_ = lean_box(0);
v___x_1172_ = l_Lean_Fmt_fmtSeq___redArg(v___x_1169_, v_tactics_1170_, v___x_1171_, v_a_1156_, v_a_1166_);
lean_dec_ref(v_tactics_1170_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; lean_object* v_a_1174_; lean_object* v___x_1175_; lean_object* v_rbTk_1176_; lean_object* v___x_1177_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_a_1173_);
v_a_1174_ = lean_ctor_get(v___x_1172_, 1);
lean_inc(v_a_1174_);
lean_dec_ref_known(v___x_1172_, 2);
v___x_1175_ = lean_unsigned_to_nat(2u);
v_rbTk_1176_ = l_Lean_Syntax_getArg(v_x_1155_, v___x_1175_);
lean_dec(v_x_1155_);
v___x_1177_ = l_Lean_Fmt_fmt(v_rbTk_1176_, v_a_1156_, v_a_1174_);
if (lean_ptr_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v_a_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1190_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
v_a_1179_ = lean_ctor_get(v___x_1177_, 1);
v_isSharedCheck_1190_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1181_ = v___x_1177_;
v_isShared_1182_ = v_isSharedCheck_1190_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_a_1179_);
lean_inc(v_a_1178_);
lean_dec(v___x_1177_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1190_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1188_; 
v___x_1183_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_1184_ = 1;
v___x_1185_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_1185_, 0, v___x_1183_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*1, v___x_1159_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*1 + 1, v___x_1184_);
v___x_1186_ = l_Lean_Fmt_Layouts_bracketed(v_a_1165_, v_a_1173_, v_a_1178_, v___x_1185_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v___x_1186_);
v___x_1188_ = v___x_1181_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___x_1186_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_a_1179_);
v___x_1188_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
return v___x_1188_;
}
}
}
else
{
lean_dec(v_a_1173_);
lean_dec(v_a_1165_);
return v___x_1177_;
}
}
else
{
lean_dec(v_a_1165_);
lean_dec(v_x_1155_);
return v___x_1172_;
}
}
else
{
lean_dec(v_x_1155_);
return v___x_1164_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeqBracketed___boxed(lean_object* v_x_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Lean_Fmt_fmtTacticSeqBracketed(v_x_1191_, v_a_1192_, v_a_1193_);
lean_dec_ref(v_a_1192_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1(){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1201_ = l_Lean_Fmt_fmtAttribute;
v___x_1202_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeqBracketed___closed__1));
v___x_1203_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___closed__1));
v___x_1204_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticSeqBracketed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1201_, v___x_1202_, v___x_1203_, v___x_1204_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___boxed(lean_object* v_a_1207_){
_start:
{
lean_object* v_res_1208_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1();
v_res_1208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1208_, 0, _res.v0);
}
return v_res_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq(lean_object* v_x_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v___x_1218_; uint8_t v___x_1219_; 
v___x_1218_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq___closed__1));
lean_inc(v_x_1215_);
v___x_1219_ = l_Lean_Syntax_isOfKind(v_x_1215_, v___x_1218_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
lean_dec(v_x_1215_);
v___x_1220_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1220_);
lean_ctor_set(v___x_1221_, 1, v_a_1217_);
return v___x_1221_;
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1222_ = lean_unsigned_to_nat(0u);
v___x_1223_ = l_Lean_Syntax_getArg(v_x_1215_, v___x_1222_);
lean_dec(v_x_1215_);
v___x_1224_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq1Indented___closed__2));
lean_inc(v___x_1223_);
v___x_1225_ = l_Lean_Syntax_isOfKind(v___x_1223_, v___x_1224_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1226_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeqBracketed___closed__1));
lean_inc(v___x_1223_);
v___x_1227_ = l_Lean_Syntax_isOfKind(v___x_1223_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; lean_object* v___x_1229_; 
lean_dec(v___x_1223_);
v___x_1228_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1229_, 0, v___x_1228_);
lean_ctor_set(v___x_1229_, 1, v_a_1217_);
return v___x_1229_;
}
else
{
lean_object* v___x_1230_; 
v___x_1230_ = l_Lean_Fmt_fmt(v___x_1223_, v_a_1216_, v_a_1217_);
return v___x_1230_;
}
}
else
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_Fmt_fmt(v___x_1223_, v_a_1216_, v_a_1217_);
return v___x_1231_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticSeq___boxed(lean_object* v_x_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_Fmt_fmtTacticSeq(v_x_1232_, v_a_1233_, v_a_1234_);
lean_dec_ref(v_a_1233_);
return v_res_1235_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1(){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1242_ = l_Lean_Fmt_fmtAttribute;
v___x_1243_ = ((lean_object*)(l_Lean_Fmt_fmtTacticSeq___closed__1));
v___x_1244_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___closed__1));
v___x_1245_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticSeq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1242_, v___x_1243_, v___x_1244_, v___x_1245_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___boxed(lean_object* v_a_1248_){
_start:
{
lean_object* v_res_1249_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1();
v_res_1249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1249_, 0, _res.v0);
}
return v_res_1249_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtHole___regBuiltin_Lean_Fmt_fmtHole__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtSyntheticHole___regBuiltin_Lean_Fmt_fmtSyntheticHole__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtOmission___regBuiltin_Lean_Fmt_fmtOmission__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtExplicitBinder___regBuiltin_Lean_Fmt_fmtExplicitBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtImplicitBinder___regBuiltin_Lean_Fmt_fmtImplicitBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStrictImplicitBinder___regBuiltin_Lean_Fmt_fmtStrictImplicitBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtInstBinder___regBuiltin_Lean_Fmt_fmtInstBinder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstArrayRef___regBuiltin_Lean_Fmt_fmtStructInstArrayRef__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstLVal___regBuiltin_Lean_Fmt_fmtStructInstLVal__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtStructInstField___regBuiltin_Lean_Fmt_fmtStructInstField__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq1Indented___regBuiltin_Lean_Fmt_fmtTacticSeq1Indented__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeqBracketed___regBuiltin_Lean_Fmt_fmtTacticSeqBracketed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Term_Basic_0__Lean_Fmt_fmtTacticSeq___regBuiltin_Lean_Fmt_fmtTacticSeq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Term_Basic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
