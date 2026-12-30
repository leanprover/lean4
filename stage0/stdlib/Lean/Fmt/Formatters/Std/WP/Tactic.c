// Lean compiler output
// Module: Lean.Fmt.Formatters.Std.WP.Tactic
// Imports: public import Lean.Fmt.FmtM.Basic meta import Std.WP.Tactic import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_tacticOptConfigItems___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_Layouts_alt(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedAlts(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedCollection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_aligned(lean_object*);
lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
static const lean_string_object l_Lean_Fmt_fmtSpecAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtSpecAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtSpecAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtSpecAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtSpecAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtSpecAttr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtSpecAttr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "spec"};
static const lean_object* l_Lean_Fmt_fmtSpecAttr___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtSpecAttr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(108, 37, 203, 230, 106, 254, 64, 102)}};
static const lean_object* l_Lean_Fmt_fmtSpecAttr___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtSpecAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 191, 64, 219, 28, 55, 8, 150)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInvariantAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtInvariantAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "invariantDotAlt"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__1_value),LEAN_SCALAR_PTR_LITERAL(174, 218, 225, 197, 89, 244, 133, 64)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtInvariantAlt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "invariantCaseAlt"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__3_value),LEAN_SCALAR_PTR_LITERAL(163, 146, 32, 128, 83, 151, 179, 6)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtInvariantAlt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caseArg"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__5_value),LEAN_SCALAR_PTR_LITERAL(151, 119, 254, 229, 232, 21, 225, 201)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtInvariantAlt___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cdotTk"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlt___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__7_value),LEAN_SCALAR_PTR_LITERAL(117, 126, 44, 217, 38, 3, 69, 145)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlt___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInvariantAlts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invariantAlts"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlts___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 41, 254, 250, 50, 69, 99, 10)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlts___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtInvariantAlts___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "invariantsKW"};
static const lean_object* l_Lean_Fmt_fmtInvariantAlts___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtInvariantAlts___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__2_value),LEAN_SCALAR_PTR_LITERAL(113, 87, 251, 76, 123, 116, 93, 232)}};
static const lean_object* l_Lean_Fmt_fmtInvariantAlts___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtInvariantAlts___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlts___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtInvariantAlts"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 153, 119, 153, 254, 230, 4, 154)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtFrameAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "frameAlt"};
static const lean_object* l_Lean_Fmt_fmtFrameAlt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtFrameAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 154, 201, 239, 176, 247, 171, 168)}};
static const lean_object* l_Lean_Fmt_fmtFrameAlt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtFrameAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtFrameAlt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtFrameAlt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtFrameAlt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtFrameAlt___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFrameAlt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFrameAlt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtVCGenHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtVCGenHead___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCGenHead___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenHead(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenHead___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCGenSimpArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtVCGenSimpArgs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCGenSimpArgs___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCGenSimpArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtVCGenSimpArgs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCGenSimpArgs___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtVCGenSimpArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtVCGenSimpArgs___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtVCGenSimpArgs___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenSimpArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenSimpArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCGenDischargeGrind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "vcgenDischargeGrind"};
static const lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 199, 17, 154, 227, 108, 8, 170)}};
static const lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtVCGenDischargeGrind"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 30, 75, 37, 37, 242, 21, 125)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCGenDischargeTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "vcgenDischargeTactic"};
static const lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 78, 68, 156, 106, 197, 226, 93)}};
static const lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtVCGenDischargeTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 116, 54, 75, 102, 168, 77, 133)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenLike___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtVCGen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "vcgen"};
static const lean_object* l_Lean_Fmt_fmtVCGen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtVCGen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 196, 10, 243, 239, 189, 222, 13)}};
static const lean_object* l_Lean_Fmt_fmtVCGen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtVCGen___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtVCGen___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtVCGen___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtVCGen___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtVCGen___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtVCGen___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtVCGen___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtVCGen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 56, 122, 198, 123, 248, 163, 78)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindVCGen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Fmt_fmtGrindVCGen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtInvariantAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindVCGen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtVCGen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 229, 87, 15, 155, 212, 124, 96)}};
static const lean_object* l_Lean_Fmt_fmtGrindVCGen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindVCGen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindVCGen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindVCGen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindVCGen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSpecAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 181, 45, 109, 118, 26, 90, 188)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecAttr(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___y_16_; lean_object* v___y_17_; lean_object* v___y_18_; lean_object* v___y_19_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtSpecAttr___closed__4));
lean_inc(v_x_10_);
v___x_14_ = l_Lean_Syntax_isOfKind(v_x_10_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec(v_x_10_);
v___x_37_ = l_Lean_Fmt_Error_partialFormatter;
v___x_38_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v_a_12_);
return v___x_38_;
}
else
{
lean_object* v___x_39_; lean_object* v_specTk_40_; lean_object* v_prio_x3f_42_; lean_object* v___y_43_; lean_object* v___y_44_; lean_object* v___x_59_; lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_39_ = lean_unsigned_to_nat(0u);
v_specTk_40_ = l_Lean_Syntax_getArg(v_x_10_, v___x_39_);
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = l_Lean_Syntax_getArg(v_x_10_, v___x_59_);
lean_dec(v_x_10_);
v___x_61_ = l_Lean_Syntax_isNone(v___x_60_);
if (v___x_61_ == 0)
{
uint8_t v___x_62_; 
lean_inc(v___x_60_);
v___x_62_ = l_Lean_Syntax_matchesNull(v___x_60_, v___x_59_);
if (v___x_62_ == 0)
{
lean_object* v___x_63_; lean_object* v___x_64_; 
lean_dec(v___x_60_);
lean_dec(v_specTk_40_);
v___x_63_ = l_Lean_Fmt_Error_partialFormatter;
v___x_64_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v_a_12_);
return v___x_64_;
}
else
{
lean_object* v_prio_x3f_65_; lean_object* v___x_66_; 
v_prio_x3f_65_ = l_Lean_Syntax_getArg(v___x_60_, v___x_39_);
lean_dec(v___x_60_);
v___x_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_66_, 0, v_prio_x3f_65_);
v_prio_x3f_42_ = v___x_66_;
v___y_43_ = v_a_11_;
v___y_44_ = v_a_12_;
goto v___jp_41_;
}
}
else
{
lean_object* v___x_67_; 
lean_dec(v___x_60_);
v___x_67_ = lean_box(0);
v_prio_x3f_42_ = v___x_67_;
v___y_43_ = v_a_11_;
v___y_44_ = v_a_12_;
goto v___jp_41_;
}
v___jp_41_:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Fmt_fmt(v_specTk_40_, v___y_43_, v___y_44_);
if (lean_ptr_tag(v___x_45_) == 0)
{
if (!lean_is_scalar(v_prio_x3f_42_))
{
lean_object* v_a_49_; lean_object* v_a_50_; lean_object* v_val_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_58_; 
v_a_49_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_a_49_);
v_a_50_ = lean_ctor_get(v___x_45_, 1);
lean_inc(v_a_50_);
lean_dec_ref_known(v___x_45_, 2);
v_val_51_ = lean_ctor_get(v_prio_x3f_42_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v_prio_x3f_42_);
if (v_isSharedCheck_58_ == 0)
{
v___x_53_ = v_prio_x3f_42_;
v_isShared_54_ = v_isSharedCheck_58_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_val_51_);
lean_dec(v_prio_x3f_42_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_58_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v___x_56_; 
if (v_isShared_54_ == 0)
{
v___x_56_ = v___x_53_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v_val_51_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
v___y_16_ = v_a_50_;
v___y_17_ = v_a_49_;
v___y_18_ = v___y_43_;
v___y_19_ = v___x_56_;
goto v___jp_15_;
}
}
}
else
{
lean_object* v_a_46_; lean_object* v_a_47_; lean_object* v___x_48_; 
v_a_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_a_46_);
v_a_47_ = lean_ctor_get(v___x_45_, 1);
lean_inc(v_a_47_);
lean_dec_ref_known(v___x_45_, 2);
v___x_48_ = lean_box(0);
v___y_16_ = v_a_47_;
v___y_17_ = v_a_46_;
v___y_18_ = v___y_43_;
v___y_19_ = v___x_48_;
goto v___jp_15_;
}
}
else
{
lean_dec(v_prio_x3f_42_);
return v___x_45_;
}
}
}
v___jp_15_:
{
lean_object* v___x_20_; 
v___x_20_ = l_Lean_Fmt_fmt_x3f(v___y_19_, v___y_18_, v___y_16_);
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_36_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
v_a_22_ = lean_ctor_get(v___x_20_, 1);
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_20_);
if (v_isSharedCheck_36_ == 0)
{
v___x_24_ = v___x_20_;
v_isShared_25_ = v_isSharedCheck_36_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_inc(v_a_21_);
lean_dec(v___x_20_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_36_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v___x_26_ = lean_unsigned_to_nat(2u);
v___x_27_ = lean_mk_empty_array_with_capacity(v___x_26_);
v___x_28_ = lean_array_push(v___x_27_, v___y_17_);
v___x_29_ = lean_array_push(v___x_28_, v_a_21_);
v___x_30_ = 0;
v___x_31_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_31_, 0, v___x_14_);
lean_ctor_set_uint8(v___x_31_, 1, v___x_30_);
lean_ctor_set_uint8(v___x_31_, 2, v___x_30_);
lean_ctor_set_uint8(v___x_31_, 3, v___x_30_);
v___x_32_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_29_, v___x_31_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 0, v___x_32_);
v___x_34_ = v___x_24_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v___x_32_);
lean_ctor_set(v_reuseFailAlloc_35_, 1, v_a_22_);
v___x_34_ = v_reuseFailAlloc_35_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
return v___x_34_;
}
}
}
else
{
lean_dec_ref(v___y_17_);
return v___x_20_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSpecAttr___boxed(lean_object* v_x_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_Fmt_fmtSpecAttr(v_x_68_, v_a_69_, v_a_70_);
lean_dec_ref(v_a_69_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1(){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_79_ = l_Lean_Fmt_fmtAttribute;
v___x_80_ = ((lean_object*)(l_Lean_Fmt_fmtSpecAttr___closed__4));
v___x_81_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___closed__2));
v___x_82_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSpecAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_79_, v___x_80_, v___x_81_, v___x_82_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___boxed(lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1();
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlt(lean_object* v_x_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_113_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlt___closed__2));
lean_inc(v_x_110_);
v___x_114_ = l_Lean_Syntax_isOfKind(v_x_110_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_115_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlt___closed__4));
lean_inc(v_x_110_);
v___x_116_ = l_Lean_Syntax_isOfKind(v_x_110_, v___x_115_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; lean_object* v___x_118_; 
lean_dec(v_x_110_);
v___x_117_ = l_Lean_Fmt_Error_partialFormatter;
v___x_118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v_a_112_);
return v___x_118_;
}
else
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = l_Lean_Syntax_getArg(v_x_110_, v___x_119_);
v___x_121_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlt___closed__6));
lean_inc(v___x_120_);
v___x_122_ = l_Lean_Syntax_isOfKind(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
lean_dec(v___x_120_);
lean_dec(v_x_110_);
v___x_123_ = l_Lean_Fmt_Error_partialFormatter;
v___x_124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
lean_ctor_set(v___x_124_, 1, v_a_112_);
return v___x_124_;
}
else
{
lean_object* v___x_125_; lean_object* v_pipeTk_126_; lean_object* v___x_127_; 
v___x_125_ = lean_unsigned_to_nat(0u);
v_pipeTk_126_ = l_Lean_Syntax_getArg(v_x_110_, v___x_125_);
v___x_127_ = l_Lean_Fmt_fmt(v_pipeTk_126_, v_a_111_, v_a_112_);
if (lean_ptr_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; lean_object* v_a_129_; lean_object* v___x_130_; 
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_128_);
v_a_129_ = lean_ctor_get(v___x_127_, 1);
lean_inc(v_a_129_);
lean_dec_ref_known(v___x_127_, 2);
v___x_130_ = l_Lean_Fmt_fmt(v___x_120_, v_a_111_, v_a_129_);
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v_a_132_; lean_object* v___x_133_; lean_object* v_arrowTk_134_; lean_object* v___x_135_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
v_a_132_ = lean_ctor_get(v___x_130_, 1);
lean_inc(v_a_132_);
lean_dec_ref_known(v___x_130_, 2);
v___x_133_ = lean_unsigned_to_nat(2u);
v_arrowTk_134_ = l_Lean_Syntax_getArg(v_x_110_, v___x_133_);
v___x_135_ = l_Lean_Fmt_fmt(v_arrowTk_134_, v_a_111_, v_a_132_);
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v_a_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
v_a_137_ = lean_ctor_get(v___x_135_, 1);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_135_, 2);
v___x_138_ = lean_unsigned_to_nat(3u);
v___x_139_ = l_Lean_Syntax_getArg(v_x_110_, v___x_138_);
lean_dec(v_x_110_);
v___x_140_ = l_Lean_Fmt_fmt(v___x_139_, v_a_111_, v_a_137_);
if (lean_ptr_tag(v___x_140_) == 0)
{
lean_object* v_a_141_; lean_object* v_a_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_157_; 
v_a_141_ = lean_ctor_get(v___x_140_, 0);
v_a_142_ = lean_ctor_get(v___x_140_, 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_157_ == 0)
{
v___x_144_ = v___x_140_;
v_isShared_145_ = v_isSharedCheck_157_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_a_142_);
lean_inc(v_a_141_);
lean_dec(v___x_140_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_157_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_146_ = lean_mk_empty_array_with_capacity(v___x_133_);
v___x_147_ = lean_array_push(v___x_146_, v_a_128_);
v___x_148_ = lean_array_push(v___x_147_, v_a_131_);
v___x_149_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_148_);
lean_dec_ref(v___x_148_);
v___x_150_ = l_Lean_Fmt_TaggedDoc_nested(v___x_149_);
v___x_151_ = lean_mk_empty_array_with_capacity(v___x_119_);
v___x_152_ = lean_array_push(v___x_151_, v___x_150_);
v___x_153_ = l_Lean_Fmt_Layouts_alt(v___x_152_, v_a_136_, v_a_141_, v___x_114_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 0, v___x_153_);
v___x_155_ = v___x_144_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_a_142_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
else
{
lean_object* v_a_158_; lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_166_; 
lean_dec(v_a_136_);
lean_dec(v_a_131_);
lean_dec(v_a_128_);
v_a_158_ = lean_ctor_get(v___x_140_, 0);
v_a_159_ = lean_ctor_get(v___x_140_, 1);
v_isSharedCheck_166_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_166_ == 0)
{
v___x_161_ = v___x_140_;
v_isShared_162_ = v_isSharedCheck_166_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_inc(v_a_158_);
lean_dec(v___x_140_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_166_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_164_; 
if (v_isShared_162_ == 0)
{
v___x_164_ = v___x_161_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_a_158_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_a_159_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
}
else
{
lean_object* v_a_167_; lean_object* v_a_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_175_; 
lean_dec(v_a_131_);
lean_dec(v_a_128_);
lean_dec(v_x_110_);
v_a_167_ = lean_ctor_get(v___x_135_, 0);
v_a_168_ = lean_ctor_get(v___x_135_, 1);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_175_ == 0)
{
v___x_170_ = v___x_135_;
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_a_168_);
lean_inc(v_a_167_);
lean_dec(v___x_135_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_173_; 
if (v_isShared_171_ == 0)
{
v___x_173_ = v___x_170_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_167_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_a_168_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
else
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_184_; 
lean_dec(v_a_128_);
lean_dec(v_x_110_);
v_a_176_ = lean_ctor_get(v___x_130_, 0);
v_a_177_ = lean_ctor_get(v___x_130_, 1);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_184_ == 0)
{
v___x_179_ = v___x_130_;
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_inc(v_a_176_);
lean_dec(v___x_130_);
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
else
{
lean_object* v_a_185_; lean_object* v_a_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_193_; 
lean_dec(v___x_120_);
lean_dec(v_x_110_);
v_a_185_ = lean_ctor_get(v___x_127_, 0);
v_a_186_ = lean_ctor_get(v___x_127_, 1);
v_isSharedCheck_193_ = !lean_is_exclusive(v___x_127_);
if (v_isSharedCheck_193_ == 0)
{
v___x_188_ = v___x_127_;
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_a_186_);
lean_inc(v_a_185_);
lean_dec(v___x_127_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_191_; 
if (v_isShared_189_ == 0)
{
v___x_191_ = v___x_188_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_a_185_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_a_186_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
}
}
else
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_194_ = lean_unsigned_to_nat(0u);
v___x_195_ = l_Lean_Syntax_getArg(v_x_110_, v___x_194_);
v___x_196_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlt___closed__8));
lean_inc(v___x_195_);
v___x_197_ = l_Lean_Syntax_isOfKind(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec(v___x_195_);
lean_dec(v_x_110_);
v___x_198_ = l_Lean_Fmt_Error_partialFormatter;
v___x_199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
lean_ctor_set(v___x_199_, 1, v_a_112_);
return v___x_199_;
}
else
{
lean_object* v_cdotTk_200_; lean_object* v___x_201_; 
v_cdotTk_200_ = l_Lean_Syntax_getArg(v___x_195_, v___x_194_);
lean_dec(v___x_195_);
v___x_201_ = l_Lean_Fmt_fmt(v_cdotTk_200_, v_a_111_, v_a_112_);
if (lean_ptr_tag(v___x_201_) == 0)
{
lean_object* v_a_202_; lean_object* v_a_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v_a_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc(v_a_202_);
v_a_203_ = lean_ctor_get(v___x_201_, 1);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_201_, 2);
v___x_204_ = lean_unsigned_to_nat(1u);
v___x_205_ = l_Lean_Syntax_getArg(v_x_110_, v___x_204_);
lean_dec(v_x_110_);
v___x_206_ = l_Lean_Fmt_fmt(v___x_205_, v_a_111_, v_a_203_);
if (lean_ptr_tag(v___x_206_) == 0)
{
lean_object* v_a_207_; lean_object* v_a_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_227_; 
v_a_207_ = lean_ctor_get(v___x_206_, 0);
v_a_208_ = lean_ctor_get(v___x_206_, 1);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_227_ == 0)
{
v___x_210_ = v___x_206_;
v_isShared_211_ = v_isSharedCheck_227_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_a_208_);
lean_inc(v_a_207_);
lean_dec(v___x_206_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_227_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_212_ = l_Lean_Fmt_TaggedDoc_aligned(v_a_207_);
v___x_213_ = lean_unsigned_to_nat(2u);
v___x_214_ = lean_mk_empty_array_with_capacity(v___x_213_);
v___x_215_ = lean_array_push(v___x_214_, v_a_202_);
v___x_216_ = lean_array_push(v___x_215_, v___x_212_);
v___x_217_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_216_);
lean_dec_ref(v___x_216_);
v___x_218_ = l_Lean_Fmt_TaggedDoc_nested(v___x_217_);
v___x_219_ = lean_mk_empty_array_with_capacity(v___x_204_);
v___x_220_ = lean_array_push(v___x_219_, v___x_218_);
v___x_221_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_222_ = 0;
v___x_223_ = l_Lean_Fmt_Layouts_alt(v___x_220_, v___x_221_, v___x_221_, v___x_222_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___x_223_);
v___x_225_ = v___x_210_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_a_208_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
}
else
{
lean_object* v_a_228_; lean_object* v_a_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_236_; 
lean_dec(v_a_202_);
v_a_228_ = lean_ctor_get(v___x_206_, 0);
v_a_229_ = lean_ctor_get(v___x_206_, 1);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_236_ == 0)
{
v___x_231_ = v___x_206_;
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_a_229_);
lean_inc(v_a_228_);
lean_dec(v___x_206_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_234_; 
if (v_isShared_232_ == 0)
{
v___x_234_ = v___x_231_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_a_228_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_a_229_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
}
else
{
lean_object* v_a_237_; lean_object* v_a_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_245_; 
lean_dec(v_x_110_);
v_a_237_ = lean_ctor_get(v___x_201_, 0);
v_a_238_ = lean_ctor_get(v___x_201_, 1);
v_isSharedCheck_245_ = !lean_is_exclusive(v___x_201_);
if (v_isSharedCheck_245_ == 0)
{
v___x_240_ = v___x_201_;
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_a_238_);
lean_inc(v_a_237_);
lean_dec(v___x_201_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_243_; 
if (v_isShared_241_ == 0)
{
v___x_243_ = v___x_240_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_a_237_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_a_238_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlt___boxed(lean_object* v_x_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Lean_Fmt_fmtInvariantAlt(v_x_246_, v_a_247_, v_a_248_);
lean_dec_ref(v_a_247_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0(size_t v_sz_250_, size_t v_i_251_, lean_object* v_bs_252_){
_start:
{
uint8_t v___x_253_; 
v___x_253_ = lean_usize_dec_lt(v_i_251_, v_sz_250_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v_bs_252_);
return v___x_254_;
}
else
{
lean_object* v_v_255_; lean_object* v___x_256_; lean_object* v_bs_x27_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; 
v_v_255_ = lean_array_uget(v_bs_252_, v_i_251_);
v___x_256_ = lean_unsigned_to_nat(0u);
v_bs_x27_257_ = lean_array_uset(v_bs_252_, v_i_251_, v___x_256_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_251_, v___x_258_);
v___x_260_ = lean_array_uset(v_bs_x27_257_, v_i_251_, v_v_255_);
v_i_251_ = v___x_259_;
v_bs_252_ = v___x_260_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0___boxed(lean_object* v_sz_262_, lean_object* v_i_263_, lean_object* v_bs_264_){
_start:
{
size_t v_sz_boxed_265_; size_t v_i_boxed_266_; lean_object* v_res_267_; 
v_sz_boxed_265_ = lean_unbox_usize(v_sz_262_);
lean_dec(v_sz_262_);
v_i_boxed_266_ = lean_unbox_usize(v_i_263_);
lean_dec(v_i_263_);
v_res_267_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0(v_sz_boxed_265_, v_i_boxed_266_, v_bs_264_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1(size_t v_sz_268_, size_t v_i_269_, lean_object* v_bs_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
uint8_t v___x_273_; 
v___x_273_ = lean_usize_dec_lt(v_i_269_, v_sz_268_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
v___x_274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_274_, 0, v_bs_270_);
lean_ctor_set(v___x_274_, 1, v___y_272_);
return v___x_274_;
}
else
{
lean_object* v_v_275_; lean_object* v___x_276_; 
v_v_275_ = lean_array_uget_borrowed(v_bs_270_, v_i_269_);
lean_inc(v_v_275_);
v___x_276_ = l_Lean_Fmt_fmtInvariantAlt(v_v_275_, v___y_271_, v___y_272_);
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; lean_object* v_a_278_; lean_object* v___x_279_; lean_object* v_bs_x27_280_; size_t v___x_281_; size_t v___x_282_; lean_object* v___x_283_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_277_);
v_a_278_ = lean_ctor_get(v___x_276_, 1);
lean_inc(v_a_278_);
lean_dec_ref_known(v___x_276_, 2);
v___x_279_ = lean_unsigned_to_nat(0u);
v_bs_x27_280_ = lean_array_uset(v_bs_270_, v_i_269_, v___x_279_);
v___x_281_ = ((size_t)1ULL);
v___x_282_ = lean_usize_add(v_i_269_, v___x_281_);
v___x_283_ = lean_array_uset(v_bs_x27_280_, v_i_269_, v_a_277_);
v_i_269_ = v___x_282_;
v_bs_270_ = v___x_283_;
v___y_272_ = v_a_278_;
goto _start;
}
else
{
lean_object* v_a_285_; lean_object* v_a_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_293_; 
lean_dec_ref(v_bs_270_);
v_a_285_ = lean_ctor_get(v___x_276_, 0);
v_a_286_ = lean_ctor_get(v___x_276_, 1);
v_isSharedCheck_293_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_293_ == 0)
{
v___x_288_ = v___x_276_;
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_a_286_);
lean_inc(v_a_285_);
lean_dec(v___x_276_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_291_; 
if (v_isShared_289_ == 0)
{
v___x_291_ = v___x_288_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_a_285_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_a_286_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1___boxed(lean_object* v_sz_294_, lean_object* v_i_295_, lean_object* v_bs_296_, lean_object* v___y_297_, lean_object* v___y_298_){
_start:
{
size_t v_sz_boxed_299_; size_t v_i_boxed_300_; lean_object* v_res_301_; 
v_sz_boxed_299_ = lean_unbox_usize(v_sz_294_);
lean_dec(v_sz_294_);
v_i_boxed_300_ = lean_unbox_usize(v_i_295_);
lean_dec(v_i_295_);
v_res_301_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1(v_sz_boxed_299_, v_i_boxed_300_, v_bs_296_, v___y_297_, v___y_298_);
lean_dec_ref(v___y_297_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlts(lean_object* v_x_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlts___closed__1));
lean_inc(v_x_314_);
v___x_318_ = l_Lean_Syntax_isOfKind(v_x_314_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; 
lean_dec(v_x_314_);
v___x_319_ = l_Lean_Fmt_Error_partialFormatter;
v___x_320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v_a_316_);
return v___x_320_;
}
else
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = l_Lean_Syntax_getArg(v_x_314_, v___x_321_);
v___x_323_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlts___closed__3));
lean_inc(v___x_322_);
v___x_324_ = l_Lean_Syntax_isOfKind(v___x_322_, v___x_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___x_326_; 
lean_dec(v___x_322_);
lean_dec(v_x_314_);
v___x_325_ = l_Lean_Fmt_Error_partialFormatter;
v___x_326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v_a_316_);
return v___x_326_;
}
else
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; size_t v_sz_330_; size_t v___x_331_; lean_object* v___x_332_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = l_Lean_Syntax_getArg(v_x_314_, v___x_327_);
lean_dec(v_x_314_);
v___x_329_ = l_Lean_Syntax_getArgs(v___x_328_);
lean_dec(v___x_328_);
v_sz_330_ = lean_array_size(v___x_329_);
v___x_331_ = ((size_t)0ULL);
v___x_332_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__0(v_sz_330_, v___x_331_, v___x_329_);
if (!lean_is_scalar(v___x_332_))
{
lean_object* v_val_335_; lean_object* v___x_336_; 
v_val_335_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_val_335_);
lean_dec_ref_known(v___x_332_, 1);
v___x_336_ = l_Lean_Fmt_fmt(v___x_322_, v_a_315_, v_a_316_);
if (lean_ptr_tag(v___x_336_) == 0)
{
lean_object* v_a_337_; lean_object* v_a_338_; size_t v_sz_339_; lean_object* v___x_340_; 
v_a_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_a_337_);
v_a_338_ = lean_ctor_get(v___x_336_, 1);
lean_inc(v_a_338_);
lean_dec_ref_known(v___x_336_, 2);
v_sz_339_ = lean_array_size(v_val_335_);
v___x_340_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInvariantAlts_spec__1(v_sz_339_, v___x_331_, v_val_335_, v_a_315_, v_a_338_);
if (lean_ptr_tag(v___x_340_) == 0)
{
lean_object* v_a_341_; lean_object* v_a_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_351_; 
v_a_341_ = lean_ctor_get(v___x_340_, 0);
v_a_342_ = lean_ctor_get(v___x_340_, 1);
v_isSharedCheck_351_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_351_ == 0)
{
v___x_344_ = v___x_340_;
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_a_342_);
lean_inc(v_a_341_);
lean_dec(v___x_340_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
uint8_t v___x_346_; lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_346_ = 0;
v___x_347_ = l_Lean_Fmt_Layouts_keywordPrefixedAlts(v_a_337_, v_a_341_, v___x_346_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 0, v___x_347_);
v___x_349_ = v___x_344_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_a_342_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
else
{
lean_object* v_a_352_; lean_object* v_a_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_360_; 
lean_dec(v_a_337_);
v_a_352_ = lean_ctor_get(v___x_340_, 0);
v_a_353_ = lean_ctor_get(v___x_340_, 1);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_360_ == 0)
{
v___x_355_ = v___x_340_;
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_a_353_);
lean_inc(v_a_352_);
lean_dec(v___x_340_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_358_; 
if (v_isShared_356_ == 0)
{
v___x_358_ = v___x_355_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_a_352_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_a_353_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
else
{
lean_dec(v_val_335_);
return v___x_336_;
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec(v___x_322_);
v___x_333_ = l_Lean_Fmt_Error_partialFormatter;
v___x_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v_a_316_);
return v___x_334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInvariantAlts___boxed(lean_object* v_x_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_Fmt_fmtInvariantAlts(v_x_361_, v_a_362_, v_a_363_);
lean_dec_ref(v_a_362_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1(){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_371_ = l_Lean_Fmt_fmtAttribute;
v___x_372_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlts___closed__1));
v___x_373_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___closed__1));
v___x_374_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInvariantAlts___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_371_, v___x_372_, v___x_373_, v___x_374_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___boxed(lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1();
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFrameAlt(lean_object* v_x_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_391_ = ((lean_object*)(l_Lean_Fmt_fmtFrameAlt___closed__1));
lean_inc(v_x_388_);
v___x_392_ = l_Lean_Syntax_isOfKind(v_x_388_, v___x_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; lean_object* v___x_394_; 
lean_dec(v_x_388_);
v___x_393_ = l_Lean_Fmt_Error_partialFormatter;
v___x_394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_394_, 0, v___x_393_);
lean_ctor_set(v___x_394_, 1, v_a_390_);
return v___x_394_;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = l_Lean_Syntax_getArg(v_x_388_, v___x_395_);
v___x_397_ = ((lean_object*)(l_Lean_Fmt_fmtFrameAlt___closed__3));
lean_inc(v___x_396_);
v___x_398_ = l_Lean_Syntax_isOfKind(v___x_396_, v___x_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; lean_object* v___x_400_; 
lean_dec(v___x_396_);
lean_dec(v_x_388_);
v___x_399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v_a_390_);
return v___x_400_;
}
else
{
lean_object* v___x_401_; lean_object* v_pipeTk_402_; lean_object* v___x_403_; 
v___x_401_ = lean_unsigned_to_nat(0u);
v_pipeTk_402_ = l_Lean_Syntax_getArg(v_x_388_, v___x_401_);
v___x_403_ = l_Lean_Fmt_fmt(v_pipeTk_402_, v_a_389_, v_a_390_);
if (lean_ptr_tag(v___x_403_) == 0)
{
lean_object* v_a_404_; lean_object* v_a_405_; lean_object* v___x_406_; 
v_a_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_a_404_);
v_a_405_ = lean_ctor_get(v___x_403_, 1);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_403_, 2);
v___x_406_ = l_Lean_Fmt_fmt(v___x_396_, v_a_389_, v_a_405_);
if (lean_ptr_tag(v___x_406_) == 0)
{
lean_object* v_a_407_; lean_object* v_a_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v_args_411_; lean_object* v___x_412_; 
v_a_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc(v_a_407_);
v_a_408_ = lean_ctor_get(v___x_406_, 1);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_406_, 2);
v___x_409_ = lean_unsigned_to_nat(2u);
v___x_410_ = l_Lean_Syntax_getArg(v_x_388_, v___x_409_);
v_args_411_ = l_Lean_Syntax_getArgs(v___x_410_);
lean_dec(v___x_410_);
v___x_412_ = l_Lean_Fmt_fmtArray___redArg(v_args_411_, v_a_389_, v_a_408_);
if (lean_ptr_tag(v___x_412_) == 0)
{
lean_object* v_a_413_; lean_object* v_a_414_; lean_object* v___x_415_; lean_object* v_arrowTk_416_; lean_object* v___x_417_; 
v_a_413_ = lean_ctor_get(v___x_412_, 0);
lean_inc(v_a_413_);
v_a_414_ = lean_ctor_get(v___x_412_, 1);
lean_inc(v_a_414_);
lean_dec_ref_known(v___x_412_, 2);
v___x_415_ = lean_unsigned_to_nat(3u);
v_arrowTk_416_ = l_Lean_Syntax_getArg(v_x_388_, v___x_415_);
v___x_417_ = l_Lean_Fmt_fmt(v_arrowTk_416_, v_a_389_, v_a_414_);
if (lean_ptr_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v_a_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_418_);
v_a_419_ = lean_ctor_get(v___x_417_, 1);
lean_inc(v_a_419_);
lean_dec_ref_known(v___x_417_, 2);
v___x_420_ = lean_unsigned_to_nat(4u);
v___x_421_ = l_Lean_Syntax_getArg(v_x_388_, v___x_420_);
lean_dec(v_x_388_);
v___x_422_ = l_Lean_Fmt_fmt(v___x_421_, v_a_389_, v_a_419_);
if (lean_ptr_tag(v___x_422_) == 0)
{
lean_object* v_a_423_; lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_444_; 
v_a_423_ = lean_ctor_get(v___x_422_, 0);
v_a_424_ = lean_ctor_get(v___x_422_, 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_444_ == 0)
{
v___x_426_ = v___x_422_;
v_isShared_427_ = v_isSharedCheck_444_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_inc(v_a_423_);
lean_dec(v___x_422_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_444_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_442_; 
v___x_428_ = lean_mk_empty_array_with_capacity(v___x_395_);
lean_inc_ref(v___x_428_);
v___x_429_ = lean_array_push(v___x_428_, v_a_407_);
v___x_430_ = l_Array_append___redArg(v___x_429_, v_a_413_);
lean_dec(v_a_413_);
v___x_431_ = 0;
v___x_432_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_432_, 0, v___x_398_);
lean_ctor_set_uint8(v___x_432_, 1, v___x_431_);
lean_ctor_set_uint8(v___x_432_, 2, v___x_431_);
lean_ctor_set_uint8(v___x_432_, 3, v___x_431_);
v___x_433_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_430_, v___x_432_);
v___x_434_ = lean_mk_empty_array_with_capacity(v___x_409_);
v___x_435_ = lean_array_push(v___x_434_, v_a_404_);
v___x_436_ = lean_array_push(v___x_435_, v___x_433_);
v___x_437_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_436_);
lean_dec_ref(v___x_436_);
v___x_438_ = l_Lean_Fmt_TaggedDoc_nested(v___x_437_);
v___x_439_ = lean_array_push(v___x_428_, v___x_438_);
v___x_440_ = l_Lean_Fmt_Layouts_alt(v___x_439_, v_a_418_, v_a_423_, v___x_431_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_440_);
v___x_442_ = v___x_426_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_440_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_a_424_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
return v___x_442_;
}
}
}
else
{
lean_object* v_a_445_; lean_object* v_a_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_453_; 
lean_dec(v_a_418_);
lean_dec(v_a_413_);
lean_dec(v_a_407_);
lean_dec(v_a_404_);
v_a_445_ = lean_ctor_get(v___x_422_, 0);
v_a_446_ = lean_ctor_get(v___x_422_, 1);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_453_ == 0)
{
v___x_448_ = v___x_422_;
v_isShared_449_ = v_isSharedCheck_453_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_a_446_);
lean_inc(v_a_445_);
lean_dec(v___x_422_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_453_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_451_; 
if (v_isShared_449_ == 0)
{
v___x_451_ = v___x_448_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v_a_445_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_a_446_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
}
else
{
lean_object* v_a_454_; lean_object* v_a_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_462_; 
lean_dec(v_a_413_);
lean_dec(v_a_407_);
lean_dec(v_a_404_);
lean_dec(v_x_388_);
v_a_454_ = lean_ctor_get(v___x_417_, 0);
v_a_455_ = lean_ctor_get(v___x_417_, 1);
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_462_ == 0)
{
v___x_457_ = v___x_417_;
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_a_455_);
lean_inc(v_a_454_);
lean_dec(v___x_417_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_460_; 
if (v_isShared_458_ == 0)
{
v___x_460_ = v___x_457_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_a_454_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_a_455_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
}
else
{
lean_object* v_a_463_; lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
lean_dec(v_a_407_);
lean_dec(v_a_404_);
lean_dec(v_x_388_);
v_a_463_ = lean_ctor_get(v___x_412_, 0);
v_a_464_ = lean_ctor_get(v___x_412_, 1);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_471_ == 0)
{
v___x_466_ = v___x_412_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_inc(v_a_463_);
lean_dec(v___x_412_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_463_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_a_464_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
else
{
lean_object* v_a_472_; lean_object* v_a_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_480_; 
lean_dec(v_a_404_);
lean_dec(v_x_388_);
v_a_472_ = lean_ctor_get(v___x_406_, 0);
v_a_473_ = lean_ctor_get(v___x_406_, 1);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_480_ == 0)
{
v___x_475_ = v___x_406_;
v_isShared_476_ = v_isSharedCheck_480_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_a_473_);
lean_inc(v_a_472_);
lean_dec(v___x_406_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_480_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_478_; 
if (v_isShared_476_ == 0)
{
v___x_478_ = v___x_475_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_a_472_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_a_473_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
}
}
else
{
lean_object* v_a_481_; lean_object* v_a_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_489_; 
lean_dec(v___x_396_);
lean_dec(v_x_388_);
v_a_481_ = lean_ctor_get(v___x_403_, 0);
v_a_482_ = lean_ctor_get(v___x_403_, 1);
v_isSharedCheck_489_ = !lean_is_exclusive(v___x_403_);
if (v_isSharedCheck_489_ == 0)
{
v___x_484_ = v___x_403_;
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_a_482_);
lean_inc(v_a_481_);
lean_dec(v___x_403_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_487_; 
if (v_isShared_485_ == 0)
{
v___x_487_ = v___x_484_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_481_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_a_482_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFrameAlt___boxed(lean_object* v_x_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_Fmt_fmtFrameAlt(v_x_490_, v_a_491_, v_a_492_);
lean_dec_ref(v_a_491_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0(size_t v_sz_494_, size_t v_i_495_, lean_object* v_bs_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
uint8_t v___x_499_; 
v___x_499_ = lean_usize_dec_lt(v_i_495_, v_sz_494_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; 
v___x_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_500_, 0, v_bs_496_);
lean_ctor_set(v___x_500_, 1, v___y_498_);
return v___x_500_;
}
else
{
lean_object* v_v_501_; lean_object* v___x_502_; 
v_v_501_ = lean_array_uget_borrowed(v_bs_496_, v_i_495_);
lean_inc(v_v_501_);
v___x_502_ = l_Lean_Fmt_fmt(v_v_501_, v___y_497_, v___y_498_);
if (lean_ptr_tag(v___x_502_) == 0)
{
lean_object* v_a_503_; lean_object* v_a_504_; lean_object* v___x_505_; lean_object* v_bs_x27_506_; size_t v___x_507_; size_t v___x_508_; lean_object* v___x_509_; 
v_a_503_ = lean_ctor_get(v___x_502_, 0);
lean_inc(v_a_503_);
v_a_504_ = lean_ctor_get(v___x_502_, 1);
lean_inc(v_a_504_);
lean_dec_ref_known(v___x_502_, 2);
v___x_505_ = lean_unsigned_to_nat(0u);
v_bs_x27_506_ = lean_array_uset(v_bs_496_, v_i_495_, v___x_505_);
v___x_507_ = ((size_t)1ULL);
v___x_508_ = lean_usize_add(v_i_495_, v___x_507_);
v___x_509_ = lean_array_uset(v_bs_x27_506_, v_i_495_, v_a_503_);
v_i_495_ = v___x_508_;
v_bs_496_ = v___x_509_;
v___y_498_ = v_a_504_;
goto _start;
}
else
{
lean_object* v_a_511_; lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_519_; 
lean_dec_ref(v_bs_496_);
v_a_511_ = lean_ctor_get(v___x_502_, 0);
v_a_512_ = lean_ctor_get(v___x_502_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_502_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_inc(v_a_511_);
lean_dec(v___x_502_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_a_511_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_a_512_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0___boxed(lean_object* v_sz_520_, lean_object* v_i_521_, lean_object* v_bs_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
size_t v_sz_boxed_525_; size_t v_i_boxed_526_; lean_object* v_res_527_; 
v_sz_boxed_525_ = lean_unbox_usize(v_sz_520_);
lean_dec(v_sz_520_);
v_i_boxed_526_ = lean_unbox_usize(v_i_521_);
lean_dec(v_i_521_);
v_res_527_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0(v_sz_boxed_525_, v_i_boxed_526_, v_bs_522_, v___y_523_, v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenHead(lean_object* v_vcgenTk_531_, lean_object* v_cfg_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_Fmt_fmt(v_vcgenTk_531_, v_a_533_, v_a_534_);
if (lean_ptr_tag(v___x_535_) == 0)
{
lean_object* v_a_536_; lean_object* v_a_537_; lean_object* v___x_538_; 
v_a_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_a_536_);
v_a_537_ = lean_ctor_get(v___x_535_, 1);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_535_, 2);
v___x_538_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_532_, v_a_537_);
if (lean_ptr_tag(v___x_538_) == 0)
{
lean_object* v_a_539_; lean_object* v_a_540_; size_t v_sz_541_; size_t v___x_542_; lean_object* v___x_543_; 
v_a_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_a_539_);
v_a_540_ = lean_ctor_get(v___x_538_, 1);
lean_inc(v_a_540_);
lean_dec_ref_known(v___x_538_, 2);
v_sz_541_ = lean_array_size(v_a_539_);
v___x_542_ = ((size_t)0ULL);
v___x_543_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenHead_spec__0(v_sz_541_, v___x_542_, v_a_539_, v_a_533_, v_a_540_);
if (lean_ptr_tag(v___x_543_) == 0)
{
lean_object* v_a_544_; lean_object* v_a_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_558_; 
v_a_544_ = lean_ctor_get(v___x_543_, 0);
v_a_545_ = lean_ctor_get(v___x_543_, 1);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_543_);
if (v_isSharedCheck_558_ == 0)
{
v___x_547_ = v___x_543_;
v_isShared_548_ = v_isSharedCheck_558_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_a_545_);
lean_inc(v_a_544_);
lean_dec(v___x_543_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_558_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_550_ = lean_mk_empty_array_with_capacity(v___x_549_);
v___x_551_ = lean_array_push(v___x_550_, v_a_536_);
v___x_552_ = l_Array_append___redArg(v___x_551_, v_a_544_);
lean_dec(v_a_544_);
v___x_553_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenHead___closed__0));
v___x_554_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_552_, v___x_553_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 0, v___x_554_);
v___x_556_ = v___x_547_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v___x_554_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v_a_545_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
else
{
lean_object* v_a_559_; lean_object* v_a_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_567_; 
lean_dec(v_a_536_);
v_a_559_ = lean_ctor_get(v___x_543_, 0);
v_a_560_ = lean_ctor_get(v___x_543_, 1);
v_isSharedCheck_567_ = !lean_is_exclusive(v___x_543_);
if (v_isSharedCheck_567_ == 0)
{
v___x_562_ = v___x_543_;
v_isShared_563_ = v_isSharedCheck_567_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_a_560_);
lean_inc(v_a_559_);
lean_dec(v___x_543_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_567_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_565_; 
if (v_isShared_563_ == 0)
{
v___x_565_ = v___x_562_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_a_559_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_a_560_);
v___x_565_ = v_reuseFailAlloc_566_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
return v___x_565_;
}
}
}
}
else
{
lean_object* v_a_568_; lean_object* v_a_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_576_; 
lean_dec(v_a_536_);
v_a_568_ = lean_ctor_get(v___x_538_, 0);
v_a_569_ = lean_ctor_get(v___x_538_, 1);
v_isSharedCheck_576_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_576_ == 0)
{
v___x_571_ = v___x_538_;
v_isShared_572_ = v_isSharedCheck_576_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_a_569_);
lean_inc(v_a_568_);
lean_dec(v___x_538_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_576_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_574_; 
if (v_isShared_572_ == 0)
{
v___x_574_ = v___x_571_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_a_568_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_a_569_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
}
}
else
{
lean_dec(v_cfg_532_);
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenHead___boxed(lean_object* v_vcgenTk_577_, lean_object* v_cfg_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Lean_Fmt_fmtVCGenHead(v_vcgenTk_577_, v_cfg_578_, v_a_579_, v_a_580_);
lean_dec_ref(v_a_579_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenSimpArgs(lean_object* v_lbTk_x3f_588_, lean_object* v_args_x3f_589_, lean_object* v_rbTk_x3f_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Lean_Fmt_fmt_x3f(v_lbTk_x3f_588_, v_a_591_, v_a_592_);
if (lean_ptr_tag(v___x_593_) == 0)
{
lean_object* v_a_594_; lean_object* v_a_595_; lean_object* v___x_596_; lean_object* v___y_598_; 
v_a_594_ = lean_ctor_get(v___x_593_, 0);
lean_inc(v_a_594_);
v_a_595_ = lean_ctor_get(v___x_593_, 1);
lean_inc(v_a_595_);
lean_dec_ref_known(v___x_593_, 2);
v___x_596_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__0));
if (!lean_is_scalar(v_args_x3f_589_))
{
lean_object* v_val_624_; 
v_val_624_ = lean_ctor_get(v_args_x3f_589_, 0);
lean_inc(v_val_624_);
lean_dec_ref_known(v_args_x3f_589_, 1);
v___y_598_ = v_val_624_;
goto v___jp_597_;
}
else
{
lean_object* v___x_623_; 
v___x_623_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__2));
v___y_598_ = v___x_623_;
goto v___jp_597_;
}
v___jp_597_:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_Fmt_fmtSepArray___redArg(v___y_598_, v_a_591_, v_a_595_);
if (lean_ptr_tag(v___x_599_) == 0)
{
lean_object* v_a_600_; lean_object* v_a_601_; lean_object* v___x_602_; 
v_a_600_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_a_600_);
v_a_601_ = lean_ctor_get(v___x_599_, 1);
lean_inc(v_a_601_);
lean_dec_ref_known(v___x_599_, 2);
v___x_602_ = l_Lean_Fmt_fmt_x3f(v_rbTk_x3f_590_, v_a_591_, v_a_601_);
if (lean_ptr_tag(v___x_602_) == 0)
{
lean_object* v_a_603_; lean_object* v_a_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_613_; 
v_a_603_ = lean_ctor_get(v___x_602_, 0);
v_a_604_ = lean_ctor_get(v___x_602_, 1);
v_isSharedCheck_613_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_613_ == 0)
{
v___x_606_ = v___x_602_;
v_isShared_607_ = v_isSharedCheck_613_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_a_604_);
lean_inc(v_a_603_);
lean_dec(v___x_602_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_613_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_608_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__1));
v___x_609_ = l_Lean_Fmt_Layouts_collection(v___x_596_, v_a_594_, v_a_600_, v_a_603_, v___x_608_);
lean_dec(v_a_600_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 0, v___x_609_);
v___x_611_ = v___x_606_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_a_604_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
else
{
lean_dec(v_a_600_);
lean_dec(v_a_594_);
return v___x_602_;
}
}
else
{
lean_object* v_a_614_; lean_object* v_a_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_622_; 
lean_dec(v_a_594_);
lean_dec(v_rbTk_x3f_590_);
v_a_614_ = lean_ctor_get(v___x_599_, 0);
v_a_615_ = lean_ctor_get(v___x_599_, 1);
v_isSharedCheck_622_ = !lean_is_exclusive(v___x_599_);
if (v_isSharedCheck_622_ == 0)
{
v___x_617_ = v___x_599_;
v_isShared_618_ = v_isSharedCheck_622_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_a_615_);
lean_inc(v_a_614_);
lean_dec(v___x_599_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_622_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_620_; 
if (v_isShared_618_ == 0)
{
v___x_620_ = v___x_617_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_a_614_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_a_615_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
}
}
else
{
lean_dec(v_rbTk_x3f_590_);
lean_dec(v_args_x3f_589_);
return v___x_593_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenSimpArgs___boxed(lean_object* v_lbTk_x3f_625_, lean_object* v_args_x3f_626_, lean_object* v_rbTk_x3f_627_, lean_object* v_a_628_, lean_object* v_a_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_Lean_Fmt_fmtVCGenSimpArgs(v_lbTk_x3f_625_, v_args_x3f_626_, v_rbTk_x3f_627_, v_a_628_, v_a_629_);
lean_dec_ref(v_a_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind(lean_object* v_x_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v___x_640_; uint8_t v___x_641_; 
v___x_640_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1));
lean_inc(v_x_637_);
v___x_641_ = l_Lean_Syntax_isOfKind(v_x_637_, v___x_640_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v_x_637_);
v___x_642_ = l_Lean_Fmt_Error_partialFormatter;
v___x_643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_642_);
lean_ctor_set(v___x_643_, 1, v_a_639_);
return v___x_643_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_644_ = lean_unsigned_to_nat(0u);
v___x_645_ = l_Lean_Syntax_getArg(v_x_637_, v___x_644_);
lean_dec(v_x_637_);
v___x_646_ = l_Lean_Fmt_fmt(v___x_645_, v_a_638_, v_a_639_);
return v___x_646_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeGrind___boxed(lean_object* v_x_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_Fmt_fmtVCGenDischargeGrind(v_x_647_, v_a_648_, v_a_649_);
lean_dec_ref(v_a_648_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1(){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_657_ = l_Lean_Fmt_fmtAttribute;
v___x_658_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenDischargeGrind___closed__1));
v___x_659_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___closed__1));
v___x_660_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtVCGenDischargeGrind___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_657_, v___x_658_, v___x_659_, v___x_660_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___boxed(lean_object* v_a_663_){
_start:
{
lean_object* v_res_664_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1();
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic(lean_object* v_x_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1));
lean_inc(v_x_671_);
v___x_675_ = l_Lean_Syntax_isOfKind(v_x_671_, v___x_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; lean_object* v___x_677_; 
lean_dec(v_x_671_);
v___x_676_ = l_Lean_Fmt_Error_partialFormatter;
v___x_677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
lean_ctor_set(v___x_677_, 1, v_a_673_);
return v___x_677_;
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_678_ = lean_unsigned_to_nat(0u);
v___x_679_ = l_Lean_Syntax_getArg(v_x_671_, v___x_678_);
lean_dec(v_x_671_);
v___x_680_ = l_Lean_Fmt_fmt(v___x_679_, v_a_672_, v_a_673_);
return v___x_680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenDischargeTactic___boxed(lean_object* v_x_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Lean_Fmt_fmtVCGenDischargeTactic(v_x_681_, v_a_682_, v_a_683_);
lean_dec_ref(v_a_682_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1(){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_691_ = l_Lean_Fmt_fmtAttribute;
v___x_692_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenDischargeTactic___closed__1));
v___x_693_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___closed__1));
v___x_694_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtVCGenDischargeTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_691_, v___x_692_, v___x_693_, v___x_694_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___boxed(lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1();
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0(size_t v_sz_699_, size_t v_i_700_, lean_object* v_bs_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = lean_usize_dec_lt(v_i_700_, v_sz_699_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; 
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v_bs_701_);
lean_ctor_set(v___x_705_, 1, v___y_703_);
return v___x_705_;
}
else
{
lean_object* v_v_706_; lean_object* v___x_707_; 
v_v_706_ = lean_array_uget_borrowed(v_bs_701_, v_i_700_);
lean_inc(v_v_706_);
v___x_707_ = l_Lean_Fmt_fmtFrameAlt(v_v_706_, v___y_702_, v___y_703_);
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v_a_709_; lean_object* v___x_710_; lean_object* v_bs_x27_711_; size_t v___x_712_; size_t v___x_713_; lean_object* v___x_714_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
v_a_709_ = lean_ctor_get(v___x_707_, 1);
lean_inc(v_a_709_);
lean_dec_ref_known(v___x_707_, 2);
v___x_710_ = lean_unsigned_to_nat(0u);
v_bs_x27_711_ = lean_array_uset(v_bs_701_, v_i_700_, v___x_710_);
v___x_712_ = ((size_t)1ULL);
v___x_713_ = lean_usize_add(v_i_700_, v___x_712_);
v___x_714_ = lean_array_uset(v_bs_x27_711_, v_i_700_, v_a_708_);
v_i_700_ = v___x_713_;
v_bs_701_ = v___x_714_;
v___y_703_ = v_a_709_;
goto _start;
}
else
{
lean_object* v_a_716_; lean_object* v_a_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_724_; 
lean_dec_ref(v_bs_701_);
v_a_716_ = lean_ctor_get(v___x_707_, 0);
v_a_717_ = lean_ctor_get(v___x_707_, 1);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_724_ == 0)
{
v___x_719_ = v___x_707_;
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_a_717_);
lean_inc(v_a_716_);
lean_dec(v___x_707_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
if (v_isShared_720_ == 0)
{
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_a_716_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_a_717_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0___boxed(lean_object* v_sz_725_, lean_object* v_i_726_, lean_object* v_bs_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
size_t v_sz_boxed_730_; size_t v_i_boxed_731_; lean_object* v_res_732_; 
v_sz_boxed_730_ = lean_unbox_usize(v_sz_725_);
lean_dec(v_sz_725_);
v_i_boxed_731_ = lean_unbox_usize(v_i_726_);
lean_dec(v_i_726_);
v_res_732_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0(v_sz_boxed_730_, v_i_boxed_731_, v_bs_727_, v___y_728_, v___y_729_);
lean_dec_ref(v___y_728_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenLike(lean_object* v_vcgenTk_733_, lean_object* v_cfg_734_, lean_object* v_lbTk_x3f_735_, lean_object* v_args_x3f_736_, lean_object* v_rbTk_x3f_737_, lean_object* v_untilTk_x3f_738_, lean_object* v_untilProgram_x3f_739_, lean_object* v_framesTk_x3f_740_, lean_object* v_frameAlts_741_, lean_object* v_invariantAlts_x3f_742_, lean_object* v_simpTk_x3f_743_, lean_object* v_simpLbTk_x3f_744_, lean_object* v_simpArgs_x3f_745_, lean_object* v_simpRbTk_x3f_746_, lean_object* v_withTk_x3f_747_, lean_object* v_discharge_x3f_748_, lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Lean_Fmt_fmtVCGenHead(v_vcgenTk_733_, v_cfg_734_, v_a_749_, v_a_750_);
if (lean_ptr_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; lean_object* v_a_753_; lean_object* v___x_754_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
lean_inc(v_a_752_);
v_a_753_ = lean_ctor_get(v___x_751_, 1);
lean_inc(v_a_753_);
lean_dec_ref_known(v___x_751_, 2);
v___x_754_ = l_Lean_Fmt_fmtVCGenSimpArgs(v_lbTk_x3f_735_, v_args_x3f_736_, v_rbTk_x3f_737_, v_a_749_, v_a_753_);
if (lean_ptr_tag(v___x_754_) == 0)
{
lean_object* v_a_755_; lean_object* v_a_756_; lean_object* v___x_757_; 
v_a_755_ = lean_ctor_get(v___x_754_, 0);
lean_inc(v_a_755_);
v_a_756_ = lean_ctor_get(v___x_754_, 1);
lean_inc(v_a_756_);
lean_dec_ref_known(v___x_754_, 2);
v___x_757_ = l_Lean_Fmt_fmt_x3f(v_untilTk_x3f_738_, v_a_749_, v_a_756_);
if (lean_ptr_tag(v___x_757_) == 0)
{
lean_object* v_a_758_; lean_object* v_a_759_; lean_object* v___x_760_; 
v_a_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_a_758_);
v_a_759_ = lean_ctor_get(v___x_757_, 1);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_757_, 2);
v___x_760_ = l_Lean_Fmt_fmt_x3f(v_untilProgram_x3f_739_, v_a_749_, v_a_759_);
if (lean_ptr_tag(v___x_760_) == 0)
{
lean_object* v_a_761_; lean_object* v_a_762_; lean_object* v___x_763_; 
v_a_761_ = lean_ctor_get(v___x_760_, 0);
lean_inc(v_a_761_);
v_a_762_ = lean_ctor_get(v___x_760_, 1);
lean_inc(v_a_762_);
lean_dec_ref_known(v___x_760_, 2);
v___x_763_ = l_Lean_Fmt_fmt_x3f(v_framesTk_x3f_740_, v_a_749_, v_a_762_);
if (lean_ptr_tag(v___x_763_) == 0)
{
lean_object* v_a_764_; lean_object* v_a_765_; size_t v_sz_766_; size_t v___x_767_; lean_object* v___x_768_; 
v_a_764_ = lean_ctor_get(v___x_763_, 0);
lean_inc(v_a_764_);
v_a_765_ = lean_ctor_get(v___x_763_, 1);
lean_inc(v_a_765_);
lean_dec_ref_known(v___x_763_, 2);
v_sz_766_ = lean_array_size(v_frameAlts_741_);
v___x_767_ = ((size_t)0ULL);
v___x_768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGenLike_spec__0(v_sz_766_, v___x_767_, v_frameAlts_741_, v_a_749_, v_a_765_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_object* v_a_769_; lean_object* v_a_770_; lean_object* v___x_771_; 
v_a_769_ = lean_ctor_get(v___x_768_, 0);
lean_inc(v_a_769_);
v_a_770_ = lean_ctor_get(v___x_768_, 1);
lean_inc(v_a_770_);
lean_dec_ref_known(v___x_768_, 2);
v___x_771_ = l_Lean_Fmt_fmt_x3f(v_invariantAlts_x3f_742_, v_a_749_, v_a_770_);
if (lean_ptr_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v_a_773_; lean_object* v___x_774_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_772_);
v_a_773_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_a_773_);
lean_dec_ref_known(v___x_771_, 2);
v___x_774_ = l_Lean_Fmt_fmt_x3f(v_simpTk_x3f_743_, v_a_749_, v_a_773_);
if (lean_ptr_tag(v___x_774_) == 0)
{
lean_object* v_a_775_; lean_object* v_a_776_; lean_object* v___x_777_; 
v_a_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_a_775_);
v_a_776_ = lean_ctor_get(v___x_774_, 1);
lean_inc(v_a_776_);
lean_dec_ref_known(v___x_774_, 2);
v___x_777_ = l_Lean_Fmt_fmt_x3f(v_simpLbTk_x3f_744_, v_a_749_, v_a_776_);
if (lean_ptr_tag(v___x_777_) == 0)
{
lean_object* v_a_778_; lean_object* v_a_779_; lean_object* v___x_780_; lean_object* v___y_782_; 
v_a_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_a_778_);
v_a_779_ = lean_ctor_get(v___x_777_, 1);
lean_inc(v_a_779_);
lean_dec_ref_known(v___x_777_, 2);
v___x_780_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__0));
if (!lean_is_scalar(v_simpArgs_x3f_745_))
{
lean_object* v_val_837_; 
v_val_837_ = lean_ctor_get(v_simpArgs_x3f_745_, 0);
lean_inc(v_val_837_);
lean_dec_ref_known(v_simpArgs_x3f_745_, 1);
v___y_782_ = v_val_837_;
goto v___jp_781_;
}
else
{
lean_object* v___x_836_; 
v___x_836_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__2));
v___y_782_ = v___x_836_;
goto v___jp_781_;
}
v___jp_781_:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_Fmt_fmtSepArray___redArg(v___y_782_, v_a_749_, v_a_779_);
if (lean_ptr_tag(v___x_783_) == 0)
{
lean_object* v_a_784_; lean_object* v_a_785_; lean_object* v___x_786_; 
v_a_784_ = lean_ctor_get(v___x_783_, 0);
lean_inc(v_a_784_);
v_a_785_ = lean_ctor_get(v___x_783_, 1);
lean_inc(v_a_785_);
lean_dec_ref_known(v___x_783_, 2);
v___x_786_ = l_Lean_Fmt_fmt_x3f(v_simpRbTk_x3f_746_, v_a_749_, v_a_785_);
if (lean_ptr_tag(v___x_786_) == 0)
{
lean_object* v_a_787_; lean_object* v_a_788_; lean_object* v___x_789_; 
v_a_787_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_787_);
v_a_788_ = lean_ctor_get(v___x_786_, 1);
lean_inc(v_a_788_);
lean_dec_ref_known(v___x_786_, 2);
v___x_789_ = l_Lean_Fmt_fmt_x3f(v_withTk_x3f_747_, v_a_749_, v_a_788_);
if (lean_ptr_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v_a_791_; lean_object* v___x_792_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_790_);
v_a_791_ = lean_ctor_get(v___x_789_, 1);
lean_inc(v_a_791_);
lean_dec_ref_known(v___x_789_, 2);
v___x_792_ = l_Lean_Fmt_fmt_x3f(v_discharge_x3f_748_, v_a_749_, v_a_791_);
if (lean_ptr_tag(v___x_792_) == 0)
{
lean_object* v_a_793_; lean_object* v_a_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_826_; 
v_a_793_ = lean_ctor_get(v___x_792_, 0);
v_a_794_ = lean_ctor_get(v___x_792_, 1);
v_isSharedCheck_826_ = !lean_is_exclusive(v___x_792_);
if (v_isSharedCheck_826_ == 0)
{
v___x_796_ = v___x_792_;
v_isShared_797_ = v_isSharedCheck_826_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_a_794_);
lean_inc(v_a_793_);
lean_dec(v___x_792_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_826_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; uint8_t v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
v___x_798_ = 0;
v___x_799_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_758_, v_a_761_, v___x_798_);
v___x_800_ = l_Lean_Fmt_Layouts_keywordPrefixedAlts(v_a_764_, v_a_769_, v___x_798_);
v___x_801_ = 0;
v___x_802_ = 1;
v___x_803_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__1));
v___x_804_ = l_Lean_Fmt_Layouts_keywordPrefixedCollection(v___x_780_, v_a_775_, v_a_778_, v_a_784_, v_a_787_, v___x_803_);
lean_dec(v_a_784_);
v___x_805_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_790_, v_a_793_, v___x_798_);
v___x_806_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_806_, 0, v___x_800_);
lean_ctor_set_uint8(v___x_806_, sizeof(void*)*1, v___x_801_);
v___x_807_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_807_, 0, v_a_772_);
lean_ctor_set_uint8(v___x_807_, sizeof(void*)*1, v___x_801_);
v___x_808_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_808_, 0, v_a_752_);
lean_ctor_set_uint8(v___x_808_, sizeof(void*)*1, v___x_802_);
v___x_809_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_809_, 0, v_a_755_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*1, v___x_802_);
v___x_810_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_810_, 0, v___x_799_);
lean_ctor_set_uint8(v___x_810_, sizeof(void*)*1, v___x_802_);
v___x_811_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_811_, 0, v___x_804_);
lean_ctor_set_uint8(v___x_811_, sizeof(void*)*1, v___x_802_);
v___x_812_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_812_, 0, v___x_805_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*1, v___x_802_);
v___x_813_ = lean_unsigned_to_nat(7u);
v___x_814_ = lean_mk_empty_array_with_capacity(v___x_813_);
v___x_815_ = lean_array_push(v___x_814_, v___x_808_);
v___x_816_ = lean_array_push(v___x_815_, v___x_809_);
v___x_817_ = lean_array_push(v___x_816_, v___x_810_);
v___x_818_ = lean_array_push(v___x_817_, v___x_806_);
v___x_819_ = lean_array_push(v___x_818_, v___x_807_);
v___x_820_ = lean_array_push(v___x_819_, v___x_811_);
v___x_821_ = lean_array_push(v___x_820_, v___x_812_);
v___x_822_ = l_Lean_Fmt_Layouts_blocks(v___x_821_, v___x_802_);
lean_dec_ref(v___x_821_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 0, v___x_822_);
v___x_824_ = v___x_796_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_822_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_a_794_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
else
{
lean_dec(v_a_790_);
lean_dec(v_a_787_);
lean_dec(v_a_784_);
lean_dec(v_a_778_);
lean_dec(v_a_775_);
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
return v___x_792_;
}
}
else
{
lean_dec(v_a_787_);
lean_dec(v_a_784_);
lean_dec(v_a_778_);
lean_dec(v_a_775_);
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
return v___x_789_;
}
}
else
{
lean_dec(v_a_784_);
lean_dec(v_a_778_);
lean_dec(v_a_775_);
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
return v___x_786_;
}
}
else
{
lean_object* v_a_827_; lean_object* v_a_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_835_; 
lean_dec(v_a_778_);
lean_dec(v_a_775_);
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
v_a_827_ = lean_ctor_get(v___x_783_, 0);
v_a_828_ = lean_ctor_get(v___x_783_, 1);
v_isSharedCheck_835_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_835_ == 0)
{
v___x_830_ = v___x_783_;
v_isShared_831_ = v_isSharedCheck_835_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_a_828_);
lean_inc(v_a_827_);
lean_dec(v___x_783_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_835_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_833_; 
if (v_isShared_831_ == 0)
{
v___x_833_ = v___x_830_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_a_827_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_a_828_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
}
}
else
{
lean_dec(v_a_775_);
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
return v___x_777_;
}
}
else
{
lean_dec(v_a_772_);
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
return v___x_774_;
}
}
else
{
lean_dec(v_a_769_);
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
return v___x_771_;
}
}
else
{
lean_object* v_a_838_; lean_object* v_a_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_846_; 
lean_dec(v_a_764_);
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
v_a_838_ = lean_ctor_get(v___x_768_, 0);
v_a_839_ = lean_ctor_get(v___x_768_, 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_768_);
if (v_isSharedCheck_846_ == 0)
{
v___x_841_ = v___x_768_;
v_isShared_842_ = v_isSharedCheck_846_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_a_839_);
lean_inc(v_a_838_);
lean_dec(v___x_768_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_846_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_844_; 
if (v_isShared_842_ == 0)
{
v___x_844_ = v___x_841_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_a_838_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_a_839_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
}
else
{
lean_dec(v_a_761_);
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
lean_dec_ref(v_frameAlts_741_);
return v___x_763_;
}
}
else
{
lean_dec(v_a_758_);
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
lean_dec_ref(v_frameAlts_741_);
lean_dec(v_framesTk_x3f_740_);
return v___x_760_;
}
}
else
{
lean_dec(v_a_755_);
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
lean_dec_ref(v_frameAlts_741_);
lean_dec(v_framesTk_x3f_740_);
lean_dec(v_untilProgram_x3f_739_);
return v___x_757_;
}
}
else
{
lean_dec(v_a_752_);
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
lean_dec_ref(v_frameAlts_741_);
lean_dec(v_framesTk_x3f_740_);
lean_dec(v_untilProgram_x3f_739_);
lean_dec(v_untilTk_x3f_738_);
return v___x_754_;
}
}
else
{
lean_dec(v_discharge_x3f_748_);
lean_dec(v_withTk_x3f_747_);
lean_dec(v_simpRbTk_x3f_746_);
lean_dec(v_simpArgs_x3f_745_);
lean_dec(v_simpLbTk_x3f_744_);
lean_dec(v_simpTk_x3f_743_);
lean_dec(v_invariantAlts_x3f_742_);
lean_dec_ref(v_frameAlts_741_);
lean_dec(v_framesTk_x3f_740_);
lean_dec(v_untilProgram_x3f_739_);
lean_dec(v_untilTk_x3f_738_);
lean_dec(v_rbTk_x3f_737_);
lean_dec(v_args_x3f_736_);
lean_dec(v_lbTk_x3f_735_);
return v___x_751_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGenLike___boxed(lean_object** _args){
lean_object* v_vcgenTk_847_ = _args[0];
lean_object* v_cfg_848_ = _args[1];
lean_object* v_lbTk_x3f_849_ = _args[2];
lean_object* v_args_x3f_850_ = _args[3];
lean_object* v_rbTk_x3f_851_ = _args[4];
lean_object* v_untilTk_x3f_852_ = _args[5];
lean_object* v_untilProgram_x3f_853_ = _args[6];
lean_object* v_framesTk_x3f_854_ = _args[7];
lean_object* v_frameAlts_855_ = _args[8];
lean_object* v_invariantAlts_x3f_856_ = _args[9];
lean_object* v_simpTk_x3f_857_ = _args[10];
lean_object* v_simpLbTk_x3f_858_ = _args[11];
lean_object* v_simpArgs_x3f_859_ = _args[12];
lean_object* v_simpRbTk_x3f_860_ = _args[13];
lean_object* v_withTk_x3f_861_ = _args[14];
lean_object* v_discharge_x3f_862_ = _args[15];
lean_object* v_a_863_ = _args[16];
lean_object* v_a_864_ = _args[17];
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Fmt_fmtVCGenLike(v_vcgenTk_847_, v_cfg_848_, v_lbTk_x3f_849_, v_args_x3f_850_, v_rbTk_x3f_851_, v_untilTk_x3f_852_, v_untilProgram_x3f_853_, v_framesTk_x3f_854_, v_frameAlts_855_, v_invariantAlts_x3f_856_, v_simpTk_x3f_857_, v_simpLbTk_x3f_858_, v_simpArgs_x3f_859_, v_simpRbTk_x3f_860_, v_withTk_x3f_861_, v_discharge_x3f_862_, v_a_863_, v_a_864_);
lean_dec_ref(v_a_863_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0(size_t v_sz_866_, size_t v_i_867_, lean_object* v_bs_868_){
_start:
{
uint8_t v___x_869_; 
v___x_869_ = lean_usize_dec_lt(v_i_867_, v_sz_866_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; 
v___x_870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_870_, 0, v_bs_868_);
return v___x_870_;
}
else
{
lean_object* v_v_871_; lean_object* v___x_872_; lean_object* v_bs_x27_873_; size_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; 
v_v_871_ = lean_array_uget(v_bs_868_, v_i_867_);
v___x_872_ = lean_unsigned_to_nat(0u);
v_bs_x27_873_ = lean_array_uset(v_bs_868_, v_i_867_, v___x_872_);
v___x_874_ = ((size_t)1ULL);
v___x_875_ = lean_usize_add(v_i_867_, v___x_874_);
v___x_876_ = lean_array_uset(v_bs_x27_873_, v_i_867_, v_v_871_);
v_i_867_ = v___x_875_;
v_bs_868_ = v___x_876_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0___boxed(lean_object* v_sz_878_, lean_object* v_i_879_, lean_object* v_bs_880_){
_start:
{
size_t v_sz_boxed_881_; size_t v_i_boxed_882_; lean_object* v_res_883_; 
v_sz_boxed_881_ = lean_unbox_usize(v_sz_878_);
lean_dec(v_sz_878_);
v_i_boxed_882_ = lean_unbox_usize(v_i_879_);
lean_dec(v_i_879_);
v_res_883_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0(v_sz_boxed_881_, v_i_boxed_882_, v_bs_880_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGen(lean_object* v_x_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v___x_899_; uint8_t v___x_900_; 
v___x_899_ = ((lean_object*)(l_Lean_Fmt_fmtVCGen___closed__1));
lean_inc(v_x_896_);
v___x_900_ = l_Lean_Syntax_isOfKind(v_x_896_, v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; lean_object* v___x_902_; 
lean_dec(v_x_896_);
v___x_901_ = l_Lean_Fmt_Error_partialFormatter;
v___x_902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
lean_ctor_set(v___x_902_, 1, v_a_898_);
return v___x_902_;
}
else
{
lean_object* v___x_903_; lean_object* v_cfg_904_; lean_object* v___x_905_; uint8_t v___x_906_; 
v___x_903_ = lean_unsigned_to_nat(1u);
v_cfg_904_ = l_Lean_Syntax_getArg(v_x_896_, v___x_903_);
v___x_905_ = ((lean_object*)(l_Lean_Fmt_fmtVCGen___closed__3));
lean_inc(v_cfg_904_);
v___x_906_ = l_Lean_Syntax_isOfKind(v_cfg_904_, v___x_905_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; 
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_907_ = l_Lean_Fmt_Error_partialFormatter;
v___x_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set(v___x_908_, 1, v_a_898_);
return v___x_908_;
}
else
{
lean_object* v___x_909_; lean_object* v_vcgenTk_910_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_955_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; lean_object* v___y_976_; lean_object* v___y_977_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___y_1001_; lean_object* v___y_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v_withTk_x3f_1049_; lean_object* v_discharge_x3f_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___x_1062_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v_simpTk_x3f_1072_; lean_object* v_simpLbTk_x3f_1073_; lean_object* v_simpArgs_x3f_1074_; lean_object* v_simpRbTk_x3f_1075_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v_invariantAlts_x3f_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v_framesTk_x3f_1126_; lean_object* v_frameAlts_x3f_1127_; lean_object* v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1144_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___y_1147_; lean_object* v_untilTk_x3f_1148_; lean_object* v_untilProgram_x3f_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v_lbTk_x3f_1169_; lean_object* v_args_x3f_1170_; lean_object* v_rbTk_x3f_1171_; lean_object* v___y_1172_; lean_object* v___y_1173_; lean_object* v___x_1185_; uint8_t v___x_1186_; 
v___x_909_ = lean_unsigned_to_nat(0u);
v_vcgenTk_910_ = l_Lean_Syntax_getArg(v_x_896_, v___x_909_);
v___x_1062_ = lean_unsigned_to_nat(2u);
v___x_1185_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1062_);
v___x_1186_ = l_Lean_Syntax_isNone(v___x_1185_);
if (v___x_1186_ == 0)
{
lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1187_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1185_);
v___x_1188_ = l_Lean_Syntax_matchesNull(v___x_1185_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; lean_object* v___x_1190_; 
lean_dec(v___x_1185_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1189_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
lean_ctor_set(v___x_1190_, 1, v_a_898_);
return v___x_1190_;
}
else
{
lean_object* v_lbTk_x3f_1191_; lean_object* v___x_1192_; lean_object* v_rbTk_x3f_1193_; lean_object* v_args_x3f_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v_lbTk_x3f_1191_ = l_Lean_Syntax_getArg(v___x_1185_, v___x_909_);
v___x_1192_ = l_Lean_Syntax_getArg(v___x_1185_, v___x_903_);
v_rbTk_x3f_1193_ = l_Lean_Syntax_getArg(v___x_1185_, v___x_1062_);
lean_dec(v___x_1185_);
v_args_x3f_1194_ = l_Lean_Syntax_getArgs(v___x_1192_);
lean_dec(v___x_1192_);
v___x_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1195_, 0, v_lbTk_x3f_1191_);
v___x_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1196_, 0, v_args_x3f_1194_);
v___x_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1197_, 0, v_rbTk_x3f_1193_);
v_lbTk_x3f_1169_ = v___x_1195_;
v_args_x3f_1170_ = v___x_1196_;
v_rbTk_x3f_1171_ = v___x_1197_;
v___y_1172_ = v_a_897_;
v___y_1173_ = v_a_898_;
goto v___jp_1168_;
}
}
else
{
lean_object* v___x_1198_; 
lean_dec(v___x_1185_);
v___x_1198_ = lean_box(0);
v_lbTk_x3f_1169_ = v___x_1198_;
v_args_x3f_1170_ = v___x_1198_;
v_rbTk_x3f_1171_ = v___x_1198_;
v___y_1172_ = v_a_897_;
v___y_1173_ = v_a_898_;
goto v___jp_1168_;
}
v___jp_911_:
{
if (!lean_is_scalar(v___y_926_))
{
lean_object* v_val_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_938_; 
v_val_930_ = lean_ctor_get(v___y_926_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v___y_926_);
if (v_isSharedCheck_938_ == 0)
{
v___x_932_ = v___y_926_;
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_val_930_);
lean_dec(v___y_926_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_935_; 
if (v_isShared_933_ == 0)
{
v___x_935_ = v___x_932_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_val_930_);
v___x_935_ = v_reuseFailAlloc_937_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_Fmt_fmtVCGenLike(v_vcgenTk_910_, v_cfg_904_, v___y_921_, v___y_912_, v___y_920_, v___y_925_, v___y_922_, v___y_913_, v___y_923_, v___y_924_, v___y_917_, v___y_919_, v___y_927_, v___y_916_, v___y_915_, v___x_935_, v___y_918_, v___y_914_);
return v___x_936_;
}
}
}
else
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = lean_box(0);
v___x_929_ = l_Lean_Fmt_fmtVCGenLike(v_vcgenTk_910_, v_cfg_904_, v___y_921_, v___y_912_, v___y_920_, v___y_925_, v___y_922_, v___y_913_, v___y_923_, v___y_924_, v___y_917_, v___y_919_, v___y_927_, v___y_916_, v___y_915_, v___x_928_, v___y_918_, v___y_914_);
return v___x_929_;
}
}
v___jp_939_:
{
if (!lean_is_scalar(v___y_946_))
{
lean_object* v_val_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_964_; 
v_val_957_ = lean_ctor_get(v___y_946_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v___y_946_);
if (v_isSharedCheck_964_ == 0)
{
v___x_959_ = v___y_946_;
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_val_957_);
lean_dec(v___y_946_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_962_; 
if (v_isShared_960_ == 0)
{
v___x_962_ = v___x_959_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_val_957_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
v___y_912_ = v___y_940_;
v___y_913_ = v___y_941_;
v___y_914_ = v___y_942_;
v___y_915_ = v___y_943_;
v___y_916_ = v___y_944_;
v___y_917_ = v___y_945_;
v___y_918_ = v___y_947_;
v___y_919_ = v___y_948_;
v___y_920_ = v___y_949_;
v___y_921_ = v___y_950_;
v___y_922_ = v___y_951_;
v___y_923_ = v___y_952_;
v___y_924_ = v___y_955_;
v___y_925_ = v___y_953_;
v___y_926_ = v___y_954_;
v___y_927_ = v___x_962_;
goto v___jp_911_;
}
}
}
else
{
lean_object* v___x_956_; 
v___x_956_ = lean_box(0);
v___y_912_ = v___y_940_;
v___y_913_ = v___y_941_;
v___y_914_ = v___y_942_;
v___y_915_ = v___y_943_;
v___y_916_ = v___y_944_;
v___y_917_ = v___y_945_;
v___y_918_ = v___y_947_;
v___y_919_ = v___y_948_;
v___y_920_ = v___y_949_;
v___y_921_ = v___y_950_;
v___y_922_ = v___y_951_;
v___y_923_ = v___y_952_;
v___y_924_ = v___y_955_;
v___y_925_ = v___y_953_;
v___y_926_ = v___y_954_;
v___y_927_ = v___x_956_;
goto v___jp_911_;
}
}
v___jp_965_:
{
if (!lean_is_scalar(v___y_971_))
{
lean_object* v_val_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_990_; 
v_val_983_ = lean_ctor_get(v___y_971_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v___y_971_);
if (v_isSharedCheck_990_ == 0)
{
v___x_985_ = v___y_971_;
v_isShared_986_ = v_isSharedCheck_990_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_val_983_);
lean_dec(v___y_971_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_990_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_val_983_);
v___x_988_ = v_reuseFailAlloc_989_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
v___y_940_ = v___y_966_;
v___y_941_ = v___y_967_;
v___y_942_ = v___y_968_;
v___y_943_ = v___y_969_;
v___y_944_ = v___y_970_;
v___y_945_ = v___y_972_;
v___y_946_ = v___y_973_;
v___y_947_ = v___y_974_;
v___y_948_ = v___y_975_;
v___y_949_ = v___y_976_;
v___y_950_ = v___y_977_;
v___y_951_ = v___y_978_;
v___y_952_ = v___y_981_;
v___y_953_ = v___y_979_;
v___y_954_ = v___y_980_;
v___y_955_ = v___x_988_;
goto v___jp_939_;
}
}
}
else
{
lean_object* v___x_982_; 
v___x_982_ = lean_box(0);
v___y_940_ = v___y_966_;
v___y_941_ = v___y_967_;
v___y_942_ = v___y_968_;
v___y_943_ = v___y_969_;
v___y_944_ = v___y_970_;
v___y_945_ = v___y_972_;
v___y_946_ = v___y_973_;
v___y_947_ = v___y_974_;
v___y_948_ = v___y_975_;
v___y_949_ = v___y_976_;
v___y_950_ = v___y_977_;
v___y_951_ = v___y_978_;
v___y_952_ = v___y_981_;
v___y_953_ = v___y_979_;
v___y_954_ = v___y_980_;
v___y_955_ = v___x_982_;
goto v___jp_939_;
}
}
v___jp_991_:
{
if (!lean_is_scalar(v___y_1002_))
{
lean_object* v_val_1009_; 
v_val_1009_ = lean_ctor_get(v___y_1002_, 0);
lean_inc(v_val_1009_);
lean_dec_ref_known(v___y_1002_, 1);
v___y_966_ = v___y_992_;
v___y_967_ = v___y_993_;
v___y_968_ = v___y_994_;
v___y_969_ = v___y_995_;
v___y_970_ = v___y_996_;
v___y_971_ = v___y_997_;
v___y_972_ = v___y_998_;
v___y_973_ = v___y_999_;
v___y_974_ = v___y_1000_;
v___y_975_ = v___y_1001_;
v___y_976_ = v___y_1003_;
v___y_977_ = v___y_1004_;
v___y_978_ = v___y_1007_;
v___y_979_ = v___y_1005_;
v___y_980_ = v___y_1006_;
v___y_981_ = v_val_1009_;
goto v___jp_965_;
}
else
{
lean_object* v___x_1008_; 
v___x_1008_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__2));
v___y_966_ = v___y_992_;
v___y_967_ = v___y_993_;
v___y_968_ = v___y_994_;
v___y_969_ = v___y_995_;
v___y_970_ = v___y_996_;
v___y_971_ = v___y_997_;
v___y_972_ = v___y_998_;
v___y_973_ = v___y_999_;
v___y_974_ = v___y_1000_;
v___y_975_ = v___y_1001_;
v___y_976_ = v___y_1003_;
v___y_977_ = v___y_1004_;
v___y_978_ = v___y_1007_;
v___y_979_ = v___y_1005_;
v___y_980_ = v___y_1006_;
v___y_981_ = v___x_1008_;
goto v___jp_965_;
}
}
v___jp_1010_:
{
if (!lean_is_scalar(v___y_1020_))
{
lean_object* v_val_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1035_; 
v_val_1028_ = lean_ctor_get(v___y_1020_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___y_1020_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1030_ = v___y_1020_;
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_val_1028_);
lean_dec(v___y_1020_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_val_1028_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
v___y_992_ = v___y_1026_;
v___y_993_ = v___y_1011_;
v___y_994_ = v___y_1012_;
v___y_995_ = v___y_1013_;
v___y_996_ = v___y_1014_;
v___y_997_ = v___y_1015_;
v___y_998_ = v___y_1016_;
v___y_999_ = v___y_1017_;
v___y_1000_ = v___y_1018_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1021_;
v___y_1003_ = v___y_1022_;
v___y_1004_ = v___y_1023_;
v___y_1005_ = v___y_1024_;
v___y_1006_ = v___y_1025_;
v___y_1007_ = v___x_1033_;
goto v___jp_991_;
}
}
}
else
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_box(0);
v___y_992_ = v___y_1026_;
v___y_993_ = v___y_1011_;
v___y_994_ = v___y_1012_;
v___y_995_ = v___y_1013_;
v___y_996_ = v___y_1014_;
v___y_997_ = v___y_1015_;
v___y_998_ = v___y_1016_;
v___y_999_ = v___y_1017_;
v___y_1000_ = v___y_1018_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1021_;
v___y_1003_ = v___y_1022_;
v___y_1004_ = v___y_1023_;
v___y_1005_ = v___y_1024_;
v___y_1006_ = v___y_1025_;
v___y_1007_ = v___x_1027_;
goto v___jp_991_;
}
}
v___jp_1036_:
{
if (!lean_is_scalar(v___y_1042_))
{
lean_object* v_val_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1061_; 
v_val_1054_ = lean_ctor_get(v___y_1042_, 0);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___y_1042_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1056_ = v___y_1042_;
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_val_1054_);
lean_dec(v___y_1042_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_val_1054_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
v___y_1011_ = v___y_1039_;
v___y_1012_ = v___y_1052_;
v___y_1013_ = v_withTk_x3f_1049_;
v___y_1014_ = v___y_1048_;
v___y_1015_ = v___y_1037_;
v___y_1016_ = v___y_1038_;
v___y_1017_ = v___y_1040_;
v___y_1018_ = v___y_1051_;
v___y_1019_ = v___y_1041_;
v___y_1020_ = v___y_1045_;
v___y_1021_ = v___y_1044_;
v___y_1022_ = v___y_1043_;
v___y_1023_ = v___y_1046_;
v___y_1024_ = v___y_1047_;
v___y_1025_ = v_discharge_x3f_1050_;
v___y_1026_ = v___x_1059_;
goto v___jp_1010_;
}
}
}
else
{
lean_object* v___x_1053_; 
v___x_1053_ = lean_box(0);
v___y_1011_ = v___y_1039_;
v___y_1012_ = v___y_1052_;
v___y_1013_ = v_withTk_x3f_1049_;
v___y_1014_ = v___y_1048_;
v___y_1015_ = v___y_1037_;
v___y_1016_ = v___y_1038_;
v___y_1017_ = v___y_1040_;
v___y_1018_ = v___y_1051_;
v___y_1019_ = v___y_1041_;
v___y_1020_ = v___y_1045_;
v___y_1021_ = v___y_1044_;
v___y_1022_ = v___y_1043_;
v___y_1023_ = v___y_1046_;
v___y_1024_ = v___y_1047_;
v___y_1025_ = v_discharge_x3f_1050_;
v___y_1026_ = v___x_1053_;
goto v___jp_1010_;
}
}
v___jp_1063_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1078_ = lean_unsigned_to_nat(7u);
v___x_1079_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1078_);
lean_dec(v_x_896_);
v___x_1080_ = l_Lean_Syntax_isNone(v___x_1079_);
if (v___x_1080_ == 0)
{
uint8_t v___x_1081_; 
lean_inc(v___x_1079_);
v___x_1081_ = l_Lean_Syntax_matchesNull(v___x_1079_, v___x_1062_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
lean_dec(v___x_1079_);
lean_dec(v_simpRbTk_x3f_1075_);
lean_dec(v_simpArgs_x3f_1074_);
lean_dec(v_simpLbTk_x3f_1073_);
lean_dec(v_simpTk_x3f_1072_);
lean_dec(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
v___x_1082_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
lean_ctor_set(v___x_1083_, 1, v___y_1077_);
return v___x_1083_;
}
else
{
lean_object* v_withTk_x3f_1084_; lean_object* v_discharge_x3f_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_withTk_x3f_1084_ = l_Lean_Syntax_getArg(v___x_1079_, v___x_909_);
v_discharge_x3f_1085_ = l_Lean_Syntax_getArg(v___x_1079_, v___x_903_);
lean_dec(v___x_1079_);
v___x_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1086_, 0, v_withTk_x3f_1084_);
v___x_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1087_, 0, v_discharge_x3f_1085_);
v___y_1037_ = v___y_1064_;
v___y_1038_ = v_simpTk_x3f_1072_;
v___y_1039_ = v___y_1065_;
v___y_1040_ = v_simpArgs_x3f_1074_;
v___y_1041_ = v_simpLbTk_x3f_1073_;
v___y_1042_ = v___y_1069_;
v___y_1043_ = v___y_1068_;
v___y_1044_ = v___y_1067_;
v___y_1045_ = v___y_1066_;
v___y_1046_ = v___y_1070_;
v___y_1047_ = v___y_1071_;
v___y_1048_ = v_simpRbTk_x3f_1075_;
v_withTk_x3f_1049_ = v___x_1086_;
v_discharge_x3f_1050_ = v___x_1087_;
v___y_1051_ = v___y_1076_;
v___y_1052_ = v___y_1077_;
goto v___jp_1036_;
}
}
else
{
lean_object* v___x_1088_; 
lean_dec(v___x_1079_);
v___x_1088_ = lean_box(0);
v___y_1037_ = v___y_1064_;
v___y_1038_ = v_simpTk_x3f_1072_;
v___y_1039_ = v___y_1065_;
v___y_1040_ = v_simpArgs_x3f_1074_;
v___y_1041_ = v_simpLbTk_x3f_1073_;
v___y_1042_ = v___y_1069_;
v___y_1043_ = v___y_1068_;
v___y_1044_ = v___y_1067_;
v___y_1045_ = v___y_1066_;
v___y_1046_ = v___y_1070_;
v___y_1047_ = v___y_1071_;
v___y_1048_ = v_simpRbTk_x3f_1075_;
v_withTk_x3f_1049_ = v___x_1088_;
v_discharge_x3f_1050_ = v___x_1088_;
v___y_1051_ = v___y_1076_;
v___y_1052_ = v___y_1077_;
goto v___jp_1036_;
}
}
v___jp_1089_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1102_ = lean_unsigned_to_nat(6u);
v___x_1103_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1102_);
v___x_1104_ = l_Lean_Syntax_isNone(v___x_1103_);
if (v___x_1104_ == 0)
{
uint8_t v___x_1105_; 
lean_inc(v___x_1103_);
v___x_1105_ = l_Lean_Syntax_matchesNull(v___x_1103_, v___y_1098_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
lean_dec(v___x_1103_);
lean_dec(v_invariantAlts_x3f_1099_);
lean_dec(v___y_1097_);
lean_dec(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec(v___y_1090_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1106_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
lean_ctor_set(v___x_1107_, 1, v___y_1101_);
return v___x_1107_;
}
else
{
lean_object* v_simpTk_x3f_1108_; lean_object* v_simpLbTk_x3f_1109_; lean_object* v___x_1110_; lean_object* v_simpRbTk_x3f_1111_; lean_object* v_simpArgs_x3f_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v_simpTk_x3f_1108_ = l_Lean_Syntax_getArg(v___x_1103_, v___x_909_);
v_simpLbTk_x3f_1109_ = l_Lean_Syntax_getArg(v___x_1103_, v___x_903_);
v___x_1110_ = l_Lean_Syntax_getArg(v___x_1103_, v___x_1062_);
v_simpRbTk_x3f_1111_ = l_Lean_Syntax_getArg(v___x_1103_, v___y_1096_);
lean_dec(v___x_1103_);
v_simpArgs_x3f_1112_ = l_Lean_Syntax_getArgs(v___x_1110_);
lean_dec(v___x_1110_);
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v_simpTk_x3f_1108_);
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v_simpLbTk_x3f_1109_);
v___x_1115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1115_, 0, v_simpArgs_x3f_1112_);
v___x_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1116_, 0, v_simpRbTk_x3f_1111_);
v___y_1064_ = v_invariantAlts_x3f_1099_;
v___y_1065_ = v___y_1090_;
v___y_1066_ = v___y_1094_;
v___y_1067_ = v___y_1093_;
v___y_1068_ = v___y_1092_;
v___y_1069_ = v___y_1091_;
v___y_1070_ = v___y_1095_;
v___y_1071_ = v___y_1097_;
v_simpTk_x3f_1072_ = v___x_1113_;
v_simpLbTk_x3f_1073_ = v___x_1114_;
v_simpArgs_x3f_1074_ = v___x_1115_;
v_simpRbTk_x3f_1075_ = v___x_1116_;
v___y_1076_ = v___y_1100_;
v___y_1077_ = v___y_1101_;
goto v___jp_1063_;
}
}
else
{
lean_object* v___x_1117_; 
lean_dec(v___x_1103_);
v___x_1117_ = lean_box(0);
v___y_1064_ = v_invariantAlts_x3f_1099_;
v___y_1065_ = v___y_1090_;
v___y_1066_ = v___y_1094_;
v___y_1067_ = v___y_1093_;
v___y_1068_ = v___y_1092_;
v___y_1069_ = v___y_1091_;
v___y_1070_ = v___y_1095_;
v___y_1071_ = v___y_1097_;
v_simpTk_x3f_1072_ = v___x_1117_;
v_simpLbTk_x3f_1073_ = v___x_1117_;
v_simpArgs_x3f_1074_ = v___x_1117_;
v_simpRbTk_x3f_1075_ = v___x_1117_;
v___y_1076_ = v___y_1100_;
v___y_1077_ = v___y_1101_;
goto v___jp_1063_;
}
}
v___jp_1118_:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1130_ = lean_unsigned_to_nat(5u);
v___x_1131_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1130_);
v___x_1132_ = l_Lean_Syntax_isNone(v___x_1131_);
if (v___x_1132_ == 0)
{
uint8_t v___x_1133_; 
lean_inc(v___x_1131_);
v___x_1133_ = l_Lean_Syntax_matchesNull(v___x_1131_, v___x_903_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; lean_object* v___x_1135_; 
lean_dec(v___x_1131_);
lean_dec(v_frameAlts_x3f_1127_);
lean_dec(v_framesTk_x3f_1126_);
lean_dec(v___y_1124_);
lean_dec(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1134_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
lean_ctor_set(v___x_1135_, 1, v___y_1129_);
return v___x_1135_;
}
else
{
lean_object* v_invariantAlts_x3f_1136_; lean_object* v___x_1137_; uint8_t v___x_1138_; 
v_invariantAlts_x3f_1136_ = l_Lean_Syntax_getArg(v___x_1131_, v___x_909_);
lean_dec(v___x_1131_);
v___x_1137_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlts___closed__1));
lean_inc(v_invariantAlts_x3f_1136_);
v___x_1138_ = l_Lean_Syntax_isOfKind(v_invariantAlts_x3f_1136_, v___x_1137_);
if (v___x_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_dec(v_invariantAlts_x3f_1136_);
lean_dec(v_frameAlts_x3f_1127_);
lean_dec(v_framesTk_x3f_1126_);
lean_dec(v___y_1124_);
lean_dec(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1139_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
lean_ctor_set(v___x_1140_, 1, v___y_1129_);
return v___x_1140_;
}
else
{
lean_object* v___x_1141_; 
v___x_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1141_, 0, v_invariantAlts_x3f_1136_);
v___y_1090_ = v_framesTk_x3f_1126_;
v___y_1091_ = v___y_1121_;
v___y_1092_ = v___y_1120_;
v___y_1093_ = v_frameAlts_x3f_1127_;
v___y_1094_ = v___y_1119_;
v___y_1095_ = v___y_1122_;
v___y_1096_ = v___y_1123_;
v___y_1097_ = v___y_1124_;
v___y_1098_ = v___y_1125_;
v_invariantAlts_x3f_1099_ = v___x_1141_;
v___y_1100_ = v___y_1128_;
v___y_1101_ = v___y_1129_;
goto v___jp_1089_;
}
}
}
else
{
lean_object* v___x_1142_; 
lean_dec(v___x_1131_);
v___x_1142_ = lean_box(0);
v___y_1090_ = v_framesTk_x3f_1126_;
v___y_1091_ = v___y_1121_;
v___y_1092_ = v___y_1120_;
v___y_1093_ = v_frameAlts_x3f_1127_;
v___y_1094_ = v___y_1119_;
v___y_1095_ = v___y_1122_;
v___y_1096_ = v___y_1123_;
v___y_1097_ = v___y_1124_;
v___y_1098_ = v___y_1125_;
v_invariantAlts_x3f_1099_ = v___x_1142_;
v___y_1100_ = v___y_1128_;
v___y_1101_ = v___y_1129_;
goto v___jp_1089_;
}
}
v___jp_1143_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1152_ = lean_unsigned_to_nat(4u);
v___x_1153_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1152_);
v___x_1154_ = l_Lean_Syntax_isNone(v___x_1153_);
if (v___x_1154_ == 0)
{
uint8_t v___x_1155_; 
lean_inc(v___x_1153_);
v___x_1155_ = l_Lean_Syntax_matchesNull(v___x_1153_, v___x_1062_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_dec(v___x_1153_);
lean_dec(v_untilProgram_x3f_1149_);
lean_dec(v_untilTk_x3f_1148_);
lean_dec(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1156_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v___y_1151_);
return v___x_1157_;
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; size_t v_sz_1160_; size_t v___x_1161_; lean_object* v___x_1162_; 
v___x_1158_ = l_Lean_Syntax_getArg(v___x_1153_, v___x_903_);
v___x_1159_ = l_Lean_Syntax_getArgs(v___x_1158_);
lean_dec(v___x_1158_);
v_sz_1160_ = lean_array_size(v___x_1159_);
v___x_1161_ = ((size_t)0ULL);
v___x_1162_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0(v_sz_1160_, v___x_1161_, v___x_1159_);
if (!lean_is_scalar(v___x_1162_))
{
lean_object* v_framesTk_x3f_1165_; lean_object* v___x_1166_; 
v_framesTk_x3f_1165_ = l_Lean_Syntax_getArg(v___x_1153_, v___x_909_);
lean_dec(v___x_1153_);
v___x_1166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1166_, 0, v_framesTk_x3f_1165_);
v___y_1119_ = v_untilProgram_x3f_1149_;
v___y_1120_ = v___y_1145_;
v___y_1121_ = v___y_1144_;
v___y_1122_ = v___y_1146_;
v___y_1123_ = v___y_1147_;
v___y_1124_ = v_untilTk_x3f_1148_;
v___y_1125_ = v___x_1152_;
v_framesTk_x3f_1126_ = v___x_1166_;
v_frameAlts_x3f_1127_ = v___x_1162_;
v___y_1128_ = v___y_1150_;
v___y_1129_ = v___y_1151_;
goto v___jp_1118_;
}
else
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
lean_dec(v___x_1153_);
lean_dec(v_untilProgram_x3f_1149_);
lean_dec(v_untilTk_x3f_1148_);
lean_dec(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1163_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v___y_1151_);
return v___x_1164_;
}
}
}
else
{
lean_object* v___x_1167_; 
lean_dec(v___x_1153_);
v___x_1167_ = lean_box(0);
v___y_1119_ = v_untilProgram_x3f_1149_;
v___y_1120_ = v___y_1145_;
v___y_1121_ = v___y_1144_;
v___y_1122_ = v___y_1146_;
v___y_1123_ = v___y_1147_;
v___y_1124_ = v_untilTk_x3f_1148_;
v___y_1125_ = v___x_1152_;
v_framesTk_x3f_1126_ = v___x_1167_;
v_frameAlts_x3f_1127_ = v___x_1167_;
v___y_1128_ = v___y_1150_;
v___y_1129_ = v___y_1151_;
goto v___jp_1118_;
}
}
v___jp_1168_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1174_ = lean_unsigned_to_nat(3u);
v___x_1175_ = l_Lean_Syntax_getArg(v_x_896_, v___x_1174_);
v___x_1176_ = l_Lean_Syntax_isNone(v___x_1175_);
if (v___x_1176_ == 0)
{
uint8_t v___x_1177_; 
lean_inc(v___x_1175_);
v___x_1177_ = l_Lean_Syntax_matchesNull(v___x_1175_, v___x_1062_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
lean_dec(v___x_1175_);
lean_dec(v_rbTk_x3f_1171_);
lean_dec(v_args_x3f_1170_);
lean_dec(v_lbTk_x3f_1169_);
lean_dec(v_vcgenTk_910_);
lean_dec(v_cfg_904_);
lean_dec(v_x_896_);
v___x_1178_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___y_1173_);
return v___x_1179_;
}
else
{
lean_object* v_untilTk_x3f_1180_; lean_object* v_untilProgram_x3f_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v_untilTk_x3f_1180_ = l_Lean_Syntax_getArg(v___x_1175_, v___x_909_);
v_untilProgram_x3f_1181_ = l_Lean_Syntax_getArg(v___x_1175_, v___x_903_);
lean_dec(v___x_1175_);
v___x_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1182_, 0, v_untilTk_x3f_1180_);
v___x_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1183_, 0, v_untilProgram_x3f_1181_);
v___y_1144_ = v_args_x3f_1170_;
v___y_1145_ = v_rbTk_x3f_1171_;
v___y_1146_ = v_lbTk_x3f_1169_;
v___y_1147_ = v___x_1174_;
v_untilTk_x3f_1148_ = v___x_1182_;
v_untilProgram_x3f_1149_ = v___x_1183_;
v___y_1150_ = v___y_1172_;
v___y_1151_ = v___y_1173_;
goto v___jp_1143_;
}
}
else
{
lean_object* v___x_1184_; 
lean_dec(v___x_1175_);
v___x_1184_ = lean_box(0);
v___y_1144_ = v_args_x3f_1170_;
v___y_1145_ = v_rbTk_x3f_1171_;
v___y_1146_ = v_lbTk_x3f_1169_;
v___y_1147_ = v___x_1174_;
v_untilTk_x3f_1148_ = v___x_1184_;
v_untilProgram_x3f_1149_ = v___x_1184_;
v___y_1150_ = v___y_1172_;
v___y_1151_ = v___y_1173_;
goto v___jp_1143_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtVCGen___boxed(lean_object* v_x_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l_Lean_Fmt_fmtVCGen(v_x_1199_, v_a_1200_, v_a_1201_);
lean_dec_ref(v_a_1200_);
return v_res_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1(){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1209_ = l_Lean_Fmt_fmtAttribute;
v___x_1210_ = ((lean_object*)(l_Lean_Fmt_fmtVCGen___closed__1));
v___x_1211_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___closed__1));
v___x_1212_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtVCGen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1209_, v___x_1210_, v___x_1211_, v___x_1212_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___boxed(lean_object* v_a_1215_){
_start:
{
lean_object* v_res_1216_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1();
v_res_1216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1216_, 0, _res.v0);
}
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindVCGen(lean_object* v_x_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = ((lean_object*)(l_Lean_Fmt_fmtGrindVCGen___closed__1));
lean_inc(v_x_1224_);
v___x_1228_ = l_Lean_Syntax_isOfKind(v_x_1224_, v___x_1227_);
if (v___x_1228_ == 0)
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
lean_dec(v_x_1224_);
v___x_1229_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
lean_ctor_set(v___x_1230_, 1, v_a_1226_);
return v___x_1230_;
}
else
{
lean_object* v___x_1231_; lean_object* v_cfg_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
v___x_1231_ = lean_unsigned_to_nat(1u);
v_cfg_1232_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1231_);
v___x_1233_ = ((lean_object*)(l_Lean_Fmt_fmtVCGen___closed__3));
lean_inc(v_cfg_1232_);
v___x_1234_ = l_Lean_Syntax_isOfKind(v_cfg_1232_, v___x_1233_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v_a_1226_);
return v___x_1236_;
}
else
{
lean_object* v___x_1237_; lean_object* v_vcgenTk_1238_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1333_; lean_object* v___y_1334_; lean_object* v___y_1335_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v_simpTk_x3f_1354_; lean_object* v_simpLbTk_x3f_1355_; lean_object* v_simpArgs_x3f_1356_; lean_object* v_simpRbTk_x3f_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___x_1369_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1374_; lean_object* v___y_1375_; lean_object* v___y_1376_; lean_object* v___y_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v_invariantAlts_x3f_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v_framesTk_x3f_1407_; lean_object* v_frameAlts_x3f_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v_untilTk_x3f_1429_; lean_object* v_untilProgram_x3f_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v_lbTk_x3f_1450_; lean_object* v_args_x3f_1451_; lean_object* v_rbTk_x3f_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v___x_1237_ = lean_unsigned_to_nat(0u);
v_vcgenTk_1238_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1237_);
v___x_1369_ = lean_unsigned_to_nat(2u);
v___x_1466_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1369_);
v___x_1467_ = l_Lean_Syntax_isNone(v___x_1466_);
if (v___x_1467_ == 0)
{
lean_object* v___x_1468_; uint8_t v___x_1469_; 
v___x_1468_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1466_);
v___x_1469_ = l_Lean_Syntax_matchesNull(v___x_1466_, v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_dec(v___x_1466_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1470_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v_a_1226_);
return v___x_1471_;
}
else
{
lean_object* v_lbTk_x3f_1472_; lean_object* v___x_1473_; lean_object* v_rbTk_x3f_1474_; lean_object* v_args_x3f_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v_lbTk_x3f_1472_ = l_Lean_Syntax_getArg(v___x_1466_, v___x_1237_);
v___x_1473_ = l_Lean_Syntax_getArg(v___x_1466_, v___x_1231_);
v_rbTk_x3f_1474_ = l_Lean_Syntax_getArg(v___x_1466_, v___x_1369_);
lean_dec(v___x_1466_);
v_args_x3f_1475_ = l_Lean_Syntax_getArgs(v___x_1473_);
lean_dec(v___x_1473_);
v___x_1476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1476_, 0, v_lbTk_x3f_1472_);
v___x_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1477_, 0, v_args_x3f_1475_);
v___x_1478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1478_, 0, v_rbTk_x3f_1474_);
v_lbTk_x3f_1450_ = v___x_1476_;
v_args_x3f_1451_ = v___x_1477_;
v_rbTk_x3f_1452_ = v___x_1478_;
v___y_1453_ = v_a_1225_;
v___y_1454_ = v_a_1226_;
goto v___jp_1449_;
}
}
else
{
lean_object* v___x_1479_; 
lean_dec(v___x_1466_);
v___x_1479_ = lean_box(0);
v_lbTk_x3f_1450_ = v___x_1479_;
v_args_x3f_1451_ = v___x_1479_;
v_rbTk_x3f_1452_ = v___x_1479_;
v___y_1453_ = v_a_1225_;
v___y_1454_ = v_a_1226_;
goto v___jp_1449_;
}
v___jp_1239_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1254_ = lean_box(0);
v___x_1255_ = l_Lean_Fmt_fmtVCGenLike(v_vcgenTk_1238_, v_cfg_1232_, v___y_1250_, v___y_1242_, v___y_1240_, v___y_1243_, v___y_1252_, v___y_1247_, v___y_1248_, v___y_1241_, v___y_1251_, v___y_1245_, v___y_1253_, v___y_1249_, v___x_1254_, v___x_1254_, v___y_1246_, v___y_1244_);
return v___x_1255_;
}
v___jp_1256_:
{
if (!lean_is_scalar(v___y_1267_))
{
lean_object* v_val_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1279_; 
v_val_1272_ = lean_ctor_get(v___y_1267_, 0);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___y_1267_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1274_ = v___y_1267_;
v_isShared_1275_ = v_isSharedCheck_1279_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_val_1272_);
lean_dec(v___y_1267_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1279_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1277_; 
if (v_isShared_1275_ == 0)
{
v___x_1277_ = v___x_1274_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_val_1272_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
v___y_1240_ = v___y_1257_;
v___y_1241_ = v___y_1270_;
v___y_1242_ = v___y_1258_;
v___y_1243_ = v___y_1259_;
v___y_1244_ = v___y_1260_;
v___y_1245_ = v___y_1261_;
v___y_1246_ = v___y_1262_;
v___y_1247_ = v___y_1263_;
v___y_1248_ = v___y_1264_;
v___y_1249_ = v___y_1265_;
v___y_1250_ = v___y_1266_;
v___y_1251_ = v___y_1268_;
v___y_1252_ = v___y_1269_;
v___y_1253_ = v___x_1277_;
goto v___jp_1239_;
}
}
}
else
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_box(0);
v___y_1240_ = v___y_1257_;
v___y_1241_ = v___y_1270_;
v___y_1242_ = v___y_1258_;
v___y_1243_ = v___y_1259_;
v___y_1244_ = v___y_1260_;
v___y_1245_ = v___y_1261_;
v___y_1246_ = v___y_1262_;
v___y_1247_ = v___y_1263_;
v___y_1248_ = v___y_1264_;
v___y_1249_ = v___y_1265_;
v___y_1250_ = v___y_1266_;
v___y_1251_ = v___y_1268_;
v___y_1252_ = v___y_1269_;
v___y_1253_ = v___x_1271_;
goto v___jp_1239_;
}
}
v___jp_1280_:
{
if (!lean_is_scalar(v___y_1282_))
{
lean_object* v_val_1296_; lean_object* v___x_1298_; uint8_t v_isShared_1299_; uint8_t v_isSharedCheck_1303_; 
v_val_1296_ = lean_ctor_get(v___y_1282_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___y_1282_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1298_ = v___y_1282_;
v_isShared_1299_ = v_isSharedCheck_1303_;
goto v_resetjp_1297_;
}
else
{
lean_inc(v_val_1296_);
lean_dec(v___y_1282_);
v___x_1298_ = lean_box(0);
v_isShared_1299_ = v_isSharedCheck_1303_;
goto v_resetjp_1297_;
}
v_resetjp_1297_:
{
lean_object* v___x_1301_; 
if (v_isShared_1299_ == 0)
{
v___x_1301_ = v___x_1298_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_val_1296_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
v___y_1257_ = v___y_1281_;
v___y_1258_ = v___y_1283_;
v___y_1259_ = v___y_1284_;
v___y_1260_ = v___y_1285_;
v___y_1261_ = v___y_1286_;
v___y_1262_ = v___y_1287_;
v___y_1263_ = v___y_1288_;
v___y_1264_ = v___y_1294_;
v___y_1265_ = v___y_1289_;
v___y_1266_ = v___y_1290_;
v___y_1267_ = v___y_1291_;
v___y_1268_ = v___y_1292_;
v___y_1269_ = v___y_1293_;
v___y_1270_ = v___x_1301_;
goto v___jp_1256_;
}
}
}
else
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_box(0);
v___y_1257_ = v___y_1281_;
v___y_1258_ = v___y_1283_;
v___y_1259_ = v___y_1284_;
v___y_1260_ = v___y_1285_;
v___y_1261_ = v___y_1286_;
v___y_1262_ = v___y_1287_;
v___y_1263_ = v___y_1288_;
v___y_1264_ = v___y_1294_;
v___y_1265_ = v___y_1289_;
v___y_1266_ = v___y_1290_;
v___y_1267_ = v___y_1291_;
v___y_1268_ = v___y_1292_;
v___y_1269_ = v___y_1293_;
v___y_1270_ = v___x_1295_;
goto v___jp_1256_;
}
}
v___jp_1304_:
{
if (!lean_is_scalar(v___y_1306_))
{
lean_object* v_val_1320_; 
v_val_1320_ = lean_ctor_get(v___y_1306_, 0);
lean_inc(v_val_1320_);
lean_dec_ref_known(v___y_1306_, 1);
v___y_1281_ = v___y_1305_;
v___y_1282_ = v___y_1307_;
v___y_1283_ = v___y_1308_;
v___y_1284_ = v___y_1309_;
v___y_1285_ = v___y_1310_;
v___y_1286_ = v___y_1311_;
v___y_1287_ = v___y_1312_;
v___y_1288_ = v___y_1313_;
v___y_1289_ = v___y_1314_;
v___y_1290_ = v___y_1315_;
v___y_1291_ = v___y_1316_;
v___y_1292_ = v___y_1317_;
v___y_1293_ = v___y_1318_;
v___y_1294_ = v_val_1320_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1319_; 
v___x_1319_ = ((lean_object*)(l_Lean_Fmt_fmtVCGenSimpArgs___closed__2));
v___y_1281_ = v___y_1305_;
v___y_1282_ = v___y_1307_;
v___y_1283_ = v___y_1308_;
v___y_1284_ = v___y_1309_;
v___y_1285_ = v___y_1310_;
v___y_1286_ = v___y_1311_;
v___y_1287_ = v___y_1312_;
v___y_1288_ = v___y_1313_;
v___y_1289_ = v___y_1314_;
v___y_1290_ = v___y_1315_;
v___y_1291_ = v___y_1316_;
v___y_1292_ = v___y_1317_;
v___y_1293_ = v___y_1318_;
v___y_1294_ = v___x_1319_;
goto v___jp_1280_;
}
}
v___jp_1321_:
{
if (!lean_is_scalar(v___y_1327_))
{
lean_object* v_val_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1344_; 
v_val_1337_ = lean_ctor_get(v___y_1327_, 0);
v_isSharedCheck_1344_ = !lean_is_exclusive(v___y_1327_);
if (v_isSharedCheck_1344_ == 0)
{
v___x_1339_ = v___y_1327_;
v_isShared_1340_ = v_isSharedCheck_1344_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_val_1337_);
lean_dec(v___y_1327_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1344_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1342_; 
if (v_isShared_1340_ == 0)
{
v___x_1342_ = v___x_1339_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_val_1337_);
v___x_1342_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
v___y_1305_ = v___y_1322_;
v___y_1306_ = v___y_1323_;
v___y_1307_ = v___y_1324_;
v___y_1308_ = v___y_1335_;
v___y_1309_ = v___y_1325_;
v___y_1310_ = v___y_1326_;
v___y_1311_ = v___y_1328_;
v___y_1312_ = v___y_1329_;
v___y_1313_ = v___y_1330_;
v___y_1314_ = v___y_1331_;
v___y_1315_ = v___y_1332_;
v___y_1316_ = v___y_1333_;
v___y_1317_ = v___y_1334_;
v___y_1318_ = v___x_1342_;
goto v___jp_1304_;
}
}
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_box(0);
v___y_1305_ = v___y_1322_;
v___y_1306_ = v___y_1323_;
v___y_1307_ = v___y_1324_;
v___y_1308_ = v___y_1335_;
v___y_1309_ = v___y_1325_;
v___y_1310_ = v___y_1326_;
v___y_1311_ = v___y_1328_;
v___y_1312_ = v___y_1329_;
v___y_1313_ = v___y_1330_;
v___y_1314_ = v___y_1331_;
v___y_1315_ = v___y_1332_;
v___y_1316_ = v___y_1333_;
v___y_1317_ = v___y_1334_;
v___y_1318_ = v___x_1336_;
goto v___jp_1304_;
}
}
v___jp_1345_:
{
if (!lean_is_scalar(v___y_1351_))
{
lean_object* v_val_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1368_; 
v_val_1361_ = lean_ctor_get(v___y_1351_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___y_1351_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1363_ = v___y_1351_;
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_val_1361_);
lean_dec(v___y_1351_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_val_1361_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
v___y_1322_ = v___y_1348_;
v___y_1323_ = v___y_1347_;
v___y_1324_ = v___y_1350_;
v___y_1325_ = v___y_1352_;
v___y_1326_ = v___y_1359_;
v___y_1327_ = v___y_1353_;
v___y_1328_ = v_simpLbTk_x3f_1355_;
v___y_1329_ = v___y_1358_;
v___y_1330_ = v___y_1346_;
v___y_1331_ = v_simpRbTk_x3f_1357_;
v___y_1332_ = v___y_1349_;
v___y_1333_ = v_simpArgs_x3f_1356_;
v___y_1334_ = v_simpTk_x3f_1354_;
v___y_1335_ = v___x_1366_;
goto v___jp_1321_;
}
}
}
else
{
lean_object* v___x_1360_; 
v___x_1360_ = lean_box(0);
v___y_1322_ = v___y_1348_;
v___y_1323_ = v___y_1347_;
v___y_1324_ = v___y_1350_;
v___y_1325_ = v___y_1352_;
v___y_1326_ = v___y_1359_;
v___y_1327_ = v___y_1353_;
v___y_1328_ = v_simpLbTk_x3f_1355_;
v___y_1329_ = v___y_1358_;
v___y_1330_ = v___y_1346_;
v___y_1331_ = v_simpRbTk_x3f_1357_;
v___y_1332_ = v___y_1349_;
v___y_1333_ = v_simpArgs_x3f_1356_;
v___y_1334_ = v_simpTk_x3f_1354_;
v___y_1335_ = v___x_1360_;
goto v___jp_1321_;
}
}
v___jp_1370_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; uint8_t v___x_1385_; 
v___x_1383_ = lean_unsigned_to_nat(6u);
v___x_1384_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1383_);
lean_dec(v_x_1224_);
v___x_1385_ = l_Lean_Syntax_isNone(v___x_1384_);
if (v___x_1385_ == 0)
{
uint8_t v___x_1386_; 
lean_inc(v___x_1384_);
v___x_1386_ = l_Lean_Syntax_matchesNull(v___x_1384_, v___y_1377_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
lean_dec(v___x_1384_);
lean_dec(v_invariantAlts_x3f_1380_);
lean_dec(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec(v___y_1371_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
v___x_1387_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
lean_ctor_set(v___x_1388_, 1, v___y_1382_);
return v___x_1388_;
}
else
{
lean_object* v_simpTk_x3f_1389_; lean_object* v_simpLbTk_x3f_1390_; lean_object* v___x_1391_; lean_object* v_simpRbTk_x3f_1392_; lean_object* v_simpArgs_x3f_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; 
v_simpTk_x3f_1389_ = l_Lean_Syntax_getArg(v___x_1384_, v___x_1237_);
v_simpLbTk_x3f_1390_ = l_Lean_Syntax_getArg(v___x_1384_, v___x_1231_);
v___x_1391_ = l_Lean_Syntax_getArg(v___x_1384_, v___x_1369_);
v_simpRbTk_x3f_1392_ = l_Lean_Syntax_getArg(v___x_1384_, v___y_1372_);
lean_dec(v___x_1384_);
v_simpArgs_x3f_1393_ = l_Lean_Syntax_getArgs(v___x_1391_);
lean_dec(v___x_1391_);
v___x_1394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1394_, 0, v_simpTk_x3f_1389_);
v___x_1395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1395_, 0, v_simpLbTk_x3f_1390_);
v___x_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1396_, 0, v_simpArgs_x3f_1393_);
v___x_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1397_, 0, v_simpRbTk_x3f_1392_);
v___y_1346_ = v___y_1371_;
v___y_1347_ = v___y_1374_;
v___y_1348_ = v___y_1373_;
v___y_1349_ = v___y_1375_;
v___y_1350_ = v_invariantAlts_x3f_1380_;
v___y_1351_ = v___y_1376_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v_simpTk_x3f_1354_ = v___x_1394_;
v_simpLbTk_x3f_1355_ = v___x_1395_;
v_simpArgs_x3f_1356_ = v___x_1396_;
v_simpRbTk_x3f_1357_ = v___x_1397_;
v___y_1358_ = v___y_1381_;
v___y_1359_ = v___y_1382_;
goto v___jp_1345_;
}
}
else
{
lean_object* v___x_1398_; 
lean_dec(v___x_1384_);
v___x_1398_ = lean_box(0);
v___y_1346_ = v___y_1371_;
v___y_1347_ = v___y_1374_;
v___y_1348_ = v___y_1373_;
v___y_1349_ = v___y_1375_;
v___y_1350_ = v_invariantAlts_x3f_1380_;
v___y_1351_ = v___y_1376_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v_simpTk_x3f_1354_ = v___x_1398_;
v_simpLbTk_x3f_1355_ = v___x_1398_;
v_simpArgs_x3f_1356_ = v___x_1398_;
v_simpRbTk_x3f_1357_ = v___x_1398_;
v___y_1358_ = v___y_1381_;
v___y_1359_ = v___y_1382_;
goto v___jp_1345_;
}
}
v___jp_1399_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v___x_1411_ = lean_unsigned_to_nat(5u);
v___x_1412_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1411_);
v___x_1413_ = l_Lean_Syntax_isNone(v___x_1412_);
if (v___x_1413_ == 0)
{
uint8_t v___x_1414_; 
lean_inc(v___x_1412_);
v___x_1414_ = l_Lean_Syntax_matchesNull(v___x_1412_, v___x_1231_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec(v___x_1412_);
lean_dec(v_frameAlts_x3f_1408_);
lean_dec(v_framesTk_x3f_1407_);
lean_dec(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1415_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
lean_ctor_set(v___x_1416_, 1, v___y_1410_);
return v___x_1416_;
}
else
{
lean_object* v_invariantAlts_x3f_1417_; lean_object* v___x_1418_; uint8_t v___x_1419_; 
v_invariantAlts_x3f_1417_ = l_Lean_Syntax_getArg(v___x_1412_, v___x_1237_);
lean_dec(v___x_1412_);
v___x_1418_ = ((lean_object*)(l_Lean_Fmt_fmtInvariantAlts___closed__1));
lean_inc(v_invariantAlts_x3f_1417_);
v___x_1419_ = l_Lean_Syntax_isOfKind(v_invariantAlts_x3f_1417_, v___x_1418_);
if (v___x_1419_ == 0)
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
lean_dec(v_invariantAlts_x3f_1417_);
lean_dec(v_frameAlts_x3f_1408_);
lean_dec(v_framesTk_x3f_1407_);
lean_dec(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1420_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
lean_ctor_set(v___x_1421_, 1, v___y_1410_);
return v___x_1421_;
}
else
{
lean_object* v___x_1422_; 
v___x_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1422_, 0, v_invariantAlts_x3f_1417_);
v___y_1371_ = v_framesTk_x3f_1407_;
v___y_1372_ = v___y_1400_;
v___y_1373_ = v___y_1401_;
v___y_1374_ = v_frameAlts_x3f_1408_;
v___y_1375_ = v___y_1402_;
v___y_1376_ = v___y_1403_;
v___y_1377_ = v___y_1404_;
v___y_1378_ = v___y_1405_;
v___y_1379_ = v___y_1406_;
v_invariantAlts_x3f_1380_ = v___x_1422_;
v___y_1381_ = v___y_1409_;
v___y_1382_ = v___y_1410_;
goto v___jp_1370_;
}
}
}
else
{
lean_object* v___x_1423_; 
lean_dec(v___x_1412_);
v___x_1423_ = lean_box(0);
v___y_1371_ = v_framesTk_x3f_1407_;
v___y_1372_ = v___y_1400_;
v___y_1373_ = v___y_1401_;
v___y_1374_ = v_frameAlts_x3f_1408_;
v___y_1375_ = v___y_1402_;
v___y_1376_ = v___y_1403_;
v___y_1377_ = v___y_1404_;
v___y_1378_ = v___y_1405_;
v___y_1379_ = v___y_1406_;
v_invariantAlts_x3f_1380_ = v___x_1423_;
v___y_1381_ = v___y_1409_;
v___y_1382_ = v___y_1410_;
goto v___jp_1370_;
}
}
v___jp_1424_:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1433_ = lean_unsigned_to_nat(4u);
v___x_1434_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1433_);
v___x_1435_ = l_Lean_Syntax_isNone(v___x_1434_);
if (v___x_1435_ == 0)
{
uint8_t v___x_1436_; 
lean_inc(v___x_1434_);
v___x_1436_ = l_Lean_Syntax_matchesNull(v___x_1434_, v___x_1369_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
lean_dec(v___x_1434_);
lean_dec(v_untilProgram_x3f_1430_);
lean_dec(v_untilTk_x3f_1429_);
lean_dec(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec(v___y_1426_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1437_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1438_, 0, v___x_1437_);
lean_ctor_set(v___x_1438_, 1, v___y_1432_);
return v___x_1438_;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; size_t v_sz_1441_; size_t v___x_1442_; lean_object* v___x_1443_; 
v___x_1439_ = l_Lean_Syntax_getArg(v___x_1434_, v___x_1231_);
v___x_1440_ = l_Lean_Syntax_getArgs(v___x_1439_);
lean_dec(v___x_1439_);
v_sz_1441_ = lean_array_size(v___x_1440_);
v___x_1442_ = ((size_t)0ULL);
v___x_1443_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtVCGen_spec__0(v_sz_1441_, v___x_1442_, v___x_1440_);
if (!lean_is_scalar(v___x_1443_))
{
lean_object* v_framesTk_x3f_1446_; lean_object* v___x_1447_; 
v_framesTk_x3f_1446_ = l_Lean_Syntax_getArg(v___x_1434_, v___x_1237_);
lean_dec(v___x_1434_);
v___x_1447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1447_, 0, v_framesTk_x3f_1446_);
v___y_1400_ = v___y_1425_;
v___y_1401_ = v___y_1426_;
v___y_1402_ = v___y_1427_;
v___y_1403_ = v___y_1428_;
v___y_1404_ = v___x_1433_;
v___y_1405_ = v_untilTk_x3f_1429_;
v___y_1406_ = v_untilProgram_x3f_1430_;
v_framesTk_x3f_1407_ = v___x_1447_;
v_frameAlts_x3f_1408_ = v___x_1443_;
v___y_1409_ = v___y_1431_;
v___y_1410_ = v___y_1432_;
goto v___jp_1399_;
}
else
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
lean_dec(v___x_1434_);
lean_dec(v_untilProgram_x3f_1430_);
lean_dec(v_untilTk_x3f_1429_);
lean_dec(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec(v___y_1426_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
lean_ctor_set(v___x_1445_, 1, v___y_1432_);
return v___x_1445_;
}
}
}
else
{
lean_object* v___x_1448_; 
lean_dec(v___x_1434_);
v___x_1448_ = lean_box(0);
v___y_1400_ = v___y_1425_;
v___y_1401_ = v___y_1426_;
v___y_1402_ = v___y_1427_;
v___y_1403_ = v___y_1428_;
v___y_1404_ = v___x_1433_;
v___y_1405_ = v_untilTk_x3f_1429_;
v___y_1406_ = v_untilProgram_x3f_1430_;
v_framesTk_x3f_1407_ = v___x_1448_;
v_frameAlts_x3f_1408_ = v___x_1448_;
v___y_1409_ = v___y_1431_;
v___y_1410_ = v___y_1432_;
goto v___jp_1399_;
}
}
v___jp_1449_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1455_ = lean_unsigned_to_nat(3u);
v___x_1456_ = l_Lean_Syntax_getArg(v_x_1224_, v___x_1455_);
v___x_1457_ = l_Lean_Syntax_isNone(v___x_1456_);
if (v___x_1457_ == 0)
{
uint8_t v___x_1458_; 
lean_inc(v___x_1456_);
v___x_1458_ = l_Lean_Syntax_matchesNull(v___x_1456_, v___x_1369_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
lean_dec(v___x_1456_);
lean_dec(v_rbTk_x3f_1452_);
lean_dec(v_args_x3f_1451_);
lean_dec(v_lbTk_x3f_1450_);
lean_dec(v_vcgenTk_1238_);
lean_dec(v_cfg_1232_);
lean_dec(v_x_1224_);
v___x_1459_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
lean_ctor_set(v___x_1460_, 1, v___y_1454_);
return v___x_1460_;
}
else
{
lean_object* v_untilTk_x3f_1461_; lean_object* v_untilProgram_x3f_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v_untilTk_x3f_1461_ = l_Lean_Syntax_getArg(v___x_1456_, v___x_1237_);
v_untilProgram_x3f_1462_ = l_Lean_Syntax_getArg(v___x_1456_, v___x_1231_);
lean_dec(v___x_1456_);
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v_untilTk_x3f_1461_);
v___x_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1464_, 0, v_untilProgram_x3f_1462_);
v___y_1425_ = v___x_1455_;
v___y_1426_ = v_rbTk_x3f_1452_;
v___y_1427_ = v_lbTk_x3f_1450_;
v___y_1428_ = v_args_x3f_1451_;
v_untilTk_x3f_1429_ = v___x_1463_;
v_untilProgram_x3f_1430_ = v___x_1464_;
v___y_1431_ = v___y_1453_;
v___y_1432_ = v___y_1454_;
goto v___jp_1424_;
}
}
else
{
lean_object* v___x_1465_; 
lean_dec(v___x_1456_);
v___x_1465_ = lean_box(0);
v___y_1425_ = v___x_1455_;
v___y_1426_ = v_rbTk_x3f_1452_;
v___y_1427_ = v_lbTk_x3f_1450_;
v___y_1428_ = v_args_x3f_1451_;
v_untilTk_x3f_1429_ = v___x_1465_;
v_untilProgram_x3f_1430_ = v___x_1465_;
v___y_1431_ = v___y_1453_;
v___y_1432_ = v___y_1454_;
goto v___jp_1424_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindVCGen___boxed(lean_object* v_x_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l_Lean_Fmt_fmtGrindVCGen(v_x_1480_, v_a_1481_, v_a_1482_);
lean_dec_ref(v_a_1481_);
return v_res_1483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1(){
_start:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1490_ = l_Lean_Fmt_fmtAttribute;
v___x_1491_ = ((lean_object*)(l_Lean_Fmt_fmtGrindVCGen___closed__1));
v___x_1492_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___closed__1));
v___x_1493_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindVCGen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1490_, v___x_1491_, v___x_1492_, v___x_1493_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___boxed(lean_object* v_a_1496_){
_start:
{
lean_object* v_res_1497_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1();
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
return v_res_1497_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtSpecAttr___regBuiltin_Lean_Fmt_fmtSpecAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtInvariantAlts___regBuiltin_Lean_Fmt_fmtInvariantAlts__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeGrind___regBuiltin_Lean_Fmt_fmtVCGenDischargeGrind__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGenDischargeTactic___regBuiltin_Lean_Fmt_fmtVCGenDischargeTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtVCGen___regBuiltin_Lean_Fmt_fmtVCGen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_WP_Tactic_0__Lean_Fmt_fmtGrindVCGen___regBuiltin_Lean_Fmt_fmtGrindVCGen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Std_WP_Tactic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Std_WP_Tactic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Std_WP_Tactic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Std_WP_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Std_WP_Tactic(builtin);
}
#ifdef __cplusplus
}
#endif
