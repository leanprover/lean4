// Lean compiler output
// Module: Lean.Elab.DeprecatedSyntax.FormatReplacement
// Imports: public import Lean.CoreM import Lean.Meta.TryThis import Lean.PrettyPrinter.Formatter import Lean.PrettyPrinter.Parenthesizer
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
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_parseTokenCore(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_instBEqError_beq(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_needsTokenSeparator(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Parser_getTokenTable(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_Traverser_fromSyntax(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_parenthesizeCategoryCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_Parser_maxPrec;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_Tactic_TryThis_getIndentAndColumn(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_SuggestionText_prettyExtra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTrailingSize(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__1 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__1_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__5 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__5_value),LEAN_SCALAR_PTR_LITERAL(117, 253, 122, 28, 77, 248, 149, 120)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__7 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__7_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__8 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__8_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__10 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__10_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__12 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__12_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__13 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__13_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__14 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__14_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__15 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__15_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__5_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__17 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__15_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__17_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__19 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__19_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__19_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__20 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__20_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__21 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__21_value;
static lean_once_cell_t l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__23 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__23_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "DeprecatedSyntax"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__24 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__24_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__23_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__24_value),LEAN_SCALAR_PTR_LITERAL(10, 222, 164, 70, 82, 80, 248, 201)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__25_value)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__26 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__26_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__26_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__27 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__27_value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__28 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__28_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__28_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__29 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__29_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__0 = (const lean_object*)&l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__0_value;
static const lean_string_object l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__1 = (const lean_object*)&l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DeprecatedSyntax_formatReplacement(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_DeprecatedSyntax_formatReplacement___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences(lean_object* v_cat_4_, lean_object* v_stx_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___y_17_; uint8_t v___y_18_; 
v___x_9_ = lean_unsigned_to_nat(0u);
v___x_10_ = lean_box(0);
v___x_11_ = 0;
v___x_12_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___closed__0));
v___x_13_ = l_Lean_Syntax_Traverser_fromSyntax(v_stx_5_);
v___x_14_ = lean_box(0);
v___x_15_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_15_, 0, v___x_13_);
lean_ctor_set(v___x_15_, 1, v___x_14_);
lean_ctor_set(v___x_15_, 2, v___x_10_);
lean_ctor_set(v___x_15_, 3, v___x_14_);
lean_ctor_set(v___x_15_, 4, v___x_14_);
lean_ctor_set(v___x_15_, 5, v___x_10_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*6, v___x_11_);
v___x_16_ = lean_st_mk_ref(v___x_15_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Parenthesizer_parenthesizeCategoryCore(v_cat_4_, v___x_9_, v___x_12_, v___x_16_, v_a_6_, v_a_7_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___x_19_; lean_object* v_minPrec_20_; lean_object* v_trailPrec_21_; lean_object* v_trailCat_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v_tag_25_; 
lean_dec(v___y_17_);
v___x_19_ = lean_st_ref_get(v___x_16_);
lean_dec(v___x_16_);
v_minPrec_20_ = lean_ctor_get(v___x_19_, 3);
lean_inc(v_minPrec_20_);
v_trailPrec_21_ = lean_ctor_get(v___x_19_, 4);
lean_inc(v_trailPrec_21_);
v_trailCat_22_ = lean_ctor_get(v___x_19_, 5);
lean_inc(v_trailCat_22_);
lean_dec(v___x_19_);
v___x_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_23_, 0, v_trailPrec_21_);
lean_ctor_set(v___x_23_, 1, v_trailCat_22_);
v___x_24_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_24_, 0, v_minPrec_20_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
v_tag_25_ = 0;
struct lean_results_1 _res = {v___x_24_, v_tag_25_};
return _res;
}
else
{
uint8_t v_tag_26_; 
lean_dec(v___x_16_);
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_26_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences___boxed(lean_object* v_cat_27_, lean_object* v_stx_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences(v_cat_27_, v_stx_28_, v_a_29_, v_a_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v_a_30_);
lean_dec_ref(v_a_29_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly(lean_object* v_cat_33_, lean_object* v_stx_34_, lean_object* v_newStx_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___y_39_; uint8_t v___y_40_; 
lean_inc(v_cat_33_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences(v_cat_33_, v_stx_34_, v_a_36_, v_a_37_);
v___y_39_ = _res.v0;
v___y_40_ = _res.v1;
}
if (v___y_40_ == 0)
{
lean_object* v_snd_41_; lean_object* v_fst_42_; lean_object* v_fst_43_; lean_object* v_snd_44_; lean_object* v___y_45_; uint8_t v___y_46_; 
v_snd_41_ = lean_ctor_get(v___y_39_, 1);
lean_inc(v_snd_41_);
v_fst_42_ = lean_ctor_get(v___y_39_, 0);
lean_inc(v_fst_42_);
lean_dec(v___y_39_);
v_fst_43_ = lean_ctor_get(v_snd_41_, 0);
lean_inc(v_fst_43_);
v_snd_44_ = lean_ctor_get(v_snd_41_, 1);
lean_inc(v_snd_44_);
lean_dec(v_snd_41_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_syntaxPrecedences(v_cat_33_, v_newStx_35_, v_a_36_, v_a_37_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
if (v___y_46_ == 0)
{
lean_object* v___y_48_; uint8_t v___y_49_; lean_object* v___y_50_; lean_object* v_fst_56_; lean_object* v_snd_57_; uint8_t v___y_59_; lean_object* v___y_60_; uint8_t v___y_64_; lean_object* v_fst_67_; 
v_fst_56_ = lean_ctor_get(v___y_45_, 0);
lean_inc(v_fst_56_);
v_snd_57_ = lean_ctor_get(v___y_45_, 1);
lean_inc(v_snd_57_);
lean_dec(v___y_45_);
v_fst_67_ = lean_ctor_get(v_snd_57_, 0);
lean_inc(v_fst_67_);
if (!lean_is_scalar(v_fst_67_))
{
if (!lean_is_scalar(v_fst_43_))
{
lean_object* v_snd_70_; lean_object* v_val_71_; lean_object* v_val_72_; uint8_t v___x_73_; 
v_snd_70_ = lean_ctor_get(v_snd_57_, 1);
lean_inc(v_snd_70_);
lean_dec(v_snd_57_);
v_val_71_ = lean_ctor_get(v_fst_67_, 0);
lean_inc(v_val_71_);
lean_dec_ref_known(v_fst_67_, 1);
v_val_72_ = lean_ctor_get(v_fst_43_, 0);
lean_inc(v_val_72_);
lean_dec_ref_known(v_fst_43_, 1);
v___x_73_ = lean_name_eq(v_snd_70_, v_snd_44_);
lean_dec(v_snd_44_);
lean_dec(v_snd_70_);
if (v___x_73_ == 0)
{
lean_dec(v_val_72_);
lean_dec(v_val_71_);
v___y_64_ = v___x_73_;
goto v___jp_63_;
}
else
{
uint8_t v___x_74_; 
v___x_74_ = lean_nat_dec_le(v_val_72_, v_val_71_);
lean_dec(v_val_71_);
lean_dec(v_val_72_);
v___y_64_ = v___x_74_;
goto v___jp_63_;
}
}
else
{
uint8_t v___x_69_; 
lean_dec_ref_known(v_fst_67_, 1);
lean_dec(v_snd_57_);
lean_dec(v_snd_44_);
v___x_69_ = 0;
v___y_64_ = v___x_69_;
goto v___jp_63_;
}
}
else
{
uint8_t v___x_68_; 
lean_dec(v_snd_57_);
lean_dec(v_snd_44_);
lean_dec(v_fst_43_);
v___x_68_ = 1;
v___y_64_ = v___x_68_;
goto v___jp_63_;
}
v___jp_47_:
{
uint8_t v___x_51_; 
v___x_51_ = lean_nat_dec_le(v___y_48_, v___y_50_);
lean_dec(v___y_50_);
lean_dec(v___y_48_);
if (v___x_51_ == 0)
{
uint8_t v_tag_52_; lean_object* v___x_53_; 
v_tag_52_ = 0;
v___x_53_ = lean_box(v___x_51_);
struct lean_results_1 _res = {v___x_53_, v_tag_52_};
return _res;
}
else
{
uint8_t v_tag_54_; lean_object* v___x_55_; 
v_tag_54_ = 0;
v___x_55_ = lean_box(v___y_49_);
struct lean_results_1 _res = {v___x_55_, v_tag_54_};
return _res;
}
}
v___jp_58_:
{
if (!lean_is_scalar(v_fst_56_))
{
lean_object* v_val_62_; 
v_val_62_ = lean_ctor_get(v_fst_56_, 0);
lean_inc(v_val_62_);
lean_dec_ref_known(v_fst_56_, 1);
v___y_48_ = v___y_60_;
v___y_49_ = v___y_59_;
v___y_50_ = v_val_62_;
goto v___jp_47_;
}
else
{
lean_object* v___x_61_; 
v___x_61_ = lean_unsigned_to_nat(0u);
v___y_48_ = v___y_60_;
v___y_49_ = v___y_59_;
v___y_50_ = v___x_61_;
goto v___jp_47_;
}
}
v___jp_63_:
{
if (!lean_is_scalar(v_fst_42_))
{
lean_object* v_val_66_; 
v_val_66_ = lean_ctor_get(v_fst_42_, 0);
lean_inc(v_val_66_);
lean_dec_ref_known(v_fst_42_, 1);
v___y_59_ = v___y_64_;
v___y_60_ = v_val_66_;
goto v___jp_58_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Parser_maxPrec;
v___y_59_ = v___y_64_;
v___y_60_ = v___x_65_;
goto v___jp_58_;
}
}
}
else
{
uint8_t v_tag_75_; 
lean_dec(v_snd_44_);
lean_dec(v_fst_43_);
lean_dec(v_fst_42_);
v_tag_75_ = 1;
struct lean_results_1 _res = {v___y_45_, v_tag_75_};
return _res;
}
}
else
{
uint8_t v_tag_76_; 
lean_dec(v_newStx_35_);
lean_dec(v_cat_33_);
v_tag_76_ = 1;
struct lean_results_1 _res = {v___y_39_, v_tag_76_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly___boxed(lean_object* v_cat_77_, lean_object* v_stx_78_, lean_object* v_newStx_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly(v_cat_77_, v_stx_78_, v_newStx_79_, v_a_80_, v_a_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v_a_81_);
lean_dec_ref(v_a_80_);
return v_res_83_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22(void){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__21));
v___x_130_ = l_String_toRawSubstring_x27(v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement(lean_object* v_cat_145_, lean_object* v_stx_146_, lean_object* v_newStx_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v___x_151_; uint8_t v___x_152_; uint8_t v_a_154_; 
v___x_151_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__1));
v___x_152_ = lean_name_eq(v_cat_145_, v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__29));
v___x_202_ = lean_name_eq(v_cat_145_, v___x_201_);
if (v___x_202_ == 0)
{
uint8_t v_tag_203_; 
lean_dec(v_stx_146_);
lean_dec(v_cat_145_);
v_tag_203_ = 0;
struct lean_results_1 _res = {v_newStx_147_, v_tag_203_};
return _res;
}
else
{
goto v___jp_191_;
}
}
else
{
goto v___jp_191_;
}
v___jp_153_:
{
if (v___x_152_ == 0)
{
lean_object* v_ref_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v_tag_169_; 
v_ref_155_ = lean_ctor_get(v_a_148_, 2);
v___x_156_ = l_Lean_SourceInfo_fromRef(v_ref_155_, v___x_152_);
v___x_157_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__6));
v___x_158_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__7));
lean_inc_n(v___x_156_, 5);
v___x_159_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_156_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v___x_160_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__9));
v___x_161_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__11));
v___x_162_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__13));
v___x_163_ = l_Lean_Syntax_node1(v___x_156_, v___x_162_, v_newStx_147_);
v___x_164_ = l_Lean_Syntax_node1(v___x_156_, v___x_161_, v___x_163_);
v___x_165_ = l_Lean_Syntax_node1(v___x_156_, v___x_160_, v___x_164_);
v___x_166_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__14));
v___x_167_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_156_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = l_Lean_Syntax_node3(v___x_156_, v___x_157_, v___x_159_, v___x_165_, v___x_167_);
v_tag_169_ = 0;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
else
{
lean_object* v_toCold_170_; lean_object* v_ref_171_; lean_object* v_quotContext_172_; lean_object* v_currMacroScope_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v_tag_190_; 
v_toCold_170_ = lean_ctor_get(v_a_148_, 0);
v_ref_171_ = lean_ctor_get(v_a_148_, 2);
v_quotContext_172_ = lean_ctor_get(v_toCold_170_, 8);
v_currMacroScope_173_ = lean_ctor_get(v_toCold_170_, 9);
v___x_174_ = l_Lean_SourceInfo_fromRef(v_ref_171_, v_a_154_);
v___x_175_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__16));
v___x_176_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__18));
v___x_177_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__7));
lean_inc_n(v___x_174_, 5);
v___x_178_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_174_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
v___x_179_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__20));
v___x_180_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22, &l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22_once, _init_l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__22);
v___x_181_ = lean_box(0);
lean_inc(v_currMacroScope_173_);
lean_inc(v_quotContext_172_);
v___x_182_ = l_Lean_addMacroScope(v_quotContext_172_, v___x_181_, v_currMacroScope_173_);
v___x_183_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__27));
v___x_184_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_184_, 0, v___x_174_);
lean_ctor_set(v___x_184_, 1, v___x_180_);
lean_ctor_set(v___x_184_, 2, v___x_182_);
lean_ctor_set(v___x_184_, 3, v___x_183_);
v___x_185_ = l_Lean_Syntax_node1(v___x_174_, v___x_179_, v___x_184_);
v___x_186_ = l_Lean_Syntax_node2(v___x_174_, v___x_176_, v___x_178_, v___x_185_);
v___x_187_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__14));
v___x_188_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_174_);
lean_ctor_set(v___x_188_, 1, v___x_187_);
v___x_189_ = l_Lean_Syntax_node3(v___x_174_, v___x_175_, v___x_186_, v_newStx_147_, v___x_188_);
v_tag_190_ = 0;
struct lean_results_1 _res = {v___x_189_, v_tag_190_};
return _res;
}
}
v___jp_191_:
{
lean_object* v___y_192_; uint8_t v___y_193_; 
lean_inc(v_newStx_147_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_bindsAsTightly(v_cat_145_, v_stx_146_, v_newStx_147_, v_a_148_, v_a_149_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
uint8_t v___x_194_; 
v___x_194_ = lean_unbox(v___y_192_);
if (v___x_194_ == 0)
{
uint8_t v___x_195_; 
v___x_195_ = lean_unbox(v___y_192_);
lean_dec(v___y_192_);
v_a_154_ = v___x_195_;
goto v___jp_153_;
}
else
{
uint8_t v_tag_196_; 
lean_dec(v___y_192_);
v_tag_196_ = 0;
struct lean_results_1 _res = {v_newStx_147_, v_tag_196_};
return _res;
}
}
else
{
uint8_t v___x_197_; 
v___x_197_ = l_Lean_Exception_isInterrupt(v___y_192_);
if (v___x_197_ == 0)
{
uint8_t v___x_198_; 
lean_inc(v___y_192_);
v___x_198_ = l_Lean_Exception_isRuntime(v___y_192_);
if (v___x_198_ == 0)
{
lean_dec(v___y_192_);
v_a_154_ = v___x_198_;
goto v___jp_153_;
}
else
{
uint8_t v_tag_199_; 
lean_dec(v_newStx_147_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_199_};
return _res;
}
}
else
{
uint8_t v_tag_200_; 
lean_dec(v_newStx_147_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_200_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___boxed(lean_object* v_cat_204_, lean_object* v_stx_205_, lean_object* v_newStx_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement(v_cat_204_, v_stx_205_, v_newStx_206_, v_a_207_, v_a_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_210_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2(lean_object* v_x_211_, lean_object* v_x_212_){
_start:
{
if (!lean_is_scalar(v_x_211_))
{
if (!lean_is_scalar(v_x_212_))
{
lean_object* v_val_216_; lean_object* v_val_217_; uint8_t v___x_218_; 
v_val_216_ = lean_ctor_get(v_x_211_, 0);
v_val_217_ = lean_ctor_get(v_x_212_, 0);
v___x_218_ = l_Lean_Parser_instBEqError_beq(v_val_216_, v_val_217_);
return v___x_218_;
}
else
{
uint8_t v___x_215_; 
v___x_215_ = 0;
return v___x_215_;
}
}
else
{
if (!lean_is_scalar(v_x_212_))
{
uint8_t v___x_214_; 
v___x_214_ = 0;
return v___x_214_;
}
else
{
uint8_t v___x_213_; 
v___x_213_ = 1;
return v___x_213_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2___boxed(lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2(v_x_219_, v_x_220_);
lean_dec(v_x_220_);
lean_dec(v_x_219_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg(lean_object* v___x_223_, lean_object* v_right_224_, lean_object* v_a_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v_snd_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_284_; 
v_snd_229_ = lean_ctor_get(v_a_225_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_a_225_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; 
v_unused_285_ = lean_ctor_get(v_a_225_, 0);
lean_dec(v_unused_285_);
v___x_231_ = v_a_225_;
v_isShared_232_ = v_isSharedCheck_284_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_snd_229_);
lean_dec(v_a_225_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_284_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_233_ = lean_box(0);
v___x_234_ = lean_string_utf8_byte_size(v_snd_229_);
v___x_235_ = lean_unsigned_to_nat(0u);
v___x_236_ = lean_nat_dec_eq(v___x_234_, v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___y_237_; uint8_t v___y_238_; 
lean_inc_ref(v___x_223_);
lean_inc(v_snd_229_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_parseTokenCore(v_snd_229_, v___x_223_, v___y_226_, v___y_227_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
lean_object* v_stxStack_249_; lean_object* v_pos_250_; lean_object* v_errorMsg_251_; uint8_t v___x_252_; 
v_stxStack_249_ = lean_ctor_get(v___y_237_, 0);
lean_inc_ref(v_stxStack_249_);
v_pos_250_ = lean_ctor_get(v___y_237_, 2);
lean_inc(v_pos_250_);
v_errorMsg_251_ = lean_ctor_get(v___y_237_, 4);
lean_inc(v_errorMsg_251_);
lean_dec(v___y_237_);
v___x_252_ = l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2(v_errorMsg_251_, v___x_233_);
lean_dec(v_errorMsg_251_);
if (v___x_252_ == 0)
{
lean_dec(v_pos_250_);
lean_dec_ref(v_stxStack_249_);
goto v___jp_239_;
}
else
{
uint8_t v_decide_253_; 
v_decide_253_ = lean_nat_dec_eq(v_pos_250_, v___x_235_);
if (v_decide_253_ == 0)
{
uint8_t v_decide_254_; 
lean_del_object(v___x_231_);
v_decide_254_ = lean_nat_dec_eq(v_pos_250_, v___x_234_);
if (v_decide_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
lean_dec_ref(v_stxStack_249_);
lean_inc(v_snd_229_);
v___x_255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_255_, 0, v_snd_229_);
lean_ctor_set(v___x_255_, 1, v___x_235_);
lean_ctor_set(v___x_255_, 2, v___x_234_);
v___x_256_ = l_String_Slice_pos_x21(v___x_255_, v_pos_250_);
lean_dec(v_pos_250_);
lean_dec_ref_known(v___x_255_, 3);
v___x_257_ = lean_string_utf8_extract_fast(v_snd_229_, v___x_256_, v___x_234_);
lean_dec(v___x_256_);
lean_dec(v_snd_229_);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v___x_233_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
v_a_225_ = v___x_258_;
goto _start;
}
else
{
lean_object* v___y_261_; uint8_t v___y_262_; 
lean_dec(v_pos_250_);
lean_inc_ref(v___x_223_);
lean_inc_ref(v_right_224_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_parseTokenCore(v_right_224_, v___x_223_, v___y_226_, v___y_227_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
uint8_t v___y_264_; lean_object* v_stxStack_273_; lean_object* v_errorMsg_274_; uint8_t v___x_275_; 
v_stxStack_273_ = lean_ctor_get(v___y_261_, 0);
lean_inc_ref(v_stxStack_273_);
v_errorMsg_274_ = lean_ctor_get(v___y_261_, 4);
lean_inc(v_errorMsg_274_);
lean_dec(v___y_261_);
v___x_275_ = l_instBEqOption_beq___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__2(v_errorMsg_274_, v___x_233_);
lean_dec(v_errorMsg_274_);
if (v___x_275_ == 0)
{
lean_dec_ref(v_stxStack_273_);
v___y_264_ = v_decide_253_;
goto v___jp_263_;
}
else
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_273_);
lean_dec_ref(v_stxStack_273_);
v___x_277_ = l_Lean_Syntax_isIdent(v___x_276_);
lean_dec(v___x_276_);
v___y_264_ = v___x_277_;
goto v___jp_263_;
}
v___jp_263_:
{
lean_object* v___x_265_; uint8_t v___x_266_; lean_object* v___y_267_; uint8_t v___y_268_; 
v___x_265_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_249_);
lean_dec_ref(v_stxStack_249_);
v___x_266_ = l_Lean_Syntax_isIdent(v___x_265_);
lean_dec(v___x_265_);
lean_inc(v_snd_229_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_needsTokenSeparator(v_snd_229_, v_right_224_, v___x_266_, v___y_264_, v___x_223_, v___y_226_, v___y_227_);
v___y_267_ = _res.v0;
v___y_268_ = _res.v1;
}
lean_dec_ref(v_right_224_);
if (v___y_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v_tag_271_; 
v___x_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_269_, 0, v___y_267_);
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_snd_229_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
else
{
uint8_t v_tag_272_; 
lean_dec(v_snd_229_);
v_tag_272_ = 1;
struct lean_results_1 _res = {v___y_267_, v_tag_272_};
return _res;
}
}
}
else
{
uint8_t v_tag_278_; 
lean_dec_ref(v_stxStack_249_);
lean_dec(v_snd_229_);
lean_dec_ref(v_right_224_);
lean_dec_ref(v___x_223_);
v_tag_278_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_278_};
return _res;
}
}
}
else
{
lean_dec(v_pos_250_);
lean_dec_ref(v_stxStack_249_);
goto v___jp_239_;
}
}
v___jp_239_:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_240_ = lean_unsigned_to_nat(1u);
lean_inc(v_snd_229_);
v___x_241_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_241_, 0, v_snd_229_);
lean_ctor_set(v___x_241_, 1, v___x_235_);
lean_ctor_set(v___x_241_, 2, v___x_234_);
v___x_242_ = l_String_Slice_Pos_nextn(v___x_241_, v___x_235_, v___x_240_);
lean_dec_ref_known(v___x_241_, 3);
v___x_243_ = lean_string_utf8_extract_fast(v_snd_229_, v___x_242_, v___x_234_);
lean_dec(v___x_242_);
lean_dec(v_snd_229_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v___x_243_);
lean_ctor_set(v___x_231_, 0, v___x_233_);
v___x_245_ = v___x_231_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_248_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
v_a_225_ = v___x_245_;
goto _start;
}
}
}
else
{
uint8_t v_tag_279_; 
lean_del_object(v___x_231_);
lean_dec(v_snd_229_);
lean_dec_ref(v_right_224_);
lean_dec_ref(v___x_223_);
v_tag_279_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_279_};
return _res;
}
}
else
{
lean_object* v___x_281_; 
lean_dec_ref(v_right_224_);
lean_dec_ref(v___x_223_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v___x_233_);
v___x_281_ = v___x_231_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_snd_229_);
v___x_281_ = v_reuseFailAlloc_283_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
uint8_t v_tag_282_; 
v_tag_282_ = 0;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg___boxed(lean_object* v___x_286_, lean_object* v_right_287_, lean_object* v_a_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg(v___x_286_, v_right_287_, v_a_288_, v___y_289_, v___y_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1(lean_object* v_s_293_, lean_object* v_pos_294_){
_start:
{
lean_object* v_str_295_; lean_object* v_startInclusive_296_; lean_object* v_endExclusive_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v_decide_301_; 
v_str_295_ = lean_ctor_get(v_s_293_, 0);
v_startInclusive_296_ = lean_ctor_get(v_s_293_, 1);
v_endExclusive_297_ = lean_ctor_get(v_s_293_, 2);
v___x_298_ = lean_nat_add(v_startInclusive_296_, v_pos_294_);
v___x_299_ = lean_unsigned_to_nat(0u);
v___x_300_ = lean_nat_sub(v_endExclusive_297_, v___x_298_);
v_decide_301_ = lean_nat_dec_eq(v___x_299_, v___x_300_);
lean_dec(v___x_300_);
if (v_decide_301_ == 0)
{
uint32_t v___x_302_; uint32_t v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_string_utf8_get_fast(v_str_295_, v___x_298_);
v___x_303_ = 32;
v___x_304_ = lean_uint32_dec_eq(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
uint32_t v___x_305_; uint8_t v___x_306_; 
v___x_305_ = 9;
v___x_306_ = lean_uint32_dec_eq(v___x_302_, v___x_305_);
if (v___x_306_ == 0)
{
uint32_t v___x_307_; uint8_t v___x_308_; 
v___x_307_ = 13;
v___x_308_ = lean_uint32_dec_eq(v___x_302_, v___x_307_);
if (v___x_308_ == 0)
{
uint32_t v___x_309_; uint8_t v___x_310_; 
v___x_309_ = 10;
v___x_310_ = lean_uint32_dec_eq(v___x_302_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_311_ = lean_string_utf8_next_fast(v_str_295_, v___x_298_);
v___x_312_ = lean_nat_sub(v___x_311_, v___x_298_);
lean_dec(v___x_298_);
v___x_313_ = lean_nat_add(v_pos_294_, v___x_312_);
lean_dec(v___x_312_);
v___x_314_ = lean_nat_dec_lt(v_pos_294_, v___x_313_);
if (v___x_314_ == 0)
{
lean_dec(v___x_313_);
return v_pos_294_;
}
else
{
lean_dec(v_pos_294_);
v_pos_294_ = v___x_313_;
goto _start;
}
}
else
{
lean_dec(v___x_298_);
return v_pos_294_;
}
}
else
{
lean_dec(v___x_298_);
return v_pos_294_;
}
}
else
{
lean_dec(v___x_298_);
return v_pos_294_;
}
}
else
{
lean_dec(v___x_298_);
return v_pos_294_;
}
}
else
{
lean_dec(v___x_298_);
return v_pos_294_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1___boxed(lean_object* v_s_316_, lean_object* v_pos_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1(v_s_316_, v_pos_317_);
lean_dec_ref(v_s_316_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0(lean_object* v_s_319_, lean_object* v_pos_320_){
_start:
{
lean_object* v_str_321_; lean_object* v_startInclusive_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v_decide_326_; 
v_str_321_ = lean_ctor_get(v_s_319_, 0);
v_startInclusive_322_ = lean_ctor_get(v_s_319_, 1);
v___x_323_ = lean_nat_add(v_startInclusive_322_, v_pos_320_);
v___x_324_ = lean_nat_sub(v___x_323_, v_startInclusive_322_);
v___x_325_ = lean_unsigned_to_nat(0u);
v_decide_326_ = lean_nat_dec_eq(v___x_324_, v___x_325_);
if (v_decide_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; uint32_t v___x_332_; uint32_t v___x_333_; uint8_t v___x_334_; 
lean_inc(v_startInclusive_322_);
lean_inc_ref(v_str_321_);
v___x_327_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_327_, 0, v_str_321_);
lean_ctor_set(v___x_327_, 1, v_startInclusive_322_);
lean_ctor_set(v___x_327_, 2, v___x_323_);
v___x_328_ = lean_unsigned_to_nat(1u);
v___x_329_ = lean_nat_sub(v___x_324_, v___x_328_);
lean_dec(v___x_324_);
v___x_330_ = l_String_Slice_posLE(v___x_327_, v___x_329_);
lean_dec_ref_known(v___x_327_, 3);
v___x_331_ = lean_nat_add(v_startInclusive_322_, v___x_330_);
v___x_332_ = lean_string_utf8_get_fast(v_str_321_, v___x_331_);
lean_dec(v___x_331_);
v___x_333_ = 32;
v___x_334_ = lean_uint32_dec_eq(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
uint32_t v___x_335_; uint8_t v___x_336_; 
v___x_335_ = 9;
v___x_336_ = lean_uint32_dec_eq(v___x_332_, v___x_335_);
if (v___x_336_ == 0)
{
uint32_t v___x_337_; uint8_t v___x_338_; 
v___x_337_ = 13;
v___x_338_ = lean_uint32_dec_eq(v___x_332_, v___x_337_);
if (v___x_338_ == 0)
{
uint32_t v___x_339_; uint8_t v___x_340_; 
v___x_339_ = 10;
v___x_340_ = lean_uint32_dec_eq(v___x_332_, v___x_339_);
if (v___x_340_ == 0)
{
uint8_t v___x_341_; 
v___x_341_ = lean_nat_dec_lt(v___x_330_, v_pos_320_);
if (v___x_341_ == 0)
{
lean_dec(v___x_330_);
return v_pos_320_;
}
else
{
lean_dec(v_pos_320_);
v_pos_320_ = v___x_330_;
goto _start;
}
}
else
{
lean_dec(v___x_330_);
return v_pos_320_;
}
}
else
{
lean_dec(v___x_330_);
return v_pos_320_;
}
}
else
{
lean_dec(v___x_330_);
return v_pos_320_;
}
}
else
{
lean_dec(v___x_330_);
return v_pos_320_;
}
}
else
{
lean_dec(v___x_324_);
lean_dec(v___x_323_);
return v_pos_320_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0___boxed(lean_object* v_s_343_, lean_object* v_pos_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0(v_s_343_, v_pos_344_);
lean_dec_ref(v_s_343_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween(lean_object* v_left_346_, lean_object* v_right_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_str_355_; lean_object* v_startInclusive_356_; lean_object* v_endExclusive_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v_left_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v_str_355_ = lean_ctor_get(v_left_346_, 0);
v_startInclusive_356_ = lean_ctor_get(v_left_346_, 1);
v_endExclusive_357_ = lean_ctor_get(v_left_346_, 2);
v___x_358_ = lean_nat_sub(v_endExclusive_357_, v_startInclusive_356_);
v___x_359_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__0(v_left_346_, v___x_358_);
v___x_360_ = lean_nat_add(v_startInclusive_356_, v___x_359_);
lean_dec(v___x_359_);
v_left_361_ = lean_string_utf8_extract_fast(v_str_355_, v___x_360_, v_endExclusive_357_);
lean_dec(v___x_360_);
v___x_362_ = lean_string_utf8_byte_size(v_left_361_);
v___x_363_ = lean_unsigned_to_nat(0u);
v___x_364_ = lean_nat_dec_eq(v___x_362_, v___x_363_);
if (v___x_364_ == 0)
{
lean_object* v_str_365_; lean_object* v_startInclusive_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v_right_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v_str_365_ = lean_ctor_get(v_right_347_, 0);
v_startInclusive_366_ = lean_ctor_get(v_right_347_, 1);
v___x_367_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__1(v_right_347_, v___x_363_);
v___x_368_ = lean_nat_add(v_startInclusive_366_, v___x_367_);
lean_dec(v___x_367_);
v_right_369_ = lean_string_utf8_extract_fast(v_str_365_, v_startInclusive_366_, v___x_368_);
lean_dec(v___x_368_);
v___x_370_ = lean_string_utf8_byte_size(v_right_369_);
v___x_371_ = lean_nat_dec_eq(v___x_370_, v___x_363_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; lean_object* v_env_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___y_377_; uint8_t v___y_378_; 
v___x_372_ = lean_st_ref_get(v_a_349_);
v_env_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc_ref(v_env_373_);
lean_dec(v___x_372_);
v___x_374_ = l_Lean_Parser_getTokenTable(v_env_373_);
lean_dec_ref(v_env_373_);
v___x_375_ = lean_box(0);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
lean_ctor_set(v___x_376_, 1, v_left_361_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg(v___x_374_, v_right_369_, v___x_376_, v_a_348_, v_a_349_);
v___y_377_ = _res.v0;
v___y_378_ = _res.v1;
}
if (v___y_378_ == 0)
{
lean_object* v_fst_379_; 
v_fst_379_ = lean_ctor_get(v___y_377_, 0);
lean_inc(v_fst_379_);
lean_dec(v___y_377_);
if (!lean_is_scalar(v_fst_379_))
{
lean_object* v_val_382_; uint8_t v_tag_383_; 
v_val_382_ = lean_ctor_get(v_fst_379_, 0);
lean_inc(v_val_382_);
lean_dec_ref_known(v_fst_379_, 1);
v_tag_383_ = 0;
struct lean_results_1 _res = {v_val_382_, v_tag_383_};
return _res;
}
else
{
uint8_t v_tag_380_; lean_object* v___x_381_; 
v_tag_380_ = 0;
v___x_381_ = lean_box(v___x_371_);
struct lean_results_1 _res = {v___x_381_, v_tag_380_};
return _res;
}
}
else
{
uint8_t v_tag_384_; 
v_tag_384_ = 1;
struct lean_results_1 _res = {v___y_377_, v_tag_384_};
return _res;
}
}
else
{
lean_dec_ref(v_right_369_);
lean_dec_ref(v_left_361_);
goto v___jp_351_;
}
}
else
{
lean_dec_ref(v_left_361_);
goto v___jp_351_;
}
v___jp_351_:
{
uint8_t v___x_352_; uint8_t v_tag_353_; lean_object* v___x_354_; 
v___x_352_ = 0;
v_tag_353_ = 0;
v___x_354_ = lean_box(v___x_352_);
struct lean_results_1 _res = {v___x_354_, v_tag_353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween___boxed(lean_object* v_left_385_, lean_object* v_right_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween(v_left_385_, v_right_386_, v_a_387_, v_a_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec_ref(v_right_386_);
lean_dec_ref(v_left_385_);
return v_res_390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3(lean_object* v___x_391_, lean_object* v_right_392_, lean_object* v_inst_393_, lean_object* v_a_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___redArg(v___x_391_, v_right_392_, v_a_394_, v___y_395_, v___y_396_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3___boxed(lean_object* v___x_400_, lean_object* v_right_401_, lean_object* v_inst_402_, lean_object* v_a_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween_spec__3(v___x_400_, v_right_401_, v_inst_402_, v_a_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DeprecatedSyntax_formatReplacement(lean_object* v_cat_410_, lean_object* v_stx_411_, lean_object* v_newStx_412_, lean_object* v_range_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_421_; lean_object* v___y_422_; lean_object* v___y_433_; uint8_t v___y_434_; 
lean_inc(v_stx_411_);
lean_inc(v_cat_410_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement(v_cat_410_, v_stx_411_, v_newStx_412_, v_a_414_, v_a_415_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v_toCold_435_; lean_object* v_fileMap_436_; lean_object* v___x_437_; lean_object* v_fst_438_; lean_object* v_snd_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_486_; 
v_toCold_435_ = lean_ctor_get(v_a_414_, 0);
v_fileMap_436_ = lean_ctor_get(v_toCold_435_, 1);
lean_inc_ref(v_range_413_);
lean_inc_ref(v_fileMap_436_);
v___x_437_ = l_Lean_Meta_Tactic_TryThis_getIndentAndColumn(v_fileMap_436_, v_range_413_);
v_fst_438_ = lean_ctor_get(v___x_437_, 0);
v_snd_439_ = lean_ctor_get(v___x_437_, 1);
v_isSharedCheck_486_ = !lean_is_exclusive(v___x_437_);
if (v_isSharedCheck_486_ == 0)
{
v___x_441_ = v___x_437_;
v_isShared_442_ = v_isSharedCheck_486_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_snd_439_);
lean_inc(v_fst_438_);
lean_dec(v___x_437_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_486_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_444_; 
lean_inc(v___y_433_);
lean_inc(v_cat_410_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 1, v___y_433_);
lean_ctor_set(v___x_441_, 0, v_cat_410_);
v___x_444_ = v___x_441_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_cat_410_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v___y_433_);
v___x_444_ = v_reuseFailAlloc_485_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_445_; lean_object* v___y_446_; uint8_t v___y_447_; 
v___x_445_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_SuggestionText_prettyExtra(v___x_444_, v___x_445_, v_fst_438_, v_snd_439_, v_a_414_, v_a_415_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
lean_object* v_source_448_; lean_object* v_start_449_; lean_object* v_stop_450_; lean_object* v_text_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___y_479_; uint8_t v___y_480_; 
v_source_448_ = lean_ctor_get(v_fileMap_436_, 0);
v_start_449_ = lean_ctor_get(v_range_413_, 0);
lean_inc(v_start_449_);
v_stop_450_ = lean_ctor_get(v_range_413_, 1);
lean_inc(v_stop_450_);
lean_dec_ref(v_range_413_);
v___x_472_ = lean_unsigned_to_nat(0u);
v___x_473_ = lean_string_utf8_byte_size(v_source_448_);
lean_inc_ref_n(v_source_448_, 2);
v___x_474_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_474_, 0, v_source_448_);
lean_ctor_set(v___x_474_, 1, v___x_472_);
lean_ctor_set(v___x_474_, 2, v___x_473_);
v___x_475_ = l_String_Slice_pos_x21(v___x_474_, v_start_449_);
lean_dec(v_start_449_);
lean_dec_ref_known(v___x_474_, 3);
v___x_476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_476_, 0, v_source_448_);
lean_ctor_set(v___x_476_, 1, v___x_472_);
lean_ctor_set(v___x_476_, 2, v___x_475_);
v___x_477_ = lean_string_utf8_byte_size(v___y_446_);
lean_inc(v___y_446_);
v___x_478_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_478_, 0, v___y_446_);
lean_ctor_set(v___x_478_, 1, v___x_472_);
lean_ctor_set(v___x_478_, 2, v___x_477_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween(v___x_476_, v___x_478_, v_a_414_, v_a_415_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
lean_dec_ref_known(v___x_478_, 3);
lean_dec_ref_known(v___x_476_, 3);
if (v___y_480_ == 0)
{
uint8_t v___x_481_; 
v___x_481_ = lean_unbox(v___y_479_);
lean_dec(v___y_479_);
if (v___x_481_ == 0)
{
v_text_452_ = v___y_446_;
v___y_453_ = v_a_414_;
v___y_454_ = v_a_415_;
goto v___jp_451_;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = ((lean_object*)(l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__0));
v___x_483_ = lean_string_append(v___x_482_, v___y_446_);
lean_dec(v___y_446_);
v_text_452_ = v___x_483_;
v___y_453_ = v_a_414_;
v___y_454_ = v_a_415_;
goto v___jp_451_;
}
}
else
{
uint8_t v_tag_484_; 
lean_dec(v_stop_450_);
lean_dec(v___y_446_);
lean_dec(v___y_433_);
lean_dec(v_stx_411_);
lean_dec(v_cat_410_);
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_479_, v_tag_484_};
return _res;
}
v___jp_451_:
{
lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_455_ = lean_unsigned_to_nat(0u);
v___x_456_ = l_Lean_Syntax_getTrailingSize(v_stx_411_);
lean_dec(v_stx_411_);
v___x_457_ = lean_nat_dec_lt(v___x_455_, v___x_456_);
lean_dec(v___x_456_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_458_ = lean_string_utf8_byte_size(v_source_448_);
lean_inc_ref_n(v_source_448_, 2);
v___x_459_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_459_, 0, v_source_448_);
lean_ctor_set(v___x_459_, 1, v___x_455_);
lean_ctor_set(v___x_459_, 2, v___x_458_);
v___x_460_ = l_String_Slice_pos_x21(v___x_459_, v_stop_450_);
lean_dec(v_stop_450_);
lean_dec_ref_known(v___x_459_, 3);
lean_inc(v___x_460_);
v___x_461_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_461_, 0, v_source_448_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
lean_ctor_set(v___x_461_, 2, v___x_458_);
v___x_462_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_parenthesizeReplacement___closed__1));
v___x_463_ = lean_name_eq(v_cat_410_, v___x_462_);
lean_dec(v_cat_410_);
if (v___x_463_ == 0)
{
lean_dec(v___x_460_);
lean_dec(v___y_433_);
v___y_418_ = v___y_453_;
v___y_419_ = v___y_454_;
v___y_420_ = v___x_461_;
v___y_421_ = v___x_455_;
v___y_422_ = v_text_452_;
goto v___jp_417_;
}
else
{
uint8_t v___x_464_; 
v___x_464_ = l_Lean_Syntax_isIdent(v___y_433_);
lean_dec(v___y_433_);
if (v___x_464_ == 0)
{
lean_dec(v___x_460_);
v___y_418_ = v___y_453_;
v___y_419_ = v___y_454_;
v___y_420_ = v___x_461_;
v___y_421_ = v___x_455_;
v___y_422_ = v_text_452_;
goto v___jp_417_;
}
else
{
lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_465_ = lean_unsigned_to_nat(1u);
v___x_466_ = lean_nat_sub(v___x_458_, v___x_460_);
v___x_467_ = lean_nat_dec_le(v___x_465_, v___x_466_);
lean_dec(v___x_466_);
if (v___x_467_ == 0)
{
lean_dec(v___x_460_);
v___y_418_ = v___y_453_;
v___y_419_ = v___y_454_;
v___y_420_ = v___x_461_;
v___y_421_ = v___x_455_;
v___y_422_ = v_text_452_;
goto v___jp_417_;
}
else
{
lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_468_ = ((lean_object*)(l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__1));
v___x_469_ = lean_string_memcmp(v_source_448_, v___x_468_, v___x_460_, v___x_455_, v___x_465_);
lean_dec(v___x_460_);
if (v___x_469_ == 0)
{
v___y_418_ = v___y_453_;
v___y_419_ = v___y_454_;
v___y_420_ = v___x_461_;
v___y_421_ = v___x_455_;
v___y_422_ = v_text_452_;
goto v___jp_417_;
}
else
{
uint8_t v_tag_470_; 
lean_dec_ref_known(v___x_461_, 3);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_text_452_, v_tag_470_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_471_; 
lean_dec(v_stop_450_);
lean_dec(v___y_433_);
lean_dec(v_cat_410_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v_text_452_, v_tag_471_};
return _res;
}
}
}
else
{
lean_dec(v___y_433_);
lean_dec_ref(v_range_413_);
lean_dec(v_stx_411_);
lean_dec(v_cat_410_);
struct lean_results_1 _res = {v___y_446_, v___y_447_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_487_; 
lean_dec_ref(v_range_413_);
lean_dec(v_stx_411_);
lean_dec(v_cat_410_);
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_487_};
return _res;
}
v___jp_417_:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___y_425_; uint8_t v___y_426_; 
v___x_423_ = lean_string_utf8_byte_size(v___y_422_);
lean_inc_ref(v___y_422_);
v___x_424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_424_, 0, v___y_422_);
lean_ctor_set(v___x_424_, 1, v___y_421_);
lean_ctor_set(v___x_424_, 2, v___x_423_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_FormatReplacement_0__Lean_Elab_DeprecatedSyntax_needsSpaceBetween(v___x_424_, v___y_420_, v___y_418_, v___y_419_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
lean_dec_ref(v___y_420_);
lean_dec_ref_known(v___x_424_, 3);
if (v___y_426_ == 0)
{
uint8_t v___x_427_; 
v___x_427_ = lean_unbox(v___y_425_);
lean_dec(v___y_425_);
if (v___x_427_ == 0)
{
uint8_t v_tag_428_; 
v_tag_428_ = 0;
struct lean_results_1 _res = {v___y_422_, v_tag_428_};
return _res;
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v_tag_431_; 
v___x_429_ = ((lean_object*)(l_Lean_Elab_DeprecatedSyntax_formatReplacement___closed__0));
v___x_430_ = lean_string_append(v___y_422_, v___x_429_);
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
else
{
uint8_t v_tag_432_; 
lean_dec_ref(v___y_422_);
v_tag_432_ = 1;
struct lean_results_1 _res = {v___y_425_, v_tag_432_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_DeprecatedSyntax_formatReplacement___boxed(lean_object* v_cat_488_, lean_object* v_stx_489_, lean_object* v_newStx_490_, lean_object* v_range_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
{
struct lean_results_1 _res = l_Lean_Elab_DeprecatedSyntax_formatReplacement(v_cat_488_, v_stx_489_, v_newStx_490_, v_range_491_, v_a_492_, v_a_493_);
v_res_495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_495_, 0, _res.v0);
}
lean_dec(v_a_493_);
lean_dec_ref(v_a_492_);
return v_res_495_;
}
}
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_PrettyPrinter_Formatter(uint8_t builtin);
lean_object* runtime_initialize_Lean_PrettyPrinter_Parenthesizer(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrettyPrinter_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrettyPrinter_Parenthesizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_Meta_TryThis(uint8_t builtin);
lean_object* initialize_Lean_PrettyPrinter_Formatter(uint8_t builtin);
lean_object* initialize_Lean_PrettyPrinter_Parenthesizer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_PrettyPrinter_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_PrettyPrinter_Parenthesizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(builtin);
}
#ifdef __cplusplus
}
#endif
