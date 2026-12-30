// Lean compiler output
// Module: Lean.DocString.Formatter
// Imports: public import Lean.PrettyPrinter.Formatter public import Lean.DocString.Syntax import Init.Data.Range.Polymorphic.Iterators meta import Init.Data.Range.Polymorphic.GetElemTactic import Lean.DocString.View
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Doc_InlineView_of(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getVersoLinkUrl(lean_object*);
lean_object* l_Lean_Doc_escapeVersoLinkUrl(lean_object*);
lean_object* l_Lean_TSyntax_getVersoRefName(lean_object*);
lean_object* l_String_Slice_lines_lineMap(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Doc_LinebreakView_of(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Doc_BlockView_of(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Doc_ArgValView_of(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Doc_ArgView_of(lean_object*);
lean_object* l_Lean_Doc_LinkTargetView_of(lean_object*);
lean_object* l_Lean_Doc_TextView_getVersoText(lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Doc_CodeView_getVersoCode(lean_object*);
lean_object* l_Lean_Doc_longestBacktickRun(lean_object*);
uint8_t l_Lean_Doc_versoCodeBoundarySpaces(lean_object*);
lean_object* l_Lean_Doc_MathView_getVersoCode(lean_object*);
lean_object* l_Lean_Doc_ImageView_getAlt(lean_object*);
lean_object* l_Lean_Doc_escapeVersoImageAlt(lean_object*);
lean_object* l_Lean_Doc_FootnoteView_getName(lean_object*);
lean_object* l_Lean_Doc_TextView_of(lean_object*);
lean_object* l_Lean_Doc_TextView_getVersoTextSource(lean_object*);
lean_object* l_Lean_Doc_CodeBlockView_getVersoCodeBlock(lean_object*);
lean_object* l_Lean_Doc_LinkRefView_getName(lean_object*);
lean_object* l_Lean_Doc_LinkRefView_getUrl(lean_object*);
lean_object* l_Lean_Doc_FootnoteRefView_getName(lean_object*);
lean_object* l_String_lines(lean_object*);
lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Syntax_reprint(lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Doc_RoleView_of(lean_object*);
lean_object* l_Lean_Doc_ParaView_of(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Syntax_Traverser_left(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_TSyntax_getVersoBlocks(lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_visitArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_visitArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_concat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_PrettyPrinter_formatterAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NON-ATOM "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString(lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "NON-IDENT "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "​"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline___boxed(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_trailingLineEndings(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__1_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "%%%"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = ":::"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__3 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__3_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "+ "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__6 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__6_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "- "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ">"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\t"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__11 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__11_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12_value;
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\\"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(uint32_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0;
static const lean_array_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__2 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__2_value;
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__3 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__3_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__4 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__4_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(uint32_t, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__5 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__5_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "$$"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__6 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__6_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "!["};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__7 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__7_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[^"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "* "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__11 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ". "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ") "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "> "};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__12 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__12_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]:"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "%%%\n"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__14 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__14_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Doc_Parser_versoDocumentToString___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_Parser_versoDocumentToString___closed__0;
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_Parser_document_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_Parser_document_formatter___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_Parser_document_formatter___closed__0 = (const lean_object*)&l_Lean_Doc_Parser_document_formatter___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__0 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Doc"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__1 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__1_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__2 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__2_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "document"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__3 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__3_value;
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 12, 7, 185, 212, 110, 129, 118)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(191, 226, 227, 15, 42, 238, 219, 32)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(234, 113, 152, 229, 184, 253, 250, 127)}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4_value;
static const lean_string_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "formatter"};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__5 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__5_value;
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_0),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 12, 7, 185, 212, 110, 129, 118)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_1),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(191, 226, 227, 15, 42, 238, 219, 32)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_2),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(234, 113, 152, 229, 184, 253, 250, 127)}};
static const lean_ctor_object l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value_aux_3),((lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(163, 42, 193, 184, 186, 47, 31, 255)}};
static const lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6 = (const lean_object*)&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString(lean_object* v_x_2_){
_start:
{
lean_object* v_stx_4_; 
switch(lean_obj_tag(v_x_2_))
{
case 1:
{
lean_object* v_args_13_; lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v_args_13_ = lean_ctor_get(v_x_2_, 2);
v___x_14_ = lean_array_get_size(v_args_13_);
v___x_15_ = lean_unsigned_to_nat(1u);
v___x_16_ = lean_nat_dec_eq(v___x_14_, v___x_15_);
if (v___x_16_ == 0)
{
v_stx_4_ = v_x_2_;
goto v___jp_3_;
}
else
{
lean_object* v___x_17_; lean_object* v___x_18_; 
lean_inc_ref(v_args_13_);
lean_dec_ref_known(v_x_2_, 3);
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = lean_array_fget(v_args_13_, v___x_17_);
lean_dec_ref(v_args_13_);
v_x_2_ = v___x_18_;
goto _start;
}
}
case 2:
{
lean_object* v_val_20_; 
v_val_20_ = lean_ctor_get(v_x_2_, 1);
lean_inc_ref(v_val_20_);
lean_dec_ref_known(v_x_2_, 2);
return v_val_20_;
}
default: 
{
v_stx_4_ = v_x_2_;
goto v___jp_3_;
}
}
v___jp_3_:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_5_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString___closed__0));
v___x_6_ = lean_box(0);
v___x_7_ = 0;
v___x_8_ = l_Lean_Syntax_formatStx(v_stx_4_, v___x_6_, v___x_7_);
v___x_9_ = l_Std_Format_defWidth;
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = l_Std_Format_pretty(v___x_8_, v___x_9_, v___x_10_, v___x_10_);
v___x_12_ = lean_string_append(v___x_5_, v___x_11_);
lean_dec_ref(v___x_11_);
return v___x_12_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(lean_object* v_x_22_){
_start:
{
lean_object* v_stx_24_; 
switch(lean_obj_tag(v_x_22_))
{
case 1:
{
lean_object* v_args_33_; lean_object* v___x_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v_args_33_ = lean_ctor_get(v_x_22_, 2);
v___x_34_ = lean_array_get_size(v_args_33_);
v___x_35_ = lean_unsigned_to_nat(1u);
v___x_36_ = lean_nat_dec_eq(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
v_stx_24_ = v_x_22_;
goto v___jp_23_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_inc_ref(v_args_33_);
lean_dec_ref_known(v_x_22_, 3);
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_array_fget(v_args_33_, v___x_37_);
lean_dec_ref(v_args_33_);
v_x_22_ = v___x_38_;
goto _start;
}
}
case 3:
{
lean_object* v_val_40_; lean_object* v___x_41_; uint8_t v___x_42_; lean_object* v___x_43_; 
v_val_40_ = lean_ctor_get(v_x_22_, 2);
lean_inc(v_val_40_);
lean_dec_ref_known(v_x_22_, 4);
v___x_41_ = l_Lean_Name_eraseMacroScopes(v_val_40_);
lean_dec(v_val_40_);
v___x_42_ = 1;
v___x_43_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_41_, v___x_42_);
return v___x_43_;
}
default: 
{
v_stx_24_ = v_x_22_;
goto v___jp_23_;
}
}
v___jp_23_:
{
lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_25_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString___closed__0));
v___x_26_ = lean_box(0);
v___x_27_ = 0;
v___x_28_ = l_Lean_Syntax_formatStx(v_stx_24_, v___x_26_, v___x_27_);
v___x_29_ = l_Std_Format_defWidth;
v___x_30_ = lean_unsigned_to_nat(0u);
v___x_31_ = l_Std_Format_pretty(v___x_28_, v___x_29_, v___x_30_, v___x_30_);
v___x_32_ = lean_string_append(v___x_25_, v___x_31_);
lean_dec_ref(v___x_31_);
return v___x_32_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorIdx___impl(uint8_t v_x_46_){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = lean_box(v_x_46_);
v___x_48_ = lean_obj_tag_nat(v___x_47_);
lean_dec(v___x_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorIdx___impl___boxed(lean_object* v_x_49_){
_start:
{
uint8_t v_x_4__boxed_50_; lean_object* v_res_51_; 
v_x_4__boxed_50_ = lean_unbox(v_x_49_);
v_res_51_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorIdx___impl(v_x_4__boxed_50_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___redArg(lean_object* v_k_52_){
_start:
{
lean_inc(v_k_52_);
return v_k_52_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___redArg___boxed(lean_object* v_k_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___redArg(v_k_53_);
lean_dec(v_k_53_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim(lean_object* v_motive_55_, lean_object* v_ctorIdx_56_, uint8_t v_t_57_, lean_object* v_h_58_, lean_object* v_k_59_){
_start:
{
lean_inc(v_k_59_);
return v_k_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim___boxed(lean_object* v_motive_60_, lean_object* v_ctorIdx_61_, lean_object* v_t_62_, lean_object* v_h_63_, lean_object* v_k_64_){
_start:
{
uint8_t v_t_boxed_65_; lean_object* v_res_66_; 
v_t_boxed_65_ = lean_unbox(v_t_62_);
v_res_66_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ctorElim(v_motive_60_, v_ctorIdx_61_, v_t_boxed_65_, v_h_63_, v_k_64_);
lean_dec(v_k_64_);
lean_dec(v_ctorIdx_61_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___redArg(lean_object* v_ordered_67_){
_start:
{
lean_inc(v_ordered_67_);
return v_ordered_67_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___redArg___boxed(lean_object* v_ordered_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___redArg(v_ordered_68_);
lean_dec(v_ordered_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim(lean_object* v_motive_70_, uint8_t v_t_71_, lean_object* v_h_72_, lean_object* v_ordered_73_){
_start:
{
lean_inc(v_ordered_73_);
return v_ordered_73_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim___boxed(lean_object* v_motive_74_, lean_object* v_t_75_, lean_object* v_h_76_, lean_object* v_ordered_77_){
_start:
{
uint8_t v_t_boxed_78_; lean_object* v_res_79_; 
v_t_boxed_78_ = lean_unbox(v_t_75_);
v_res_79_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_ordered_elim(v_motive_74_, v_t_boxed_78_, v_h_76_, v_ordered_77_);
lean_dec(v_ordered_77_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___redArg(lean_object* v_unordered_80_){
_start:
{
lean_inc(v_unordered_80_);
return v_unordered_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___redArg___boxed(lean_object* v_unordered_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___redArg(v_unordered_81_);
lean_dec(v_unordered_81_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim(lean_object* v_motive_83_, uint8_t v_t_84_, lean_object* v_h_85_, lean_object* v_unordered_86_){
_start:
{
lean_inc(v_unordered_86_);
return v_unordered_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim___boxed(lean_object* v_motive_87_, lean_object* v_t_88_, lean_object* v_h_89_, lean_object* v_unordered_90_){
_start:
{
uint8_t v_t_boxed_91_; lean_object* v_res_92_; 
v_t_boxed_91_ = lean_unbox(v_t_88_);
v_res_92_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_ListKind_unordered_elim(v_motive_87_, v_t_boxed_91_, v_h_89_, v_unordered_90_);
lean_dec(v_unordered_90_);
return v_res_92_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq(uint8_t v_x_93_, uint8_t v_y_94_){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_95_ = lean_box(v_x_93_);
v___x_96_ = lean_obj_tag_nat(v___x_95_);
lean_dec(v___x_95_);
v___x_97_ = lean_box(v_y_94_);
v___x_98_ = lean_obj_tag_nat(v___x_97_);
lean_dec(v___x_97_);
v___x_99_ = lean_nat_dec_eq(v___x_96_, v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq___boxed(lean_object* v_x_100_, lean_object* v_y_101_){
_start:
{
uint8_t v_x_24__boxed_102_; uint8_t v_y_25__boxed_103_; uint8_t v_res_104_; lean_object* v_r_105_; 
v_x_24__boxed_102_ = lean_unbox(v_x_100_);
v_y_25__boxed_103_ = lean_unbox(v_y_101_);
v_res_104_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq(v_x_24__boxed_102_, v_y_25__boxed_103_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f(lean_object* v_stx_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_Doc_BlockView_of(v_stx_114_);
if (lean_obj_tag(v___x_115_) == 1)
{
lean_object* v_val_116_; 
v_val_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_val_116_);
lean_dec_ref_known(v___x_115_, 1);
switch(lean_obj_tag(v_val_116_))
{
case 1:
{
lean_object* v___x_117_; 
lean_dec_ref_known(v_val_116_, 1);
v___x_117_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__0));
return v___x_117_;
}
case 2:
{
lean_object* v___x_118_; 
lean_dec_ref_known(v_val_116_, 1);
v___x_118_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f___closed__1));
return v___x_118_;
}
default: 
{
lean_object* v___x_119_; 
lean_dec(v_val_116_);
v___x_119_ = lean_box(0);
return v___x_119_;
}
}
}
else
{
lean_object* v___x_120_; 
lean_dec(v___x_115_);
v___x_120_ = lean_box(0);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(lean_object* v_prev_x3f_121_, lean_object* v_stx_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_listKind_x3f(v_stx_122_);
if (!lean_is_scalar(v___x_123_))
{
lean_object* v_val_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_143_; 
v_val_125_ = lean_ctor_get(v___x_123_, 0);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_123_);
if (v_isSharedCheck_143_ == 0)
{
v___x_127_ = v___x_123_;
v_isShared_128_ = v_isSharedCheck_143_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_val_125_);
lean_dec(v___x_123_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_143_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
uint8_t v___y_130_; 
if (!lean_is_scalar(v_prev_x3f_121_))
{
lean_object* v_val_137_; uint8_t v_kind_138_; uint8_t v_alternate_139_; uint8_t v___x_140_; uint8_t v___x_141_; 
v_val_137_ = lean_ctor_get(v_prev_x3f_121_, 0);
v_kind_138_ = lean_ctor_get_uint8(v_val_137_, 0);
v_alternate_139_ = lean_ctor_get_uint8(v_val_137_, 1);
v___x_140_ = lean_unbox(v_val_125_);
v___x_141_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_instBEqListKind_beq(v___x_140_, v_kind_138_);
if (v___x_141_ == 0)
{
v___y_130_ = v___x_141_;
goto v___jp_129_;
}
else
{
if (v_alternate_139_ == 0)
{
v___y_130_ = v___x_141_;
goto v___jp_129_;
}
else
{
uint8_t v___x_142_; 
v___x_142_ = 0;
v___y_130_ = v___x_142_;
goto v___jp_129_;
}
}
}
else
{
uint8_t v___x_136_; 
v___x_136_ = 0;
v___y_130_ = v___x_136_;
goto v___jp_129_;
}
v___jp_129_:
{
lean_object* v___x_131_; uint8_t v___x_132_; lean_object* v___x_134_; 
v___x_131_ = lean_alloc_ctor(0, 0, 2);
v___x_132_ = lean_unbox(v_val_125_);
lean_dec(v_val_125_);
lean_ctor_set_uint8(v___x_131_, 0, v___x_132_);
lean_ctor_set_uint8(v___x_131_, 1, v___y_130_);
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 0, v___x_131_);
v___x_134_ = v___x_127_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_131_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_box(0);
return v___x_124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor___boxed(lean_object* v_prev_x3f_144_, lean_object* v_stx_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(v_prev_x3f_144_, v_stx_145_);
lean_dec(v_prev_x3f_144_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(lean_object* v_s_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_box(0);
v___x_150_ = lean_string_append(v_a_148_, v_s_147_);
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_149_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg___boxed(lean_object* v_s_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_s_152_, v_a_153_);
lean_dec_ref(v_s_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out(lean_object* v_s_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_s_155_, v_a_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___boxed(lean_object* v_s_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out(v_s_159_, v_a_160_, v_a_161_);
lean_dec(v_a_160_);
lean_dec_ref(v_s_159_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(lean_object* v_x_163_, lean_object* v_x_164_){
_start:
{
lean_object* v_zero_165_; uint8_t v_isZero_166_; 
v_zero_165_ = lean_unsigned_to_nat(0u);
v_isZero_166_ = lean_nat_dec_eq(v_x_163_, v_zero_165_);
if (v_isZero_166_ == 1)
{
lean_dec(v_x_163_);
return v_x_164_;
}
else
{
uint32_t v___x_167_; lean_object* v_one_168_; lean_object* v_n_169_; lean_object* v___x_170_; 
v___x_167_ = 32;
v_one_168_ = lean_unsigned_to_nat(1u);
v_n_169_ = lean_nat_sub(v_x_163_, v_one_168_);
lean_dec(v_x_163_);
v___x_170_ = lean_string_push(v_x_164_, v___x_167_);
v_x_163_ = v_n_169_;
v_x_164_ = v___x_170_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_179_ = lean_string_utf8_byte_size(v_a_175_);
v___x_180_ = lean_unsigned_to_nat(1u);
v___x_181_ = lean_nat_dec_le(v___x_180_, v___x_179_);
if (v___x_181_ == 0)
{
goto v___jp_176_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_182_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_183_ = lean_unsigned_to_nat(0u);
v___x_184_ = lean_nat_sub(v___x_179_, v___x_180_);
v___x_185_ = lean_string_memcmp(v_a_175_, v___x_182_, v___x_184_, v___x_183_, v___x_180_);
lean_dec(v___x_184_);
if (v___x_185_ == 0)
{
goto v___jp_176_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
lean_inc(v_a_174_);
v___x_187_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_a_174_, v___x_186_);
v___x_188_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_187_, v_a_175_);
lean_dec_ref(v___x_187_);
return v___x_188_;
}
}
v___jp_176_:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_box(0);
v___x_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v_a_175_);
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___boxed(lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_189_, v_a_190_);
lean_dec(v_a_189_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(uint8_t v___x_192_, lean_object* v___x_193_, lean_object* v___x_194_, lean_object* v___x_195_, lean_object* v_a_196_, uint8_t v_b_197_){
_start:
{
lean_object* v___x_198_; uint8_t v_decide_199_; 
v___x_198_ = lean_nat_sub(v___x_193_, v___x_194_);
v_decide_199_ = lean_nat_dec_eq(v_a_196_, v___x_198_);
lean_dec(v___x_198_);
if (v_decide_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = lean_nat_add(v___x_194_, v_a_196_);
lean_dec(v_a_196_);
v___x_201_ = lean_string_utf8_next_fast(v___x_195_, v___x_200_);
lean_dec(v___x_200_);
v___x_202_ = lean_nat_sub(v___x_201_, v___x_194_);
if (v_b_197_ == 0)
{
{
lean_object* _tmp_4 = v___x_202_;
uint8_t _tmp_5 = v___x_192_;
v_a_196_ = _tmp_4;
v_b_197_ = _tmp_5;
}
goto _start;
}
else
{
v_a_196_ = v___x_202_;
v_b_197_ = v_decide_199_;
goto _start;
}
}
else
{
lean_dec(v_a_196_);
return v_b_197_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg___boxed(lean_object* v___x_205_, lean_object* v___x_206_, lean_object* v___x_207_, lean_object* v___x_208_, lean_object* v_a_209_, lean_object* v_b_210_){
_start:
{
uint8_t v___x_1187__boxed_211_; uint8_t v_b_boxed_212_; uint8_t v_res_213_; lean_object* v_r_214_; 
v___x_1187__boxed_211_ = lean_unbox(v___x_205_);
v_b_boxed_212_ = lean_unbox(v_b_210_);
v_res_213_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_1187__boxed_211_, v___x_206_, v___x_207_, v___x_208_, v_a_209_, v_b_boxed_212_);
lean_dec_ref(v___x_208_);
lean_dec(v___x_207_);
lean_dec(v___x_206_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(lean_object* v_s_215_, lean_object* v_pos_216_){
_start:
{
lean_object* v_str_217_; lean_object* v_startInclusive_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v_decide_222_; 
v_str_217_ = lean_ctor_get(v_s_215_, 0);
v_startInclusive_218_ = lean_ctor_get(v_s_215_, 1);
v___x_219_ = lean_nat_add(v_startInclusive_218_, v_pos_216_);
v___x_220_ = lean_nat_sub(v___x_219_, v_startInclusive_218_);
v___x_221_ = lean_unsigned_to_nat(0u);
v_decide_222_ = lean_nat_dec_eq(v___x_220_, v___x_221_);
if (v_decide_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; uint32_t v___x_228_; uint32_t v___x_229_; uint8_t v___x_230_; 
lean_inc(v_startInclusive_218_);
lean_inc_ref(v_str_217_);
v___x_223_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_223_, 0, v_str_217_);
lean_ctor_set(v___x_223_, 1, v_startInclusive_218_);
lean_ctor_set(v___x_223_, 2, v___x_219_);
v___x_224_ = lean_unsigned_to_nat(1u);
v___x_225_ = lean_nat_sub(v___x_220_, v___x_224_);
lean_dec(v___x_220_);
v___x_226_ = l_String_Slice_posLE(v___x_223_, v___x_225_);
lean_dec_ref_known(v___x_223_, 3);
v___x_227_ = lean_nat_add(v_startInclusive_218_, v___x_226_);
v___x_228_ = lean_string_utf8_get_fast(v_str_217_, v___x_227_);
lean_dec(v___x_227_);
v___x_229_ = 92;
v___x_230_ = lean_uint32_dec_eq(v___x_228_, v___x_229_);
if (v___x_230_ == 0)
{
lean_dec(v___x_226_);
return v_pos_216_;
}
else
{
uint8_t v___x_231_; 
v___x_231_ = lean_nat_dec_lt(v___x_226_, v_pos_216_);
if (v___x_231_ == 0)
{
lean_dec(v___x_226_);
return v_pos_216_;
}
else
{
lean_dec(v_pos_216_);
v_pos_216_ = v___x_226_;
goto _start;
}
}
}
else
{
lean_dec(v___x_220_);
lean_dec(v___x_219_);
return v_pos_216_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0___boxed(lean_object* v_s_233_, lean_object* v_pos_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(v_s_233_, v_pos_234_);
lean_dec_ref(v_s_233_);
return v_res_235_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(lean_object* v_s_236_){
_start:
{
lean_object* v_str_237_; lean_object* v_startInclusive_238_; lean_object* v_endExclusive_239_; lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v_str_237_ = lean_ctor_get(v_s_236_, 0);
lean_inc_ref(v_str_237_);
v_startInclusive_238_ = lean_ctor_get(v_s_236_, 1);
lean_inc(v_startInclusive_238_);
v_endExclusive_239_ = lean_ctor_get(v_s_236_, 2);
v___x_240_ = lean_unsigned_to_nat(1u);
v___x_241_ = lean_nat_sub(v_endExclusive_239_, v_startInclusive_238_);
v___x_242_ = lean_nat_dec_le(v___x_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_dec(v___x_241_);
lean_dec(v_startInclusive_238_);
lean_dec_ref(v_str_237_);
lean_dec_ref(v_s_236_);
return v___x_242_;
}
else
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_243_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_244_ = lean_unsigned_to_nat(0u);
v___x_245_ = lean_nat_sub(v___x_241_, v___x_240_);
v___x_246_ = lean_nat_add(v_startInclusive_238_, v___x_245_);
lean_dec(v___x_245_);
v___x_247_ = lean_string_memcmp(v_str_237_, v___x_243_, v___x_246_, v___x_244_, v___x_240_);
lean_dec(v___x_246_);
if (v___x_247_ == 0)
{
lean_dec(v___x_241_);
lean_dec(v_startInclusive_238_);
lean_dec_ref(v_str_237_);
lean_dec_ref(v_s_236_);
return v___x_247_;
}
else
{
lean_object* v___x_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_261_; 
v___x_248_ = l_String_Slice_Pos_prevn(v_s_236_, v___x_241_, v___x_240_);
v_isSharedCheck_261_ = !lean_is_exclusive(v_s_236_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; lean_object* v_unused_264_; 
v_unused_262_ = lean_ctor_get(v_s_236_, 2);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_s_236_, 1);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_s_236_, 0);
lean_dec(v_unused_264_);
v___x_250_ = v_s_236_;
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
else
{
lean_dec(v_s_236_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_nat_add(v_startInclusive_238_, v___x_248_);
lean_dec(v___x_248_);
lean_inc(v___x_252_);
lean_inc(v_startInclusive_238_);
lean_inc_ref(v_str_237_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 2, v___x_252_);
v___x_254_ = v___x_250_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_str_237_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_startInclusive_238_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v___x_252_);
v___x_254_ = v_reuseFailAlloc_260_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; uint8_t v___x_259_; 
v___x_255_ = lean_nat_sub(v___x_252_, v_startInclusive_238_);
v___x_256_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(v___x_254_, v___x_255_);
lean_dec_ref(v___x_254_);
v___x_257_ = lean_nat_add(v_startInclusive_238_, v___x_256_);
lean_dec(v___x_256_);
lean_dec(v_startInclusive_238_);
v___x_258_ = 0;
v___x_259_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_247_, v___x_252_, v___x_257_, v_str_237_, v___x_244_, v___x_258_);
lean_dec_ref(v_str_237_);
lean_dec(v___x_257_);
lean_dec(v___x_252_);
return v___x_259_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline___boxed(lean_object* v_s_265_){
_start:
{
uint8_t v_res_266_; lean_object* v_r_267_; 
v_res_266_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_265_);
v_r_267_ = lean_box(v_res_266_);
return v_r_267_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1(uint8_t v___x_268_, lean_object* v___x_269_, lean_object* v___x_270_, lean_object* v___x_271_, lean_object* v___x_272_, lean_object* v_inst_273_, lean_object* v_R_274_, lean_object* v_a_275_, uint8_t v_b_276_, lean_object* v_c_277_){
_start:
{
uint8_t v___x_278_; 
v___x_278_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_268_, v___x_269_, v___x_270_, v___x_272_, v_a_275_, v_b_276_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___boxed(lean_object* v___x_279_, lean_object* v___x_280_, lean_object* v___x_281_, lean_object* v___x_282_, lean_object* v___x_283_, lean_object* v_inst_284_, lean_object* v_R_285_, lean_object* v_a_286_, lean_object* v_b_287_, lean_object* v_c_288_){
_start:
{
uint8_t v___x_1292__boxed_289_; uint8_t v_b_boxed_290_; uint8_t v_res_291_; lean_object* v_r_292_; 
v___x_1292__boxed_289_ = lean_unbox(v___x_279_);
v_b_boxed_290_ = lean_unbox(v_b_287_);
v_res_291_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1(v___x_1292__boxed_289_, v___x_280_, v___x_281_, v___x_282_, v___x_283_, v_inst_284_, v_R_285_, v_a_286_, v_b_boxed_290_, v_c_288_);
lean_dec_ref(v___x_283_);
lean_dec_ref(v___x_282_);
lean_dec(v___x_281_);
lean_dec(v___x_280_);
v_r_292_ = lean_box(v_res_291_);
return v_r_292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_trailingLineEndings(lean_object* v_s_293_){
_start:
{
lean_object* v_str_294_; lean_object* v_startInclusive_295_; lean_object* v_endExclusive_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v_str_294_ = lean_ctor_get(v_s_293_, 0);
lean_inc_ref(v_str_294_);
v_startInclusive_295_ = lean_ctor_get(v_s_293_, 1);
lean_inc(v_startInclusive_295_);
v_endExclusive_296_ = lean_ctor_get(v_s_293_, 2);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_sub(v_endExclusive_296_, v_startInclusive_295_);
v___x_299_ = lean_nat_dec_le(v___x_297_, v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; 
lean_dec(v___x_298_);
lean_dec(v_startInclusive_295_);
lean_dec_ref(v_str_294_);
lean_dec_ref(v_s_293_);
v___x_300_ = lean_unsigned_to_nat(0u);
return v___x_300_;
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_301_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_nat_sub(v___x_298_, v___x_297_);
v___x_304_ = lean_nat_add(v_startInclusive_295_, v___x_303_);
lean_dec(v___x_303_);
v___x_305_ = lean_string_memcmp(v_str_294_, v___x_301_, v___x_304_, v___x_302_, v___x_297_);
lean_dec(v___x_304_);
if (v___x_305_ == 0)
{
lean_dec(v___x_298_);
lean_dec(v_startInclusive_295_);
lean_dec_ref(v_str_294_);
lean_dec_ref(v_s_293_);
return v___x_302_;
}
else
{
uint8_t v___x_306_; 
lean_inc_ref(v_s_293_);
v___x_306_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_293_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_322_; 
v___x_307_ = l_String_Slice_Pos_prevn(v_s_293_, v___x_298_, v___x_297_);
v_isSharedCheck_322_ = !lean_is_exclusive(v_s_293_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; lean_object* v_unused_324_; lean_object* v_unused_325_; 
v_unused_323_ = lean_ctor_get(v_s_293_, 2);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_s_293_, 1);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_s_293_, 0);
lean_dec(v_unused_325_);
v___x_309_ = v_s_293_;
v_isShared_310_ = v_isSharedCheck_322_;
goto v_resetjp_308_;
}
else
{
lean_dec(v_s_293_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_322_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_311_ = lean_nat_add(v_startInclusive_295_, v___x_307_);
lean_dec(v___x_307_);
v___x_312_ = lean_nat_sub(v___x_311_, v_startInclusive_295_);
v___x_313_ = lean_nat_dec_le(v___x_297_, v___x_312_);
if (v___x_313_ == 0)
{
lean_dec(v___x_312_);
lean_dec(v___x_311_);
lean_del_object(v___x_309_);
lean_dec(v_startInclusive_295_);
lean_dec_ref(v_str_294_);
return v___x_297_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = lean_nat_sub(v___x_312_, v___x_297_);
lean_dec(v___x_312_);
v___x_315_ = lean_nat_add(v_startInclusive_295_, v___x_314_);
lean_dec(v___x_314_);
v___x_316_ = lean_string_memcmp(v_str_294_, v___x_301_, v___x_315_, v___x_302_, v___x_297_);
lean_dec(v___x_315_);
if (v___x_316_ == 0)
{
lean_dec(v___x_311_);
lean_del_object(v___x_309_);
lean_dec(v_startInclusive_295_);
lean_dec_ref(v_str_294_);
return v___x_297_;
}
else
{
lean_object* v_s_318_; 
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 2, v___x_311_);
v_s_318_ = v___x_309_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_str_294_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_startInclusive_295_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v___x_311_);
v_s_318_ = v_reuseFailAlloc_321_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
uint8_t v___x_319_; 
v___x_319_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; 
v___x_320_ = lean_unsigned_to_nat(2u);
return v___x_320_;
}
else
{
return v___x_297_;
}
}
}
}
}
}
else
{
lean_dec(v___x_298_);
lean_dec(v_startInclusive_295_);
lean_dec_ref(v_str_294_);
lean_dec_ref(v_s_293_);
return v___x_302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(lean_object* v_x_326_, lean_object* v_x_327_){
_start:
{
lean_object* v_zero_328_; uint8_t v_isZero_329_; 
v_zero_328_ = lean_unsigned_to_nat(0u);
v_isZero_329_ = lean_nat_dec_eq(v_x_326_, v_zero_328_);
if (v_isZero_329_ == 1)
{
lean_dec(v_x_326_);
return v_x_327_;
}
else
{
uint32_t v___x_330_; lean_object* v_one_331_; lean_object* v_n_332_; lean_object* v___x_333_; 
v___x_330_ = 10;
v_one_331_ = lean_unsigned_to_nat(1u);
v_n_332_ = lean_nat_sub(v_x_326_, v_one_331_);
lean_dec(v_x_326_);
v___x_333_ = lean_string_push(v_x_327_, v___x_330_);
v_x_326_ = v_n_332_;
v_x_327_ = v___x_333_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(lean_object* v_a_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_336_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_337_ = lean_unsigned_to_nat(2u);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_string_utf8_byte_size(v_a_335_);
lean_inc_ref(v_a_335_);
v___x_340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_340_, 0, v_a_335_);
lean_ctor_set(v___x_340_, 1, v___x_338_);
lean_ctor_set(v___x_340_, 2, v___x_339_);
v___x_341_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_trailingLineEndings(v___x_340_);
v___x_342_ = lean_nat_sub(v___x_337_, v___x_341_);
lean_dec(v___x_341_);
v___x_343_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_342_, v___x_336_);
v___x_344_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_343_, v_a_335_);
lean_dec_ref(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock(lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_a_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___boxed(lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock(v_a_348_, v_a_349_);
lean_dec(v_a_348_);
return v_res_350_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(uint32_t v_a_351_){
_start:
{
uint32_t v___x_352_; uint8_t v___x_353_; 
v___x_352_ = 92;
v___x_353_ = lean_uint32_dec_eq(v_a_351_, v___x_352_);
if (v___x_353_ == 0)
{
uint32_t v___x_354_; uint8_t v___x_355_; 
v___x_354_ = 42;
v___x_355_ = lean_uint32_dec_eq(v_a_351_, v___x_354_);
if (v___x_355_ == 0)
{
uint32_t v___x_356_; uint8_t v___x_357_; 
v___x_356_ = 95;
v___x_357_ = lean_uint32_dec_eq(v_a_351_, v___x_356_);
if (v___x_357_ == 0)
{
uint32_t v___x_358_; uint8_t v___x_359_; 
v___x_358_ = 91;
v___x_359_ = lean_uint32_dec_eq(v_a_351_, v___x_358_);
if (v___x_359_ == 0)
{
uint32_t v___x_360_; uint8_t v___x_361_; 
v___x_360_ = 93;
v___x_361_ = lean_uint32_dec_eq(v_a_351_, v___x_360_);
if (v___x_361_ == 0)
{
uint32_t v___x_362_; uint8_t v___x_363_; 
v___x_362_ = 123;
v___x_363_ = lean_uint32_dec_eq(v_a_351_, v___x_362_);
if (v___x_363_ == 0)
{
uint32_t v___x_364_; uint8_t v___x_365_; 
v___x_364_ = 125;
v___x_365_ = lean_uint32_dec_eq(v_a_351_, v___x_364_);
if (v___x_365_ == 0)
{
uint32_t v___x_366_; uint8_t v___x_367_; 
v___x_366_ = 96;
v___x_367_ = lean_uint32_dec_eq(v_a_351_, v___x_366_);
if (v___x_367_ == 0)
{
uint32_t v___x_368_; uint8_t v___x_369_; 
v___x_368_ = 33;
v___x_369_ = lean_uint32_dec_eq(v_a_351_, v___x_368_);
if (v___x_369_ == 0)
{
uint32_t v___x_370_; uint8_t v___x_371_; 
v___x_370_ = 36;
v___x_371_ = lean_uint32_dec_eq(v_a_351_, v___x_370_);
if (v___x_371_ == 0)
{
uint32_t v___x_372_; uint8_t v___x_373_; 
v___x_372_ = 10;
v___x_373_ = lean_uint32_dec_eq(v_a_351_, v___x_372_);
return v___x_373_;
}
else
{
return v___x_371_;
}
}
else
{
return v___x_369_;
}
}
else
{
return v___x_367_;
}
}
else
{
return v___x_365_;
}
}
else
{
return v___x_363_;
}
}
else
{
return v___x_361_;
}
}
else
{
return v___x_359_;
}
}
else
{
return v___x_357_;
}
}
else
{
return v___x_355_;
}
}
else
{
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial___boxed(lean_object* v_a_374_){
_start:
{
uint32_t v_a_242__boxed_375_; uint8_t v_res_376_; lean_object* v_r_377_; 
v_a_242__boxed_375_ = lean_unbox_uint32(v_a_374_);
lean_dec(v_a_374_);
v_res_376_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(v_a_242__boxed_375_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(lean_object* v___x_378_, lean_object* v_value_379_, lean_object* v_a_380_, lean_object* v_b_381_){
_start:
{
uint8_t v_decide_382_; 
v_decide_382_ = lean_nat_dec_eq(v_a_380_, v___x_378_);
if (v_decide_382_ == 0)
{
uint32_t v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_string_utf8_get_fast(v_value_379_, v_a_380_);
v___x_384_ = lean_string_utf8_next_fast(v_value_379_, v_a_380_);
lean_dec(v_a_380_);
v___x_385_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(v___x_383_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
v___x_386_ = lean_string_push(v_b_381_, v___x_383_);
v_a_380_ = v___x_384_;
v_b_381_ = v___x_386_;
goto _start;
}
else
{
uint32_t v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_388_ = 92;
v___x_389_ = lean_string_push(v_b_381_, v___x_388_);
v___x_390_ = lean_string_push(v___x_389_, v___x_383_);
v_a_380_ = v___x_384_;
v_b_381_ = v___x_390_;
goto _start;
}
}
else
{
lean_dec(v_a_380_);
return v_b_381_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg___boxed(lean_object* v___x_392_, lean_object* v_value_393_, lean_object* v_a_394_, lean_object* v_b_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_392_, v_value_393_, v_a_394_, v_b_395_);
lean_dec_ref(v_value_393_);
lean_dec(v___x_392_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(lean_object* v_value_397_){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_398_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_399_ = lean_string_utf8_byte_size(v_value_397_);
v___x_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_399_, v_value_397_, v___x_400_, v___x_398_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped___boxed(lean_object* v_value_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(v_value_402_);
lean_dec_ref(v_value_402_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0(lean_object* v___x_404_, lean_object* v___x_405_, lean_object* v_value_406_, lean_object* v_inst_407_, lean_object* v_R_408_, lean_object* v_a_409_, lean_object* v_b_410_, lean_object* v_c_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_405_, v_value_406_, v_a_409_, v_b_410_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___boxed(lean_object* v___x_413_, lean_object* v___x_414_, lean_object* v_value_415_, lean_object* v_inst_416_, lean_object* v_R_417_, lean_object* v_a_418_, lean_object* v_b_419_, lean_object* v_c_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0(v___x_413_, v___x_414_, v_value_415_, v_inst_416_, v_R_417_, v_a_418_, v_b_419_, v_c_420_);
lean_dec_ref(v_value_415_);
lean_dec(v___x_414_);
lean_dec_ref(v___x_413_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(lean_object* v_s_422_, lean_object* v_pos_423_){
_start:
{
lean_object* v_str_424_; lean_object* v_startInclusive_425_; lean_object* v_endExclusive_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; uint8_t v_decide_430_; 
v_str_424_ = lean_ctor_get(v_s_422_, 0);
v_startInclusive_425_ = lean_ctor_get(v_s_422_, 1);
v_endExclusive_426_ = lean_ctor_get(v_s_422_, 2);
v___x_427_ = lean_nat_add(v_startInclusive_425_, v_pos_423_);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_nat_sub(v_endExclusive_426_, v___x_427_);
v_decide_430_ = lean_nat_dec_eq(v___x_428_, v___x_429_);
lean_dec(v___x_429_);
if (v_decide_430_ == 0)
{
uint32_t v___x_431_; uint32_t v___x_432_; uint8_t v___x_433_; 
v___x_431_ = lean_string_utf8_get_fast(v_str_424_, v___x_427_);
v___x_432_ = 48;
v___x_433_ = lean_uint32_dec_le(v___x_432_, v___x_431_);
if (v___x_433_ == 0)
{
lean_dec(v___x_427_);
return v_pos_423_;
}
else
{
uint32_t v___x_434_; uint8_t v___x_435_; 
v___x_434_ = 57;
v___x_435_ = lean_uint32_dec_le(v___x_431_, v___x_434_);
if (v___x_435_ == 0)
{
lean_dec(v___x_427_);
return v_pos_423_;
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_436_ = lean_string_utf8_next_fast(v_str_424_, v___x_427_);
v___x_437_ = lean_nat_sub(v___x_436_, v___x_427_);
lean_dec(v___x_427_);
v___x_438_ = lean_nat_add(v_pos_423_, v___x_437_);
lean_dec(v___x_437_);
v___x_439_ = lean_nat_dec_lt(v_pos_423_, v___x_438_);
if (v___x_439_ == 0)
{
lean_dec(v___x_438_);
return v_pos_423_;
}
else
{
lean_dec(v_pos_423_);
v_pos_423_ = v___x_438_;
goto _start;
}
}
}
}
else
{
lean_dec(v___x_427_);
return v_pos_423_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0___boxed(lean_object* v_s_441_, lean_object* v_pos_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(v_s_441_, v_pos_442_);
lean_dec_ref(v_s_441_);
return v_res_443_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(lean_object* v_text_457_){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v_afterDigits_462_; uint8_t v___y_464_; uint8_t v___y_474_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_string_utf8_byte_size(v_text_457_);
lean_inc_ref_n(v_text_457_, 2);
v___x_460_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_460_, 0, v_text_457_);
lean_ctor_set(v___x_460_, 1, v___x_458_);
lean_ctor_set(v___x_460_, 2, v___x_459_);
v___x_461_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(v___x_460_, v___x_458_);
lean_dec_ref_known(v___x_460_, 3);
lean_inc(v___x_461_);
v_afterDigits_462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_afterDigits_462_, 0, v_text_457_);
lean_ctor_set(v_afterDigits_462_, 1, v___x_461_);
lean_ctor_set(v_afterDigits_462_, 2, v___x_459_);
v___x_537_ = lean_unsigned_to_nat(1u);
v___x_538_ = lean_nat_dec_le(v___x_537_, v___x_459_);
if (v___x_538_ == 0)
{
goto v___jp_532_;
}
else
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_540_ = lean_string_memcmp(v_text_457_, v___x_539_, v___x_458_, v___x_458_, v___x_537_);
if (v___x_540_ == 0)
{
goto v___jp_532_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_540_;
}
}
v___jp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v_decide_469_; 
v___x_465_ = lean_unsigned_to_nat(1u);
v___x_466_ = l_String_Slice_Pos_nextn(v_afterDigits_462_, v___x_458_, v___x_465_);
lean_dec_ref_known(v_afterDigits_462_, 3);
v___x_467_ = lean_nat_add(v___x_461_, v___x_466_);
lean_dec(v___x_466_);
lean_dec(v___x_461_);
v___x_468_ = lean_nat_sub(v___x_459_, v___x_467_);
v_decide_469_ = lean_nat_dec_eq(v___x_458_, v___x_468_);
lean_dec(v___x_468_);
if (v_decide_469_ == 0)
{
uint32_t v___x_470_; uint32_t v___x_471_; uint8_t v___x_472_; 
v___x_470_ = lean_string_utf8_get_fast(v_text_457_, v___x_467_);
lean_dec(v___x_467_);
lean_dec_ref(v_text_457_);
v___x_471_ = 32;
v___x_472_ = lean_uint32_dec_eq(v___x_470_, v___x_471_);
return v___x_472_;
}
else
{
lean_dec(v___x_467_);
lean_dec_ref(v_text_457_);
return v___y_464_;
}
}
v___jp_473_:
{
lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_unsigned_to_nat(1u);
v___x_476_ = lean_nat_sub(v___x_459_, v___x_461_);
v___x_477_ = lean_nat_dec_le(v___x_475_, v___x_476_);
lean_dec(v___x_476_);
if (v___x_477_ == 0)
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_477_;
}
else
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_479_ = lean_string_memcmp(v_text_457_, v___x_478_, v___x_461_, v___x_458_, v___x_475_);
if (v___x_479_ == 0)
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_479_;
}
else
{
v___y_464_ = v___y_474_;
goto v___jp_463_;
}
}
}
v___jp_480_:
{
uint8_t v_decide_481_; 
v_decide_481_ = lean_nat_dec_eq(v___x_458_, v___x_459_);
if (v_decide_481_ == 0)
{
uint32_t v___x_482_; uint32_t v___x_483_; uint8_t v___x_484_; 
v___x_482_ = lean_string_utf8_get_fast(v_text_457_, v___x_458_);
v___x_483_ = 48;
v___x_484_ = lean_uint32_dec_le(v___x_483_, v___x_482_);
if (v___x_484_ == 0)
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_484_;
}
else
{
uint32_t v___x_485_; uint8_t v___x_486_; 
v___x_485_ = 57;
v___x_486_ = lean_uint32_dec_le(v___x_482_, v___x_485_);
if (v___x_486_ == 0)
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_486_;
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_487_ = lean_unsigned_to_nat(1u);
v___x_488_ = lean_nat_sub(v___x_459_, v___x_461_);
v___x_489_ = lean_nat_dec_le(v___x_487_, v___x_488_);
lean_dec(v___x_488_);
if (v___x_489_ == 0)
{
v___y_474_ = v___x_486_;
goto v___jp_473_;
}
else
{
lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_490_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__1));
v___x_491_ = lean_string_memcmp(v_text_457_, v___x_490_, v___x_461_, v___x_458_, v___x_487_);
if (v___x_491_ == 0)
{
v___y_474_ = v___x_486_;
goto v___jp_473_;
}
else
{
v___y_464_ = v___x_486_;
goto v___jp_463_;
}
}
}
}
}
else
{
uint8_t v___x_492_; 
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
v___x_492_ = 0;
return v___x_492_;
}
}
v___jp_493_:
{
lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_494_ = lean_unsigned_to_nat(3u);
v___x_495_ = lean_nat_dec_le(v___x_494_, v___x_459_);
if (v___x_495_ == 0)
{
goto v___jp_480_;
}
else
{
lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_496_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2));
v___x_497_ = lean_string_memcmp(v_text_457_, v___x_496_, v___x_458_, v___x_458_, v___x_494_);
if (v___x_497_ == 0)
{
goto v___jp_480_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_497_;
}
}
}
v___jp_498_:
{
lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_499_ = lean_unsigned_to_nat(3u);
v___x_500_ = lean_nat_dec_le(v___x_499_, v___x_459_);
if (v___x_500_ == 0)
{
goto v___jp_493_;
}
else
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__3));
v___x_502_ = lean_string_memcmp(v_text_457_, v___x_501_, v___x_458_, v___x_458_, v___x_499_);
if (v___x_502_ == 0)
{
goto v___jp_493_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_502_;
}
}
}
v___jp_503_:
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_unsigned_to_nat(2u);
v___x_505_ = lean_nat_dec_le(v___x_504_, v___x_459_);
if (v___x_505_ == 0)
{
goto v___jp_498_;
}
else
{
lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_506_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4));
v___x_507_ = lean_string_memcmp(v_text_457_, v___x_506_, v___x_458_, v___x_458_, v___x_504_);
if (v___x_507_ == 0)
{
goto v___jp_498_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_507_;
}
}
}
v___jp_508_:
{
lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_509_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5));
v___x_510_ = lean_string_dec_eq(v_text_457_, v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_511_ = lean_unsigned_to_nat(2u);
v___x_512_ = lean_nat_dec_le(v___x_511_, v___x_459_);
if (v___x_512_ == 0)
{
goto v___jp_503_;
}
else
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__6));
v___x_514_ = lean_string_memcmp(v_text_457_, v___x_513_, v___x_458_, v___x_458_, v___x_511_);
if (v___x_514_ == 0)
{
goto v___jp_503_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_514_;
}
}
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_510_;
}
}
v___jp_515_:
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7));
v___x_517_ = lean_string_dec_eq(v_text_457_, v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_518_ = lean_unsigned_to_nat(2u);
v___x_519_ = lean_nat_dec_le(v___x_518_, v___x_459_);
if (v___x_519_ == 0)
{
goto v___jp_508_;
}
else
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8));
v___x_521_ = lean_string_memcmp(v_text_457_, v___x_520_, v___x_458_, v___x_458_, v___x_518_);
if (v___x_521_ == 0)
{
goto v___jp_508_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_521_;
}
}
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_517_;
}
}
v___jp_522_:
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_unsigned_to_nat(1u);
v___x_524_ = lean_nat_dec_le(v___x_523_, v___x_459_);
if (v___x_524_ == 0)
{
goto v___jp_515_;
}
else
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9));
v___x_526_ = lean_string_memcmp(v_text_457_, v___x_525_, v___x_458_, v___x_458_, v___x_523_);
if (v___x_526_ == 0)
{
goto v___jp_515_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_526_;
}
}
}
v___jp_527_:
{
lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_528_ = lean_unsigned_to_nat(1u);
v___x_529_ = lean_nat_dec_le(v___x_528_, v___x_459_);
if (v___x_529_ == 0)
{
goto v___jp_522_;
}
else
{
lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_530_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10));
v___x_531_ = lean_string_memcmp(v_text_457_, v___x_530_, v___x_458_, v___x_458_, v___x_528_);
if (v___x_531_ == 0)
{
goto v___jp_522_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_531_;
}
}
}
v___jp_532_:
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_dec_le(v___x_533_, v___x_459_);
if (v___x_534_ == 0)
{
goto v___jp_527_;
}
else
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__11));
v___x_536_ = lean_string_memcmp(v_text_457_, v___x_535_, v___x_458_, v___x_458_, v___x_533_);
if (v___x_536_ == 0)
{
goto v___jp_527_;
}
else
{
lean_dec_ref_known(v_afterDigits_462_, 3);
lean_dec(v___x_461_);
lean_dec_ref(v_text_457_);
return v___x_536_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___boxed(lean_object* v_text_541_){
_start:
{
uint8_t v_res_542_; lean_object* v_r_543_; 
v_res_542_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(v_text_541_);
v_r_543_ = lean_box(v_res_542_);
return v_r_543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(uint8_t v_atLineStart_545_, lean_object* v_value_546_){
_start:
{
lean_object* v_text_547_; 
v_text_547_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(v_value_546_);
if (v_atLineStart_545_ == 0)
{
lean_dec_ref(v_value_546_);
return v_text_547_;
}
else
{
uint8_t v___x_548_; 
v___x_548_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(v_value_546_);
if (v___x_548_ == 0)
{
return v_text_547_;
}
else
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_550_ = lean_string_append(v___x_549_, v_text_547_);
lean_dec_ref(v_text_547_);
return v___x_550_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___boxed(lean_object* v_atLineStart_551_, lean_object* v_value_552_){
_start:
{
uint8_t v_atLineStart_boxed_553_; lean_object* v_res_554_; 
v_atLineStart_boxed_553_ = lean_unbox(v_atLineStart_551_);
v_res_554_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v_atLineStart_boxed_553_, v_value_552_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(lean_object* v_s_555_, lean_object* v_pos_556_){
_start:
{
lean_object* v_str_557_; lean_object* v_startInclusive_558_; lean_object* v_endExclusive_559_; lean_object* v___x_560_; lean_object* v___x_567_; lean_object* v___x_568_; uint8_t v_decide_569_; 
v_str_557_ = lean_ctor_get(v_s_555_, 0);
v_startInclusive_558_ = lean_ctor_get(v_s_555_, 1);
v_endExclusive_559_ = lean_ctor_get(v_s_555_, 2);
v___x_560_ = lean_nat_add(v_startInclusive_558_, v_pos_556_);
v___x_567_ = lean_unsigned_to_nat(0u);
v___x_568_ = lean_nat_sub(v_endExclusive_559_, v___x_560_);
v_decide_569_ = lean_nat_dec_eq(v___x_567_, v___x_568_);
lean_dec(v___x_568_);
if (v_decide_569_ == 0)
{
uint32_t v___x_570_; uint32_t v___x_571_; uint8_t v___x_572_; 
v___x_570_ = lean_string_utf8_get_fast(v_str_557_, v___x_560_);
v___x_571_ = 32;
v___x_572_ = lean_uint32_dec_eq(v___x_570_, v___x_571_);
if (v___x_572_ == 0)
{
uint32_t v___x_573_; uint8_t v___x_574_; 
v___x_573_ = 9;
v___x_574_ = lean_uint32_dec_eq(v___x_570_, v___x_573_);
if (v___x_574_ == 0)
{
uint32_t v___x_575_; uint8_t v___x_576_; 
v___x_575_ = 13;
v___x_576_ = lean_uint32_dec_eq(v___x_570_, v___x_575_);
if (v___x_576_ == 0)
{
uint32_t v___x_577_; uint8_t v___x_578_; 
v___x_577_ = 10;
v___x_578_ = lean_uint32_dec_eq(v___x_570_, v___x_577_);
if (v___x_578_ == 0)
{
lean_dec(v___x_560_);
return v_pos_556_;
}
else
{
goto v___jp_561_;
}
}
else
{
goto v___jp_561_;
}
}
else
{
goto v___jp_561_;
}
}
else
{
goto v___jp_561_;
}
}
else
{
lean_dec(v___x_560_);
return v_pos_556_;
}
v___jp_561_:
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_562_ = lean_string_utf8_next_fast(v_str_557_, v___x_560_);
v___x_563_ = lean_nat_sub(v___x_562_, v___x_560_);
lean_dec(v___x_560_);
v___x_564_ = lean_nat_add(v_pos_556_, v___x_563_);
lean_dec(v___x_563_);
v___x_565_ = lean_nat_dec_lt(v_pos_556_, v___x_564_);
if (v___x_565_ == 0)
{
lean_dec(v___x_564_);
return v_pos_556_;
}
else
{
lean_dec(v_pos_556_);
v_pos_556_ = v___x_564_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0___boxed(lean_object* v_s_579_, lean_object* v_pos_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v_s_579_, v_pos_580_);
lean_dec_ref(v_s_579_);
return v_res_581_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(lean_object* v_s_582_){
_start:
{
lean_object* v_startInclusive_583_; lean_object* v_endExclusive_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v_decide_588_; 
v_startInclusive_583_ = lean_ctor_get(v_s_582_, 1);
v_endExclusive_584_ = lean_ctor_get(v_s_582_, 2);
v___x_585_ = lean_unsigned_to_nat(0u);
v___x_586_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v_s_582_, v___x_585_);
v___x_587_ = lean_nat_sub(v_endExclusive_584_, v_startInclusive_583_);
v_decide_588_ = lean_nat_dec_eq(v___x_586_, v___x_587_);
lean_dec(v___x_587_);
lean_dec(v___x_586_);
return v_decide_588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank___boxed(lean_object* v_s_589_){
_start:
{
uint8_t v_res_590_; lean_object* v_r_591_; 
v_res_590_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v_s_589_);
lean_dec_ref(v_s_589_);
v_r_591_ = lean_box(v_res_590_);
return v_r_591_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(lean_object* v_s_592_, lean_object* v_a_593_, lean_object* v_b_594_){
_start:
{
lean_object* v_str_595_; lean_object* v_startInclusive_596_; lean_object* v_endExclusive_597_; lean_object* v___x_598_; uint8_t v_decide_599_; 
v_str_595_ = lean_ctor_get(v_s_592_, 0);
v_startInclusive_596_ = lean_ctor_get(v_s_592_, 1);
v_endExclusive_597_ = lean_ctor_get(v_s_592_, 2);
v___x_598_ = lean_nat_sub(v_endExclusive_597_, v_startInclusive_596_);
v_decide_599_ = lean_nat_dec_eq(v_a_593_, v___x_598_);
lean_dec(v___x_598_);
if (v_decide_599_ == 0)
{
lean_object* v___x_600_; uint32_t v___x_601_; uint32_t v___x_602_; uint8_t v___x_603_; 
v___x_600_ = lean_nat_add(v_startInclusive_596_, v_a_593_);
lean_dec(v_a_593_);
v___x_601_ = lean_string_utf8_get_fast(v_str_595_, v___x_600_);
v___x_602_ = 32;
v___x_603_ = lean_uint32_dec_eq(v___x_601_, v___x_602_);
if (v___x_603_ == 0)
{
lean_dec(v___x_600_);
return v_b_594_;
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_604_ = lean_string_utf8_next_fast(v_str_595_, v___x_600_);
lean_dec(v___x_600_);
v___x_605_ = lean_nat_sub(v___x_604_, v_startInclusive_596_);
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_add(v_b_594_, v___x_606_);
lean_dec(v_b_594_);
v_a_593_ = v___x_605_;
v_b_594_ = v___x_607_;
goto _start;
}
}
else
{
lean_dec(v_a_593_);
return v_b_594_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg___boxed(lean_object* v_s_609_, lean_object* v_a_610_, lean_object* v_b_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_609_, v_a_610_, v_b_611_);
lean_dec_ref(v_s_609_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(lean_object* v_s_613_){
_start:
{
lean_object* v_n_614_; lean_object* v___x_615_; 
v_n_614_ = lean_unsigned_to_nat(0u);
v___x_615_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_613_, v_n_614_, v_n_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation___boxed(lean_object* v_s_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v_s_616_);
lean_dec_ref(v_s_616_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0(lean_object* v_s_618_, lean_object* v_inst_619_, lean_object* v_R_620_, lean_object* v_a_621_, lean_object* v_b_622_, lean_object* v_c_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_618_, v_a_621_, v_b_622_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___boxed(lean_object* v_s_625_, lean_object* v_inst_626_, lean_object* v_R_627_, lean_object* v_a_628_, lean_object* v_b_629_, lean_object* v_c_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0(v_s_625_, v_inst_626_, v_R_627_, v_a_628_, v_b_629_, v_c_630_);
lean_dec_ref(v_s_625_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(lean_object* v___x_632_, lean_object* v___x_633_, lean_object* v_src_634_, lean_object* v___x_635_, lean_object* v_a_636_, lean_object* v_b_637_){
_start:
{
lean_object* v_it_639_; lean_object* v_out_640_; 
if (!lean_is_scalar(v_a_636_))
{
lean_object* v_currPos_659_; lean_object* v_searcher_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_689_; 
v_currPos_659_ = lean_ctor_get(v_a_636_, 0);
v_searcher_660_ = lean_ctor_get(v_a_636_, 1);
v_isSharedCheck_689_ = !lean_is_exclusive(v_a_636_);
if (v_isSharedCheck_689_ == 0)
{
v___x_662_ = v_a_636_;
v_isShared_663_ = v_isSharedCheck_689_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_searcher_660_);
lean_inc(v_currPos_659_);
lean_dec(v_a_636_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_689_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v_str_664_; lean_object* v_startInclusive_665_; lean_object* v_endExclusive_666_; lean_object* v___x_667_; uint8_t v_decide_668_; 
v_str_664_ = lean_ctor_get(v___x_632_, 0);
v_startInclusive_665_ = lean_ctor_get(v___x_632_, 1);
v_endExclusive_666_ = lean_ctor_get(v___x_632_, 2);
v___x_667_ = lean_nat_sub(v_endExclusive_666_, v_startInclusive_665_);
v_decide_668_ = lean_nat_dec_eq(v_searcher_660_, v___x_667_);
lean_dec(v___x_667_);
if (v_decide_668_ == 0)
{
uint32_t v___x_669_; lean_object* v___x_670_; uint32_t v___x_671_; uint8_t v___x_672_; 
v___x_669_ = 10;
v___x_670_ = lean_nat_add(v_startInclusive_665_, v_searcher_660_);
v___x_671_ = lean_string_utf8_get_fast(v_str_664_, v___x_670_);
v___x_672_ = lean_uint32_dec_eq(v___x_671_, v___x_669_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_676_; 
lean_dec(v_searcher_660_);
v___x_673_ = lean_string_utf8_next_fast(v_str_664_, v___x_670_);
lean_dec(v___x_670_);
v___x_674_ = lean_nat_sub(v___x_673_, v_startInclusive_665_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 1, v___x_674_);
v___x_676_ = v___x_662_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_currPos_659_);
lean_ctor_set(v_reuseFailAlloc_678_, 1, v___x_674_);
v___x_676_ = v_reuseFailAlloc_678_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
v_a_636_ = v___x_676_;
goto _start;
}
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v_slice_682_; lean_object* v_nextIt_684_; 
v___x_679_ = lean_string_utf8_next_fast(v_str_664_, v___x_670_);
v___x_680_ = lean_nat_sub(v___x_679_, v___x_670_);
lean_dec(v___x_670_);
v___x_681_ = lean_nat_add(v_searcher_660_, v___x_680_);
lean_dec(v___x_680_);
lean_dec(v_searcher_660_);
lean_inc_ref(v___x_632_);
v_slice_682_ = l_String_Slice_slice_x21(v___x_632_, v_currPos_659_, v___x_681_);
lean_dec(v_currPos_659_);
lean_inc(v___x_681_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 1, v___x_681_);
lean_ctor_set(v___x_662_, 0, v___x_681_);
v_nextIt_684_ = v___x_662_;
goto v_reusejp_683_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v___x_681_);
lean_ctor_set(v_reuseFailAlloc_685_, 1, v___x_681_);
v_nextIt_684_ = v_reuseFailAlloc_685_;
goto v_reusejp_683_;
}
v_reusejp_683_:
{
v_it_639_ = v_nextIt_684_;
v_out_640_ = v_slice_682_;
goto v___jp_638_;
}
}
}
else
{
uint8_t v_decide_686_; 
lean_del_object(v___x_662_);
lean_dec(v_searcher_660_);
v_decide_686_ = lean_nat_dec_eq(v_currPos_659_, v___x_633_);
if (v_decide_686_ == 0)
{
lean_object* v_slice_687_; lean_object* v___x_688_; 
lean_inc(v___x_635_);
lean_inc_ref(v_src_634_);
v_slice_687_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_687_, 0, v_src_634_);
lean_ctor_set(v_slice_687_, 1, v_currPos_659_);
lean_ctor_set(v_slice_687_, 2, v___x_635_);
v___x_688_ = lean_box(1);
v_it_639_ = v___x_688_;
v_out_640_ = v_slice_687_;
goto v___jp_638_;
}
else
{
lean_dec(v_currPos_659_);
lean_dec(v___x_635_);
lean_dec_ref(v_src_634_);
lean_dec_ref(v___x_632_);
return v_b_637_;
}
}
}
}
else
{
lean_dec(v___x_635_);
lean_dec_ref(v_src_634_);
lean_dec_ref(v___x_632_);
return v_b_637_;
}
v___jp_638_:
{
lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_641_ = l_String_Slice_lines_lineMap(v_out_640_);
v___x_642_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_641_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; 
v___x_643_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v___x_641_);
lean_dec_ref(v___x_641_);
if (!lean_is_scalar(v_b_637_))
{
lean_object* v_val_646_; uint8_t v___x_647_; 
v_val_646_ = lean_ctor_get(v_b_637_, 0);
v___x_647_ = lean_nat_dec_le(v___x_643_, v_val_646_);
if (v___x_647_ == 0)
{
lean_dec(v___x_643_);
v_a_636_ = v_it_639_;
goto _start;
}
else
{
lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
v_isSharedCheck_656_ = !lean_is_exclusive(v_b_637_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; 
v_unused_657_ = lean_ctor_get(v_b_637_, 0);
lean_dec(v_unused_657_);
v___x_650_ = v_b_637_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_dec(v_b_637_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_643_);
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_643_);
v___x_653_ = v_reuseFailAlloc_655_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
v_a_636_ = v_it_639_;
v_b_637_ = v___x_653_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_644_; 
v___x_644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
v_a_636_ = v_it_639_;
v_b_637_ = v___x_644_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_641_);
v_a_636_ = v_it_639_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg___boxed(lean_object* v___x_690_, lean_object* v___x_691_, lean_object* v_src_692_, lean_object* v___x_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_690_, v___x_691_, v_src_692_, v___x_693_, v_a_694_, v_b_695_);
lean_dec(v___x_691_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(lean_object* v___x_697_, lean_object* v___x_698_, lean_object* v_src_699_, lean_object* v___x_700_, lean_object* v_a_701_, lean_object* v_b_702_){
_start:
{
lean_object* v_it_704_; lean_object* v_out_705_; 
if (!lean_is_scalar(v_a_701_))
{
lean_object* v_currPos_724_; lean_object* v_searcher_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_754_; 
v_currPos_724_ = lean_ctor_get(v_a_701_, 0);
v_searcher_725_ = lean_ctor_get(v_a_701_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_a_701_);
if (v_isSharedCheck_754_ == 0)
{
v___x_727_ = v_a_701_;
v_isShared_728_ = v_isSharedCheck_754_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_searcher_725_);
lean_inc(v_currPos_724_);
lean_dec(v_a_701_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_754_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v_str_729_; lean_object* v_startInclusive_730_; lean_object* v_endExclusive_731_; lean_object* v___x_732_; uint8_t v_decide_733_; 
v_str_729_ = lean_ctor_get(v___x_697_, 0);
v_startInclusive_730_ = lean_ctor_get(v___x_697_, 1);
v_endExclusive_731_ = lean_ctor_get(v___x_697_, 2);
v___x_732_ = lean_nat_sub(v_endExclusive_731_, v_startInclusive_730_);
v_decide_733_ = lean_nat_dec_eq(v_searcher_725_, v___x_732_);
lean_dec(v___x_732_);
if (v_decide_733_ == 0)
{
lean_object* v___x_734_; uint32_t v___x_735_; uint32_t v___x_736_; uint8_t v___x_737_; 
v___x_734_ = lean_nat_add(v_startInclusive_730_, v_searcher_725_);
v___x_735_ = lean_string_utf8_get_fast(v_str_729_, v___x_734_);
v___x_736_ = 10;
v___x_737_ = lean_uint32_dec_eq(v___x_735_, v___x_736_);
if (v___x_737_ == 0)
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_741_; 
lean_dec(v_searcher_725_);
v___x_738_ = lean_string_utf8_next_fast(v_str_729_, v___x_734_);
lean_dec(v___x_734_);
v___x_739_ = lean_nat_sub(v___x_738_, v_startInclusive_730_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 1, v___x_739_);
v___x_741_ = v___x_727_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_currPos_724_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___x_739_);
v___x_741_ = v_reuseFailAlloc_743_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
lean_object* v___x_742_; 
v___x_742_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_697_, v___x_698_, v_src_699_, v___x_700_, v___x_741_, v_b_702_);
return v___x_742_;
}
}
else
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v_slice_747_; lean_object* v_nextIt_749_; 
v___x_744_ = lean_string_utf8_next_fast(v_str_729_, v___x_734_);
v___x_745_ = lean_nat_sub(v___x_744_, v___x_734_);
lean_dec(v___x_734_);
v___x_746_ = lean_nat_add(v_searcher_725_, v___x_745_);
lean_dec(v___x_745_);
lean_dec(v_searcher_725_);
lean_inc_ref(v___x_697_);
v_slice_747_ = l_String_Slice_slice_x21(v___x_697_, v_currPos_724_, v___x_746_);
lean_dec(v_currPos_724_);
lean_inc(v___x_746_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 1, v___x_746_);
lean_ctor_set(v___x_727_, 0, v___x_746_);
v_nextIt_749_ = v___x_727_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___x_746_);
v_nextIt_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
v_it_704_ = v_nextIt_749_;
v_out_705_ = v_slice_747_;
goto v___jp_703_;
}
}
}
else
{
uint8_t v_decide_751_; 
lean_del_object(v___x_727_);
lean_dec(v_searcher_725_);
v_decide_751_ = lean_nat_dec_eq(v_currPos_724_, v___x_698_);
if (v_decide_751_ == 0)
{
lean_object* v_slice_752_; lean_object* v___x_753_; 
lean_inc(v___x_700_);
lean_inc_ref(v_src_699_);
v_slice_752_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_752_, 0, v_src_699_);
lean_ctor_set(v_slice_752_, 1, v_currPos_724_);
lean_ctor_set(v_slice_752_, 2, v___x_700_);
v___x_753_ = lean_box(1);
v_it_704_ = v___x_753_;
v_out_705_ = v_slice_752_;
goto v___jp_703_;
}
else
{
lean_dec(v_currPos_724_);
lean_dec(v___x_700_);
lean_dec_ref(v_src_699_);
lean_dec_ref(v___x_697_);
return v_b_702_;
}
}
}
}
else
{
lean_dec(v___x_700_);
lean_dec_ref(v_src_699_);
lean_dec_ref(v___x_697_);
return v_b_702_;
}
v___jp_703_:
{
lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_706_ = l_String_Slice_lines_lineMap(v_out_705_);
v___x_707_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_706_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; 
v___x_708_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v___x_706_);
lean_dec_ref(v___x_706_);
if (!lean_is_scalar(v_b_702_))
{
lean_object* v_val_711_; uint8_t v___x_712_; 
v_val_711_ = lean_ctor_get(v_b_702_, 0);
v___x_712_ = lean_nat_dec_le(v___x_708_, v_val_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; 
lean_dec(v___x_708_);
v___x_713_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_697_, v___x_698_, v_src_699_, v___x_700_, v_it_704_, v_b_702_);
return v___x_713_;
}
else
{
lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_721_; 
v_isSharedCheck_721_ = !lean_is_exclusive(v_b_702_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; 
v_unused_722_ = lean_ctor_get(v_b_702_, 0);
lean_dec(v_unused_722_);
v___x_715_ = v_b_702_;
v_isShared_716_ = v_isSharedCheck_721_;
goto v_resetjp_714_;
}
else
{
lean_dec(v_b_702_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_721_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_718_; 
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 0, v___x_708_);
v___x_718_ = v___x_715_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_708_);
v___x_718_ = v_reuseFailAlloc_720_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_719_; 
v___x_719_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_697_, v___x_698_, v_src_699_, v___x_700_, v_it_704_, v___x_718_);
return v___x_719_;
}
}
}
}
else
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
v___x_710_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_697_, v___x_698_, v_src_699_, v___x_700_, v_it_704_, v___x_709_);
return v___x_710_;
}
}
else
{
lean_object* v___x_723_; 
lean_dec_ref(v___x_706_);
v___x_723_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_697_, v___x_698_, v_src_699_, v___x_700_, v_it_704_, v_b_702_);
return v___x_723_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg___boxed(lean_object* v___x_755_, lean_object* v___x_756_, lean_object* v_src_757_, lean_object* v___x_758_, lean_object* v_a_759_, lean_object* v_b_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_755_, v___x_756_, v_src_757_, v___x_758_, v_a_759_, v_b_760_);
lean_dec(v___x_756_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(lean_object* v___x_762_, lean_object* v_i_763_, lean_object* v_out_764_, lean_object* v_pending_765_, lean_object* v___y_766_, lean_object* v_____r_767_, lean_object* v_out_768_){
_start:
{
lean_object* v_str_769_; lean_object* v_startInclusive_770_; lean_object* v_endExclusive_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v_str_769_ = lean_ctor_get(v___x_762_, 0);
v_startInclusive_770_ = lean_ctor_get(v___x_762_, 1);
v_endExclusive_771_ = lean_ctor_get(v___x_762_, 2);
v___x_772_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_i_763_, v_out_764_);
v___x_773_ = lean_string_append(v_out_768_, v___x_772_);
lean_dec_ref(v___x_772_);
lean_inc(v_pending_765_);
v___x_774_ = l_String_Slice_Pos_nextn(v___x_762_, v_pending_765_, v___y_766_);
v___x_775_ = lean_nat_add(v_startInclusive_770_, v___x_774_);
lean_dec(v___x_774_);
v___x_776_ = lean_string_utf8_extract_fast(v_str_769_, v___x_775_, v_endExclusive_771_);
lean_dec(v___x_775_);
v___x_777_ = lean_string_append(v___x_773_, v___x_776_);
lean_dec_ref(v___x_776_);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v_pending_765_);
v___x_779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0___boxed(lean_object* v___x_780_, lean_object* v_i_781_, lean_object* v_out_782_, lean_object* v_pending_783_, lean_object* v___y_784_, lean_object* v_____r_785_, lean_object* v_out_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_780_, v_i_781_, v_out_782_, v_pending_783_, v___y_784_, v_____r_785_, v_out_786_);
lean_dec_ref(v___x_780_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(lean_object* v_i_788_, lean_object* v___y_789_, lean_object* v___x_790_, lean_object* v___x_791_, lean_object* v_src_792_, lean_object* v___x_793_, lean_object* v_a_794_, lean_object* v_b_795_){
_start:
{
lean_object* v___y_797_; lean_object* v_val_798_; 
if (!lean_is_scalar(v_a_794_))
{
lean_object* v_currPos_802_; lean_object* v_searcher_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_866_; 
v_currPos_802_ = lean_ctor_get(v_a_794_, 0);
v_searcher_803_ = lean_ctor_get(v_a_794_, 1);
v_isSharedCheck_866_ = !lean_is_exclusive(v_a_794_);
if (v_isSharedCheck_866_ == 0)
{
v___x_805_ = v_a_794_;
v_isShared_806_ = v_isSharedCheck_866_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_searcher_803_);
lean_inc(v_currPos_802_);
lean_dec(v_a_794_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_866_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v_str_807_; lean_object* v_startInclusive_808_; lean_object* v_endExclusive_809_; lean_object* v_out_810_; lean_object* v_pending_811_; lean_object* v_it_813_; lean_object* v_out_814_; lean_object* v___x_844_; uint8_t v_decide_845_; 
v_str_807_ = lean_ctor_get(v___x_790_, 0);
v_startInclusive_808_ = lean_ctor_get(v___x_790_, 1);
v_endExclusive_809_ = lean_ctor_get(v___x_790_, 2);
v_out_810_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_pending_811_ = lean_unsigned_to_nat(0u);
v___x_844_ = lean_nat_sub(v_endExclusive_809_, v_startInclusive_808_);
v_decide_845_ = lean_nat_dec_eq(v_searcher_803_, v___x_844_);
lean_dec(v___x_844_);
if (v_decide_845_ == 0)
{
uint32_t v___x_846_; lean_object* v___x_847_; uint32_t v___x_848_; uint8_t v___x_849_; 
v___x_846_ = 10;
v___x_847_ = lean_nat_add(v_startInclusive_808_, v_searcher_803_);
v___x_848_ = lean_string_utf8_get_fast(v_str_807_, v___x_847_);
v___x_849_ = lean_uint32_dec_eq(v___x_848_, v___x_846_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
lean_dec(v_searcher_803_);
v___x_850_ = lean_string_utf8_next_fast(v_str_807_, v___x_847_);
lean_dec(v___x_847_);
v___x_851_ = lean_nat_sub(v___x_850_, v_startInclusive_808_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 1, v___x_851_);
v___x_853_ = v___x_805_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_currPos_802_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___x_851_);
v___x_853_ = v_reuseFailAlloc_855_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
v_a_794_ = v___x_853_;
goto _start;
}
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v_slice_859_; lean_object* v_nextIt_861_; 
v___x_856_ = lean_string_utf8_next_fast(v_str_807_, v___x_847_);
v___x_857_ = lean_nat_sub(v___x_856_, v___x_847_);
lean_dec(v___x_847_);
v___x_858_ = lean_nat_add(v_searcher_803_, v___x_857_);
lean_dec(v___x_857_);
lean_dec(v_searcher_803_);
lean_inc_ref(v___x_790_);
v_slice_859_ = l_String_Slice_slice_x21(v___x_790_, v_currPos_802_, v___x_858_);
lean_dec(v_currPos_802_);
lean_inc(v___x_858_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 1, v___x_858_);
lean_ctor_set(v___x_805_, 0, v___x_858_);
v_nextIt_861_ = v___x_805_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_858_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v___x_858_);
v_nextIt_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
v_it_813_ = v_nextIt_861_;
v_out_814_ = v_slice_859_;
goto v___jp_812_;
}
}
}
else
{
uint8_t v_decide_863_; 
lean_del_object(v___x_805_);
lean_dec(v_searcher_803_);
v_decide_863_ = lean_nat_dec_eq(v_currPos_802_, v___x_791_);
if (v_decide_863_ == 0)
{
lean_object* v_slice_864_; lean_object* v___x_865_; 
lean_inc(v___x_793_);
lean_inc_ref(v_src_792_);
v_slice_864_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_864_, 0, v_src_792_);
lean_ctor_set(v_slice_864_, 1, v_currPos_802_);
lean_ctor_set(v_slice_864_, 2, v___x_793_);
v___x_865_ = lean_box(1);
v_it_813_ = v___x_865_;
v_out_814_ = v_slice_864_;
goto v___jp_812_;
}
else
{
lean_dec(v_currPos_802_);
lean_dec(v___x_793_);
lean_dec_ref(v_src_792_);
lean_dec_ref(v___x_790_);
lean_dec(v___y_789_);
lean_dec(v_i_788_);
return v_b_795_;
}
}
v___jp_812_:
{
lean_object* v_fst_815_; lean_object* v_snd_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_843_; 
v_fst_815_ = lean_ctor_get(v_b_795_, 0);
v_snd_816_ = lean_ctor_get(v_b_795_, 1);
v_isSharedCheck_843_ = !lean_is_exclusive(v_b_795_);
if (v_isSharedCheck_843_ == 0)
{
v___x_818_ = v_b_795_;
v_isShared_819_ = v_isSharedCheck_843_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_snd_816_);
lean_inc(v_fst_815_);
lean_dec(v_b_795_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_843_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_820_ = l_String_Slice_lines_lineMap(v_out_814_);
v___x_821_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; uint8_t v___x_823_; 
lean_del_object(v___x_818_);
v___x_822_ = lean_string_utf8_byte_size(v_fst_815_);
v___x_823_ = lean_nat_dec_eq(v___x_822_, v_pending_811_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_824_ = lean_unsigned_to_nat(1u);
v___x_825_ = lean_nat_add(v_snd_816_, v___x_824_);
lean_dec(v_snd_816_);
v___x_826_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_825_, v_fst_815_);
v___x_827_ = lean_box(0);
lean_inc(v___y_789_);
lean_inc(v_i_788_);
v___x_828_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_820_, v_i_788_, v_out_810_, v_pending_811_, v___y_789_, v___x_827_, v___x_826_);
lean_dec_ref(v___x_820_);
v___y_797_ = v_it_813_;
v_val_798_ = v___x_828_;
goto v___jp_796_;
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; 
lean_dec(v_snd_816_);
v___x_829_ = lean_box(0);
lean_inc(v___y_789_);
lean_inc(v_i_788_);
v___x_830_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_820_, v_i_788_, v_out_810_, v_pending_811_, v___y_789_, v___x_829_, v_fst_815_);
lean_dec_ref(v___x_820_);
v___y_797_ = v_it_813_;
v_val_798_ = v___x_830_;
goto v___jp_796_;
}
}
else
{
lean_object* v___x_831_; uint8_t v___x_832_; 
lean_dec_ref(v___x_820_);
v___x_831_ = lean_string_utf8_byte_size(v_fst_815_);
v___x_832_ = lean_nat_dec_eq(v___x_831_, v_pending_811_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_836_; 
v___x_833_ = lean_unsigned_to_nat(1u);
v___x_834_ = lean_nat_add(v_snd_816_, v___x_833_);
lean_dec(v_snd_816_);
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 1, v___x_834_);
v___x_836_ = v___x_818_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_fst_815_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v___x_834_);
v___x_836_ = v_reuseFailAlloc_838_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
v_a_794_ = v_it_813_;
v_b_795_ = v___x_836_;
goto _start;
}
}
else
{
lean_object* v___x_840_; 
if (v_isShared_819_ == 0)
{
v___x_840_ = v___x_818_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_fst_815_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_snd_816_);
v___x_840_ = v_reuseFailAlloc_842_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
v_a_794_ = v_it_813_;
v_b_795_ = v___x_840_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_793_);
lean_dec_ref(v_src_792_);
lean_dec_ref(v___x_790_);
lean_dec(v___y_789_);
lean_dec(v_i_788_);
return v_b_795_;
}
v___jp_796_:
{
if (lean_ptr_tag(v_val_798_) == 0)
{
lean_object* v_a_799_; 
lean_dec(v___y_797_);
lean_dec(v___x_793_);
lean_dec_ref(v_src_792_);
lean_dec_ref(v___x_790_);
lean_dec(v___y_789_);
lean_dec(v_i_788_);
v_a_799_ = lean_ctor_get(v_val_798_, 0);
lean_inc(v_a_799_);
lean_dec_ref_known(v_val_798_, 1);
return v_a_799_;
}
else
{
lean_object* v_a_800_; 
v_a_800_ = lean_ctor_get(v_val_798_, 0);
lean_inc(v_a_800_);
lean_dec_ref_known(v_val_798_, 1);
v_a_794_ = v___y_797_;
v_b_795_ = v_a_800_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg___boxed(lean_object* v_i_867_, lean_object* v___y_868_, lean_object* v___x_869_, lean_object* v___x_870_, lean_object* v_src_871_, lean_object* v___x_872_, lean_object* v_a_873_, lean_object* v_b_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_867_, v___y_868_, v___x_869_, v___x_870_, v_src_871_, v___x_872_, v_a_873_, v_b_874_);
lean_dec(v___x_870_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(lean_object* v_i_876_, lean_object* v___y_877_, lean_object* v___x_878_, lean_object* v___x_879_, lean_object* v_src_880_, lean_object* v___x_881_, lean_object* v_a_882_, lean_object* v_b_883_){
_start:
{
lean_object* v___y_885_; lean_object* v_val_886_; 
if (!lean_is_scalar(v_a_882_))
{
lean_object* v_currPos_890_; lean_object* v_searcher_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_954_; 
v_currPos_890_ = lean_ctor_get(v_a_882_, 0);
v_searcher_891_ = lean_ctor_get(v_a_882_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v_a_882_);
if (v_isSharedCheck_954_ == 0)
{
v___x_893_ = v_a_882_;
v_isShared_894_ = v_isSharedCheck_954_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_searcher_891_);
lean_inc(v_currPos_890_);
lean_dec(v_a_882_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_954_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v_str_895_; lean_object* v_startInclusive_896_; lean_object* v_endExclusive_897_; lean_object* v_out_898_; lean_object* v_pending_899_; lean_object* v_it_901_; lean_object* v_out_902_; lean_object* v___x_932_; uint8_t v_decide_933_; 
v_str_895_ = lean_ctor_get(v___x_878_, 0);
v_startInclusive_896_ = lean_ctor_get(v___x_878_, 1);
v_endExclusive_897_ = lean_ctor_get(v___x_878_, 2);
v_out_898_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_pending_899_ = lean_unsigned_to_nat(0u);
v___x_932_ = lean_nat_sub(v_endExclusive_897_, v_startInclusive_896_);
v_decide_933_ = lean_nat_dec_eq(v_searcher_891_, v___x_932_);
lean_dec(v___x_932_);
if (v_decide_933_ == 0)
{
lean_object* v___x_934_; uint32_t v___x_935_; uint32_t v___x_936_; uint8_t v___x_937_; 
v___x_934_ = lean_nat_add(v_startInclusive_896_, v_searcher_891_);
v___x_935_ = lean_string_utf8_get_fast(v_str_895_, v___x_934_);
v___x_936_ = 10;
v___x_937_ = lean_uint32_dec_eq(v___x_935_, v___x_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_941_; 
lean_dec(v_searcher_891_);
v___x_938_ = lean_string_utf8_next_fast(v_str_895_, v___x_934_);
lean_dec(v___x_934_);
v___x_939_ = lean_nat_sub(v___x_938_, v_startInclusive_896_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 1, v___x_939_);
v___x_941_ = v___x_893_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_currPos_890_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v___x_939_);
v___x_941_ = v_reuseFailAlloc_943_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v___x_942_; 
v___x_942_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_876_, v___y_877_, v___x_878_, v___x_879_, v_src_880_, v___x_881_, v___x_941_, v_b_883_);
return v___x_942_;
}
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v_slice_947_; lean_object* v_nextIt_949_; 
v___x_944_ = lean_string_utf8_next_fast(v_str_895_, v___x_934_);
v___x_945_ = lean_nat_sub(v___x_944_, v___x_934_);
lean_dec(v___x_934_);
v___x_946_ = lean_nat_add(v_searcher_891_, v___x_945_);
lean_dec(v___x_945_);
lean_dec(v_searcher_891_);
lean_inc_ref(v___x_878_);
v_slice_947_ = l_String_Slice_slice_x21(v___x_878_, v_currPos_890_, v___x_946_);
lean_dec(v_currPos_890_);
lean_inc(v___x_946_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 1, v___x_946_);
lean_ctor_set(v___x_893_, 0, v___x_946_);
v_nextIt_949_ = v___x_893_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v___x_946_);
v_nextIt_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
v_it_901_ = v_nextIt_949_;
v_out_902_ = v_slice_947_;
goto v___jp_900_;
}
}
}
else
{
uint8_t v_decide_951_; 
lean_del_object(v___x_893_);
lean_dec(v_searcher_891_);
v_decide_951_ = lean_nat_dec_eq(v_currPos_890_, v___x_879_);
if (v_decide_951_ == 0)
{
lean_object* v_slice_952_; lean_object* v___x_953_; 
lean_inc(v___x_881_);
lean_inc_ref(v_src_880_);
v_slice_952_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_952_, 0, v_src_880_);
lean_ctor_set(v_slice_952_, 1, v_currPos_890_);
lean_ctor_set(v_slice_952_, 2, v___x_881_);
v___x_953_ = lean_box(1);
v_it_901_ = v___x_953_;
v_out_902_ = v_slice_952_;
goto v___jp_900_;
}
else
{
lean_dec(v_currPos_890_);
lean_dec(v___x_881_);
lean_dec_ref(v_src_880_);
lean_dec_ref(v___x_878_);
lean_dec(v___y_877_);
lean_dec(v_i_876_);
return v_b_883_;
}
}
v___jp_900_:
{
lean_object* v_fst_903_; lean_object* v_snd_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_931_; 
v_fst_903_ = lean_ctor_get(v_b_883_, 0);
v_snd_904_ = lean_ctor_get(v_b_883_, 1);
v_isSharedCheck_931_ = !lean_is_exclusive(v_b_883_);
if (v_isSharedCheck_931_ == 0)
{
v___x_906_ = v_b_883_;
v_isShared_907_ = v_isSharedCheck_931_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_snd_904_);
lean_inc(v_fst_903_);
lean_dec(v_b_883_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_931_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_908_ = l_String_Slice_lines_lineMap(v_out_902_);
v___x_909_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_908_);
if (v___x_909_ == 0)
{
lean_object* v___x_910_; uint8_t v___x_911_; 
lean_del_object(v___x_906_);
v___x_910_ = lean_string_utf8_byte_size(v_fst_903_);
v___x_911_ = lean_nat_dec_eq(v___x_910_, v_pending_899_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_912_ = lean_unsigned_to_nat(1u);
v___x_913_ = lean_nat_add(v_snd_904_, v___x_912_);
lean_dec(v_snd_904_);
v___x_914_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_913_, v_fst_903_);
v___x_915_ = lean_box(0);
lean_inc(v___y_877_);
lean_inc(v_i_876_);
v___x_916_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_908_, v_i_876_, v_out_898_, v_pending_899_, v___y_877_, v___x_915_, v___x_914_);
lean_dec_ref(v___x_908_);
v___y_885_ = v_it_901_;
v_val_886_ = v___x_916_;
goto v___jp_884_;
}
else
{
lean_object* v___x_917_; lean_object* v___x_918_; 
lean_dec(v_snd_904_);
v___x_917_ = lean_box(0);
lean_inc(v___y_877_);
lean_inc(v_i_876_);
v___x_918_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_908_, v_i_876_, v_out_898_, v_pending_899_, v___y_877_, v___x_917_, v_fst_903_);
lean_dec_ref(v___x_908_);
v___y_885_ = v_it_901_;
v_val_886_ = v___x_918_;
goto v___jp_884_;
}
}
else
{
lean_object* v___x_919_; uint8_t v___x_920_; 
lean_dec_ref(v___x_908_);
v___x_919_ = lean_string_utf8_byte_size(v_fst_903_);
v___x_920_ = lean_nat_dec_eq(v___x_919_, v_pending_899_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_924_; 
v___x_921_ = lean_unsigned_to_nat(1u);
v___x_922_ = lean_nat_add(v_snd_904_, v___x_921_);
lean_dec(v_snd_904_);
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 1, v___x_922_);
v___x_924_ = v___x_906_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_fst_903_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v___x_922_);
v___x_924_ = v_reuseFailAlloc_926_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
lean_object* v___x_925_; 
v___x_925_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_876_, v___y_877_, v___x_878_, v___x_879_, v_src_880_, v___x_881_, v_it_901_, v___x_924_);
return v___x_925_;
}
}
else
{
lean_object* v___x_928_; 
if (v_isShared_907_ == 0)
{
v___x_928_ = v___x_906_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_fst_903_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_snd_904_);
v___x_928_ = v_reuseFailAlloc_930_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_929_; 
v___x_929_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_876_, v___y_877_, v___x_878_, v___x_879_, v_src_880_, v___x_881_, v_it_901_, v___x_928_);
return v___x_929_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_881_);
lean_dec_ref(v_src_880_);
lean_dec_ref(v___x_878_);
lean_dec(v___y_877_);
lean_dec(v_i_876_);
return v_b_883_;
}
v___jp_884_:
{
if (lean_ptr_tag(v_val_886_) == 0)
{
lean_object* v_a_887_; 
lean_dec(v___y_885_);
lean_dec(v___x_881_);
lean_dec_ref(v_src_880_);
lean_dec_ref(v___x_878_);
lean_dec(v___y_877_);
lean_dec(v_i_876_);
v_a_887_ = lean_ctor_get(v_val_886_, 0);
lean_inc(v_a_887_);
lean_dec_ref_known(v_val_886_, 1);
return v_a_887_;
}
else
{
lean_object* v_a_888_; lean_object* v___x_889_; 
v_a_888_ = lean_ctor_get(v_val_886_, 0);
lean_inc(v_a_888_);
lean_dec_ref_known(v_val_886_, 1);
v___x_889_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_876_, v___y_877_, v___x_878_, v___x_879_, v_src_880_, v___x_881_, v___y_885_, v_a_888_);
return v___x_889_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___boxed(lean_object* v_i_955_, lean_object* v___y_956_, lean_object* v___x_957_, lean_object* v___x_958_, lean_object* v_src_959_, lean_object* v___x_960_, lean_object* v_a_961_, lean_object* v_b_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_955_, v___y_956_, v___x_957_, v___x_958_, v_src_959_, v___x_960_, v_a_961_, v_b_962_);
lean_dec(v___x_958_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(lean_object* v_i_967_, lean_object* v_src_968_){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___y_975_; lean_object* v___x_979_; 
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_string_utf8_byte_size(v_src_968_);
lean_inc_ref_n(v_src_968_, 3);
v___x_971_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_971_, 0, v_src_968_);
lean_ctor_set(v___x_971_, 1, v___x_969_);
lean_ctor_set(v___x_971_, 2, v___x_970_);
v___x_972_ = lean_box(0);
v___x_973_ = l_String_lines(v_src_968_);
lean_inc(v___x_973_);
lean_inc_ref(v___x_971_);
v___x_979_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_971_, v___x_970_, v_src_968_, v___x_970_, v___x_973_, v___x_972_);
if (!lean_is_scalar(v___x_979_))
{
lean_object* v_val_980_; 
v_val_980_ = lean_ctor_get(v___x_979_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v___x_979_, 1);
v___y_975_ = v_val_980_;
goto v___jp_974_;
}
else
{
v___y_975_ = v___x_969_;
goto v___jp_974_;
}
v___jp_974_:
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v_fst_978_; 
v___x_976_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented___closed__0));
v___x_977_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_967_, v___y_975_, v___x_971_, v___x_970_, v_src_968_, v___x_970_, v___x_973_, v___x_976_);
v_fst_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_fst_978_);
lean_dec_ref(v___x_977_);
return v_fst_978_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0(lean_object* v_i_981_, lean_object* v___y_982_, lean_object* v___x_983_, lean_object* v___x_984_, lean_object* v_src_985_, lean_object* v___x_986_, lean_object* v_inst_987_, lean_object* v_R_988_, lean_object* v_a_989_, lean_object* v_b_990_, lean_object* v_c_991_){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_981_, v___y_982_, v___x_983_, v___x_984_, v_src_985_, v___x_986_, v_a_989_, v_b_990_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___boxed(lean_object* v_i_993_, lean_object* v___y_994_, lean_object* v___x_995_, lean_object* v___x_996_, lean_object* v_src_997_, lean_object* v___x_998_, lean_object* v_inst_999_, lean_object* v_R_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_, lean_object* v_c_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0(v_i_993_, v___y_994_, v___x_995_, v___x_996_, v_src_997_, v___x_998_, v_inst_999_, v_R_1000_, v_a_1001_, v_b_1002_, v_c_1003_);
lean_dec(v___x_996_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1(lean_object* v___x_1005_, lean_object* v___x_1006_, lean_object* v_src_1007_, lean_object* v___x_1008_, lean_object* v_inst_1009_, lean_object* v_R_1010_, lean_object* v_a_1011_, lean_object* v_b_1012_, lean_object* v_c_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_1005_, v___x_1006_, v_src_1007_, v___x_1008_, v_a_1011_, v_b_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___boxed(lean_object* v___x_1015_, lean_object* v___x_1016_, lean_object* v_src_1017_, lean_object* v___x_1018_, lean_object* v_inst_1019_, lean_object* v_R_1020_, lean_object* v_a_1021_, lean_object* v_b_1022_, lean_object* v_c_1023_){
_start:
{
lean_object* v_res_1024_; 
v_res_1024_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1(v___x_1015_, v___x_1016_, v_src_1017_, v___x_1018_, v_inst_1019_, v_R_1020_, v_a_1021_, v_b_1022_, v_c_1023_);
lean_dec(v___x_1016_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0(lean_object* v_i_1025_, lean_object* v___y_1026_, lean_object* v___x_1027_, lean_object* v___x_1028_, lean_object* v_src_1029_, lean_object* v___x_1030_, lean_object* v_inst_1031_, lean_object* v_R_1032_, lean_object* v_a_1033_, lean_object* v_b_1034_, lean_object* v_c_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_1025_, v___y_1026_, v___x_1027_, v___x_1028_, v_src_1029_, v___x_1030_, v_a_1033_, v_b_1034_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___boxed(lean_object* v_i_1037_, lean_object* v___y_1038_, lean_object* v___x_1039_, lean_object* v___x_1040_, lean_object* v_src_1041_, lean_object* v___x_1042_, lean_object* v_inst_1043_, lean_object* v_R_1044_, lean_object* v_a_1045_, lean_object* v_b_1046_, lean_object* v_c_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0(v_i_1037_, v___y_1038_, v___x_1039_, v___x_1040_, v_src_1041_, v___x_1042_, v_inst_1043_, v_R_1044_, v_a_1045_, v_b_1046_, v_c_1047_);
lean_dec(v___x_1040_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2(lean_object* v___x_1049_, lean_object* v___x_1050_, lean_object* v_src_1051_, lean_object* v___x_1052_, lean_object* v_inst_1053_, lean_object* v_R_1054_, lean_object* v_a_1055_, lean_object* v_b_1056_, lean_object* v_c_1057_){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_1049_, v___x_1050_, v_src_1051_, v___x_1052_, v_a_1055_, v_b_1056_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___boxed(lean_object* v___x_1059_, lean_object* v___x_1060_, lean_object* v_src_1061_, lean_object* v___x_1062_, lean_object* v_inst_1063_, lean_object* v_R_1064_, lean_object* v_a_1065_, lean_object* v_b_1066_, lean_object* v_c_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2(v___x_1059_, v___x_1060_, v_src_1061_, v___x_1062_, v_inst_1063_, v_R_1064_, v_a_1065_, v_b_1066_, v_c_1067_);
lean_dec(v___x_1060_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(lean_object* v_x_1069_, lean_object* v_x_1070_){
_start:
{
lean_object* v_zero_1071_; uint8_t v_isZero_1072_; 
v_zero_1071_ = lean_unsigned_to_nat(0u);
v_isZero_1072_ = lean_nat_dec_eq(v_x_1069_, v_zero_1071_);
if (v_isZero_1072_ == 1)
{
lean_dec(v_x_1069_);
return v_x_1070_;
}
else
{
uint32_t v___x_1073_; lean_object* v_one_1074_; lean_object* v_n_1075_; lean_object* v___x_1076_; 
v___x_1073_ = 96;
v_one_1074_ = lean_unsigned_to_nat(1u);
v_n_1075_ = lean_nat_sub(v_x_1069_, v_one_1074_);
lean_dec(v_x_1069_);
v___x_1076_ = lean_string_push(v_x_1070_, v___x_1073_);
v_x_1069_ = v_n_1075_;
v_x_1070_ = v___x_1076_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(lean_object* v_value_1079_){
_start:
{
lean_object* v___y_1081_; lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1103_; 
v___x_1095_ = lean_string_utf8_byte_size(v_value_1079_);
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1103_ = lean_nat_dec_eq(v___x_1095_, v___x_1096_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = lean_unsigned_to_nat(1u);
v___x_1105_ = lean_nat_dec_le(v___x_1104_, v___x_1095_);
if (v___x_1105_ == 0)
{
goto v___jp_1097_;
}
else
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0));
v___x_1107_ = lean_string_memcmp(v_value_1079_, v___x_1106_, v___x_1096_, v___x_1096_, v___x_1104_);
if (v___x_1107_ == 0)
{
goto v___jp_1097_;
}
else
{
goto v___jp_1089_;
}
}
}
else
{
lean_object* v___x_1108_; 
lean_dec_ref(v_value_1079_);
v___x_1108_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___y_1081_ = v___x_1108_;
goto v___jp_1080_;
}
v___jp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v_delim_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1082_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_1083_ = l_Lean_Doc_longestBacktickRun(v___y_1081_);
v___x_1084_ = lean_unsigned_to_nat(1u);
v___x_1085_ = lean_nat_add(v___x_1083_, v___x_1084_);
lean_dec(v___x_1083_);
v_delim_1086_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(v___x_1085_, v___x_1082_);
lean_inc_ref(v_delim_1086_);
v___x_1087_ = lean_string_append(v_delim_1086_, v___y_1081_);
lean_dec_ref(v___y_1081_);
v___x_1088_ = lean_string_append(v___x_1087_, v_delim_1086_);
lean_dec_ref(v_delim_1086_);
return v___x_1088_;
}
v___jp_1089_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1090_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_1091_ = lean_string_append(v___x_1090_, v_value_1079_);
lean_dec_ref(v_value_1079_);
v___x_1092_ = lean_string_append(v___x_1091_, v___x_1090_);
v___y_1081_ = v___x_1092_;
goto v___jp_1080_;
}
v___jp_1093_:
{
uint8_t v___x_1094_; 
lean_inc_ref(v_value_1079_);
v___x_1094_ = l_Lean_Doc_versoCodeBoundarySpaces(v_value_1079_);
if (v___x_1094_ == 0)
{
v___y_1081_ = v_value_1079_;
goto v___jp_1080_;
}
else
{
goto v___jp_1089_;
}
}
v___jp_1097_:
{
lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = lean_unsigned_to_nat(1u);
v___x_1099_ = lean_nat_dec_le(v___x_1098_, v___x_1095_);
if (v___x_1099_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; uint8_t v___x_1102_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0));
v___x_1101_ = lean_nat_sub(v___x_1095_, v___x_1098_);
v___x_1102_ = lean_string_memcmp(v_value_1079_, v___x_1100_, v___x_1101_, v___x_1096_, v___x_1098_);
lean_dec(v___x_1101_);
if (v___x_1102_ == 0)
{
goto v___jp_1093_;
}
else
{
goto v___jp_1089_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(uint32_t v_char_1109_, lean_object* v_as_1110_, size_t v_i_1111_, size_t v_stop_1112_, lean_object* v_b_1113_){
_start:
{
lean_object* v___y_1115_; uint8_t v___x_1119_; 
v___x_1119_ = lean_usize_dec_eq(v_i_1111_, v_stop_1112_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = lean_array_uget_borrowed(v_as_1110_, v_i_1111_);
lean_inc(v___x_1120_);
v___x_1121_ = l_Lean_Doc_InlineView_of(v___x_1120_);
if (lean_obj_tag(v___x_1121_) == 1)
{
lean_object* v_val_1122_; 
v_val_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_val_1122_);
lean_dec_ref_known(v___x_1121_, 1);
switch(lean_obj_tag(v_val_1122_))
{
case 1:
{
lean_object* v_view_1123_; lean_object* v___y_1125_; uint32_t v___x_1130_; uint8_t v___x_1131_; 
v_view_1123_ = lean_ctor_get(v_val_1122_, 0);
lean_inc_ref(v_view_1123_);
lean_dec_ref_known(v_val_1122_, 1);
v___x_1130_ = 95;
v___x_1131_ = lean_uint32_dec_eq(v_char_1109_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_unsigned_to_nat(0u);
v___y_1125_ = v___x_1132_;
goto v___jp_1124_;
}
else
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_unsigned_to_nat(1u);
v___y_1125_ = v___x_1133_;
goto v___jp_1124_;
}
v___jp_1124_:
{
lean_object* v_content_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v_content_1126_ = lean_ctor_get(v_view_1123_, 2);
lean_inc_ref(v_content_1126_);
lean_dec_ref(v_view_1123_);
v___x_1127_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1109_, v_content_1126_);
lean_dec_ref(v_content_1126_);
v___x_1128_ = lean_nat_add(v___y_1125_, v___x_1127_);
lean_dec(v___x_1127_);
v___x_1129_ = lean_nat_dec_le(v_b_1113_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_dec(v___x_1128_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
else
{
lean_dec(v_b_1113_);
v___y_1115_ = v___x_1128_;
goto v___jp_1114_;
}
}
}
case 2:
{
lean_object* v_view_1134_; lean_object* v___y_1136_; uint32_t v___x_1141_; uint8_t v___x_1142_; 
v_view_1134_ = lean_ctor_get(v_val_1122_, 0);
lean_inc_ref(v_view_1134_);
lean_dec_ref_known(v_val_1122_, 1);
v___x_1141_ = 42;
v___x_1142_ = lean_uint32_dec_eq(v_char_1109_, v___x_1141_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_unsigned_to_nat(0u);
v___y_1136_ = v___x_1143_;
goto v___jp_1135_;
}
else
{
lean_object* v___x_1144_; 
v___x_1144_ = lean_unsigned_to_nat(1u);
v___y_1136_ = v___x_1144_;
goto v___jp_1135_;
}
v___jp_1135_:
{
lean_object* v_content_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; 
v_content_1137_ = lean_ctor_get(v_view_1134_, 2);
lean_inc_ref(v_content_1137_);
lean_dec_ref(v_view_1134_);
v___x_1138_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1109_, v_content_1137_);
lean_dec_ref(v_content_1137_);
v___x_1139_ = lean_nat_add(v___y_1136_, v___x_1138_);
lean_dec(v___x_1138_);
v___x_1140_ = lean_nat_dec_le(v_b_1113_, v___x_1139_);
if (v___x_1140_ == 0)
{
lean_dec(v___x_1139_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
else
{
lean_dec(v_b_1113_);
v___y_1115_ = v___x_1139_;
goto v___jp_1114_;
}
}
}
case 5:
{
lean_object* v_view_1145_; lean_object* v_content_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v_view_1145_ = lean_ctor_get(v_val_1122_, 0);
lean_inc_ref(v_view_1145_);
lean_dec_ref_known(v_val_1122_, 1);
v_content_1146_ = lean_ctor_get(v_view_1145_, 2);
lean_inc_ref(v_content_1146_);
lean_dec_ref(v_view_1145_);
v___x_1147_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1109_, v_content_1146_);
lean_dec_ref(v_content_1146_);
v___x_1148_ = lean_nat_dec_le(v_b_1113_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_dec(v___x_1147_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
else
{
lean_dec(v_b_1113_);
v___y_1115_ = v___x_1147_;
goto v___jp_1114_;
}
}
case 9:
{
lean_object* v_view_1149_; lean_object* v_content_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v_view_1149_ = lean_ctor_get(v_val_1122_, 0);
lean_inc_ref(v_view_1149_);
lean_dec_ref_known(v_val_1122_, 1);
v_content_1150_ = lean_ctor_get(v_view_1149_, 6);
lean_inc_ref(v_content_1150_);
lean_dec_ref(v_view_1149_);
v___x_1151_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1109_, v_content_1150_);
lean_dec_ref(v_content_1150_);
v___x_1152_ = lean_nat_dec_le(v_b_1113_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_dec(v___x_1151_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
else
{
lean_dec(v_b_1113_);
v___y_1115_ = v___x_1151_;
goto v___jp_1114_;
}
}
default: 
{
lean_dec(v_val_1122_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
}
}
else
{
lean_dec(v___x_1121_);
v___y_1115_ = v_b_1113_;
goto v___jp_1114_;
}
}
else
{
return v_b_1113_;
}
v___jp_1114_:
{
size_t v___x_1116_; size_t v___x_1117_; 
v___x_1116_ = ((size_t)1ULL);
v___x_1117_ = lean_usize_add(v_i_1111_, v___x_1116_);
v_i_1111_ = v___x_1117_;
v_b_1113_ = v___y_1115_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(uint32_t v_char_1153_, lean_object* v_inls_1154_){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; 
v___x_1155_ = lean_unsigned_to_nat(0u);
v___x_1156_ = lean_array_get_size(v_inls_1154_);
v___x_1157_ = lean_nat_dec_lt(v___x_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
return v___x_1155_;
}
else
{
size_t v___x_1158_; size_t v___x_1159_; lean_object* v___x_1160_; 
v___x_1158_ = ((size_t)0ULL);
v___x_1159_ = lean_usize_of_nat(v___x_1156_);
v___x_1160_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(v_char_1153_, v_inls_1154_, v___x_1158_, v___x_1159_, v___x_1155_);
return v___x_1160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth___boxed(lean_object* v_char_1161_, lean_object* v_inls_1162_){
_start:
{
uint32_t v_char_boxed_1163_; lean_object* v_res_1164_; 
v_char_boxed_1163_ = lean_unbox_uint32(v_char_1161_);
lean_dec(v_char_1161_);
v_res_1164_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_boxed_1163_, v_inls_1162_);
lean_dec_ref(v_inls_1162_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0___boxed(lean_object* v_char_1165_, lean_object* v_as_1166_, lean_object* v_i_1167_, lean_object* v_stop_1168_, lean_object* v_b_1169_){
_start:
{
uint32_t v_char_boxed_1170_; size_t v_i_boxed_1171_; size_t v_stop_boxed_1172_; lean_object* v_res_1173_; 
v_char_boxed_1170_ = lean_unbox_uint32(v_char_1165_);
lean_dec(v_char_1165_);
v_i_boxed_1171_ = lean_unbox_usize(v_i_1167_);
lean_dec(v_i_1167_);
v_stop_boxed_1172_ = lean_unbox_usize(v_stop_1168_);
lean_dec(v_stop_1168_);
v_res_1173_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(v_char_boxed_1170_, v_as_1166_, v_i_boxed_1171_, v_stop_boxed_1172_, v_b_1169_);
lean_dec_ref(v_as_1166_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(uint32_t v_char_1174_, lean_object* v_inls_1175_){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1176_ = lean_unsigned_to_nat(1u);
v___x_1177_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1174_, v_inls_1175_);
v___x_1178_ = lean_nat_add(v___x_1176_, v___x_1177_);
lean_dec(v___x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun___boxed(lean_object* v_char_1179_, lean_object* v_inls_1180_){
_start:
{
uint32_t v_char_boxed_1181_; lean_object* v_res_1182_; 
v_char_boxed_1181_ = lean_unbox_uint32(v_char_1179_);
lean_dec(v_char_1179_);
v_res_1182_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(v_char_boxed_1181_, v_inls_1180_);
lean_dec_ref(v_inls_1180_);
return v_res_1182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(lean_object* v_as_1183_, size_t v_i_1184_, size_t v_stop_1185_, lean_object* v_b_1186_){
_start:
{
lean_object* v___y_1188_; uint8_t v___x_1192_; 
v___x_1192_ = lean_usize_dec_eq(v_i_1184_, v_stop_1185_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v_contents_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v___x_1193_ = lean_array_uget_borrowed(v_as_1183_, v_i_1184_);
v_contents_1194_ = lean_ctor_get(v___x_1193_, 2);
v___x_1195_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_contents_1194_);
v___x_1196_ = lean_nat_dec_le(v_b_1186_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_dec(v___x_1195_);
v___y_1188_ = v_b_1186_;
goto v___jp_1187_;
}
else
{
lean_dec(v_b_1186_);
v___y_1188_ = v___x_1195_;
goto v___jp_1187_;
}
}
else
{
return v_b_1186_;
}
v___jp_1187_:
{
size_t v___x_1189_; size_t v___x_1190_; 
v___x_1189_ = ((size_t)1ULL);
v___x_1190_ = lean_usize_add(v_i_1184_, v___x_1189_);
v_i_1184_ = v___x_1190_;
v_b_1186_ = v___y_1188_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(lean_object* v_as_1197_, size_t v_i_1198_, size_t v_stop_1199_, lean_object* v_b_1200_){
_start:
{
lean_object* v___y_1202_; uint8_t v___x_1206_; 
v___x_1206_ = lean_usize_dec_eq(v_i_1198_, v_stop_1199_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; lean_object* v_contents_1208_; lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1207_ = lean_array_uget_borrowed(v_as_1197_, v_i_1198_);
v_contents_1208_ = lean_ctor_get(v___x_1207_, 2);
v___x_1209_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_contents_1208_);
v___x_1210_ = lean_nat_dec_le(v_b_1200_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_dec(v___x_1209_);
v___y_1202_ = v_b_1200_;
goto v___jp_1201_;
}
else
{
lean_dec(v_b_1200_);
v___y_1202_ = v___x_1209_;
goto v___jp_1201_;
}
}
else
{
return v_b_1200_;
}
v___jp_1201_:
{
size_t v___x_1203_; size_t v___x_1204_; 
v___x_1203_ = ((size_t)1ULL);
v___x_1204_ = lean_usize_add(v_i_1198_, v___x_1203_);
v_i_1198_ = v___x_1204_;
v_b_1200_ = v___y_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(lean_object* v_as_1211_, size_t v_i_1212_, size_t v_stop_1213_, lean_object* v_b_1214_){
_start:
{
lean_object* v___y_1216_; uint8_t v___x_1220_; 
v___x_1220_ = lean_usize_dec_eq(v_i_1212_, v_stop_1213_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; lean_object* v_desc_1222_; lean_object* v___x_1223_; uint8_t v___x_1224_; 
v___x_1221_ = lean_array_uget_borrowed(v_as_1211_, v_i_1212_);
v_desc_1222_ = lean_ctor_get(v___x_1221_, 3);
v___x_1223_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_desc_1222_);
v___x_1224_ = lean_nat_dec_le(v_b_1214_, v___x_1223_);
if (v___x_1224_ == 0)
{
lean_dec(v___x_1223_);
v___y_1216_ = v_b_1214_;
goto v___jp_1215_;
}
else
{
lean_dec(v_b_1214_);
v___y_1216_ = v___x_1223_;
goto v___jp_1215_;
}
}
else
{
return v_b_1214_;
}
v___jp_1215_:
{
size_t v___x_1217_; size_t v___x_1218_; 
v___x_1217_ = ((size_t)1ULL);
v___x_1218_ = lean_usize_add(v_i_1212_, v___x_1217_);
v_i_1212_ = v___x_1218_;
v_b_1214_ = v___y_1216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(lean_object* v_as_1225_, size_t v_i_1226_, size_t v_stop_1227_, lean_object* v_b_1228_){
_start:
{
lean_object* v___y_1230_; lean_object* v___y_1235_; uint8_t v___x_1239_; 
v___x_1239_ = lean_usize_dec_eq(v_i_1226_, v_stop_1227_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1240_ = lean_array_uget_borrowed(v_as_1225_, v_i_1226_);
lean_inc(v___x_1240_);
v___x_1241_ = l_Lean_Doc_BlockView_of(v___x_1240_);
if (lean_obj_tag(v___x_1241_) == 1)
{
lean_object* v_val_1242_; 
v_val_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_val_1242_);
lean_dec_ref_known(v___x_1241_, 1);
switch(lean_obj_tag(v_val_1242_))
{
case 6:
{
lean_object* v_view_1243_; lean_object* v_content_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; uint8_t v___x_1247_; 
v_view_1243_ = lean_ctor_get(v_val_1242_, 0);
lean_inc_ref(v_view_1243_);
lean_dec_ref_known(v_val_1242_, 1);
v_content_1244_ = lean_ctor_get(v_view_1243_, 4);
lean_inc_ref(v_content_1244_);
lean_dec_ref(v_view_1243_);
v___x_1245_ = lean_unsigned_to_nat(3u);
v___x_1246_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_content_1244_);
lean_dec_ref(v_content_1244_);
v___x_1247_ = lean_nat_dec_le(v___x_1245_, v___x_1246_);
if (v___x_1247_ == 0)
{
lean_dec(v___x_1246_);
v___y_1235_ = v___x_1245_;
goto v___jp_1234_;
}
else
{
v___y_1235_ = v___x_1246_;
goto v___jp_1234_;
}
}
case 4:
{
lean_object* v_view_1248_; lean_object* v_content_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
v_view_1248_ = lean_ctor_get(v_val_1242_, 0);
lean_inc_ref(v_view_1248_);
lean_dec_ref_known(v_val_1242_, 1);
v_content_1249_ = lean_ctor_get(v_view_1248_, 2);
lean_inc_ref(v_content_1249_);
lean_dec_ref(v_view_1248_);
v___x_1250_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_content_1249_);
lean_dec_ref(v_content_1249_);
v___x_1251_ = lean_nat_dec_le(v_b_1228_, v___x_1250_);
if (v___x_1251_ == 0)
{
lean_dec(v___x_1250_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
else
{
lean_dec(v_b_1228_);
v___y_1230_ = v___x_1250_;
goto v___jp_1229_;
}
}
case 1:
{
lean_object* v_view_1252_; lean_object* v_items_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v_view_1252_ = lean_ctor_get(v_val_1242_, 0);
lean_inc_ref(v_view_1252_);
lean_dec_ref_known(v_val_1242_, 1);
v_items_1253_ = lean_ctor_get(v_view_1252_, 1);
lean_inc_ref(v_items_1253_);
lean_dec_ref(v_view_1252_);
v___x_1254_ = lean_unsigned_to_nat(0u);
v___x_1255_ = lean_array_get_size(v_items_1253_);
v___x_1256_ = lean_nat_dec_lt(v___x_1254_, v___x_1255_);
if (v___x_1256_ == 0)
{
lean_dec_ref(v_items_1253_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
else
{
size_t v___x_1257_; size_t v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = ((size_t)0ULL);
v___x_1258_ = lean_usize_of_nat(v___x_1255_);
v___x_1259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(v_items_1253_, v___x_1257_, v___x_1258_, v_b_1228_);
lean_dec_ref(v_items_1253_);
v___y_1230_ = v___x_1259_;
goto v___jp_1229_;
}
}
case 2:
{
lean_object* v_view_1260_; lean_object* v_items_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
v_view_1260_ = lean_ctor_get(v_val_1242_, 0);
lean_inc_ref(v_view_1260_);
lean_dec_ref_known(v_val_1242_, 1);
v_items_1261_ = lean_ctor_get(v_view_1260_, 2);
lean_inc_ref(v_items_1261_);
lean_dec_ref(v_view_1260_);
v___x_1262_ = lean_unsigned_to_nat(0u);
v___x_1263_ = lean_array_get_size(v_items_1261_);
v___x_1264_ = lean_nat_dec_lt(v___x_1262_, v___x_1263_);
if (v___x_1264_ == 0)
{
lean_dec_ref(v_items_1261_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
else
{
size_t v___x_1265_; size_t v___x_1266_; lean_object* v___x_1267_; 
v___x_1265_ = ((size_t)0ULL);
v___x_1266_ = lean_usize_of_nat(v___x_1263_);
v___x_1267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(v_items_1261_, v___x_1265_, v___x_1266_, v_b_1228_);
lean_dec_ref(v_items_1261_);
v___y_1230_ = v___x_1267_;
goto v___jp_1229_;
}
}
case 3:
{
lean_object* v_view_1268_; lean_object* v_items_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v_view_1268_ = lean_ctor_get(v_val_1242_, 0);
lean_inc_ref(v_view_1268_);
lean_dec_ref_known(v_val_1242_, 1);
v_items_1269_ = lean_ctor_get(v_view_1268_, 1);
lean_inc_ref(v_items_1269_);
lean_dec_ref(v_view_1268_);
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = lean_array_get_size(v_items_1269_);
v___x_1272_ = lean_nat_dec_lt(v___x_1270_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_dec_ref(v_items_1269_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
else
{
size_t v___x_1273_; size_t v___x_1274_; lean_object* v___x_1275_; 
v___x_1273_ = ((size_t)0ULL);
v___x_1274_ = lean_usize_of_nat(v___x_1271_);
v___x_1275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(v_items_1269_, v___x_1273_, v___x_1274_, v_b_1228_);
lean_dec_ref(v_items_1269_);
v___y_1230_ = v___x_1275_;
goto v___jp_1229_;
}
}
default: 
{
lean_dec(v_val_1242_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
}
}
else
{
lean_dec(v___x_1241_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
}
else
{
return v_b_1228_;
}
v___jp_1229_:
{
size_t v___x_1231_; size_t v___x_1232_; 
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_add(v_i_1226_, v___x_1231_);
v_i_1226_ = v___x_1232_;
v_b_1228_ = v___y_1230_;
goto _start;
}
v___jp_1234_:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; 
v___x_1236_ = lean_unsigned_to_nat(1u);
v___x_1237_ = lean_nat_add(v___y_1235_, v___x_1236_);
lean_dec(v___y_1235_);
v___x_1238_ = lean_nat_dec_le(v_b_1228_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_dec(v___x_1237_);
v___y_1230_ = v_b_1228_;
goto v___jp_1229_;
}
else
{
lean_dec(v_b_1228_);
v___y_1230_ = v___x_1237_;
goto v___jp_1229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(lean_object* v_blks_1276_){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; uint8_t v___x_1279_; 
v___x_1277_ = lean_unsigned_to_nat(0u);
v___x_1278_ = lean_array_get_size(v_blks_1276_);
v___x_1279_ = lean_nat_dec_lt(v___x_1277_, v___x_1278_);
if (v___x_1279_ == 0)
{
return v___x_1277_;
}
else
{
size_t v___x_1280_; size_t v___x_1281_; lean_object* v___x_1282_; 
v___x_1280_ = ((size_t)0ULL);
v___x_1281_ = lean_usize_of_nat(v___x_1278_);
v___x_1282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(v_blks_1276_, v___x_1280_, v___x_1281_, v___x_1277_);
return v___x_1282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest___boxed(lean_object* v_blks_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_blks_1283_);
lean_dec_ref(v_blks_1283_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0___boxed(lean_object* v_as_1285_, lean_object* v_i_1286_, lean_object* v_stop_1287_, lean_object* v_b_1288_){
_start:
{
size_t v_i_boxed_1289_; size_t v_stop_boxed_1290_; lean_object* v_res_1291_; 
v_i_boxed_1289_ = lean_unbox_usize(v_i_1286_);
lean_dec(v_i_1286_);
v_stop_boxed_1290_ = lean_unbox_usize(v_stop_1287_);
lean_dec(v_stop_1287_);
v_res_1291_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(v_as_1285_, v_i_boxed_1289_, v_stop_boxed_1290_, v_b_1288_);
lean_dec_ref(v_as_1285_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1___boxed(lean_object* v_as_1292_, lean_object* v_i_1293_, lean_object* v_stop_1294_, lean_object* v_b_1295_){
_start:
{
size_t v_i_boxed_1296_; size_t v_stop_boxed_1297_; lean_object* v_res_1298_; 
v_i_boxed_1296_ = lean_unbox_usize(v_i_1293_);
lean_dec(v_i_1293_);
v_stop_boxed_1297_ = lean_unbox_usize(v_stop_1294_);
lean_dec(v_stop_1294_);
v_res_1298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(v_as_1292_, v_i_boxed_1296_, v_stop_boxed_1297_, v_b_1295_);
lean_dec_ref(v_as_1292_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2___boxed(lean_object* v_as_1299_, lean_object* v_i_1300_, lean_object* v_stop_1301_, lean_object* v_b_1302_){
_start:
{
size_t v_i_boxed_1303_; size_t v_stop_boxed_1304_; lean_object* v_res_1305_; 
v_i_boxed_1303_ = lean_unbox_usize(v_i_1300_);
lean_dec(v_i_1300_);
v_stop_boxed_1304_ = lean_unbox_usize(v_stop_1301_);
lean_dec(v_stop_1301_);
v_res_1305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(v_as_1299_, v_i_boxed_1303_, v_stop_boxed_1304_, v_b_1302_);
lean_dec_ref(v_as_1299_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3___boxed(lean_object* v_as_1306_, lean_object* v_i_1307_, lean_object* v_stop_1308_, lean_object* v_b_1309_){
_start:
{
size_t v_i_boxed_1310_; size_t v_stop_boxed_1311_; lean_object* v_res_1312_; 
v_i_boxed_1310_ = lean_unbox_usize(v_i_1307_);
lean_dec(v_i_1307_);
v_stop_boxed_1311_ = lean_unbox_usize(v_stop_1308_);
lean_dec(v_stop_1308_);
v_res_1312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(v_as_1306_, v_i_boxed_1310_, v_stop_boxed_1311_, v_b_1309_);
lean_dec_ref(v_as_1306_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(lean_object* v_blks_1313_){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1314_ = lean_unsigned_to_nat(3u);
v___x_1315_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_blks_1313_);
v___x_1316_ = lean_nat_dec_le(v___x_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_dec(v___x_1315_);
return v___x_1314_;
}
else
{
return v___x_1315_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun___boxed(lean_object* v_blks_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(v_blks_1317_);
lean_dec_ref(v_blks_1317_);
return v_res_1318_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(lean_object* v_inl_1319_){
_start:
{
lean_object* v___x_1320_; 
lean_inc(v_inl_1319_);
v___x_1320_ = l_Lean_Doc_LinebreakView_of(v_inl_1319_);
if (lean_obj_tag(v___x_1320_) == 1)
{
uint8_t v___x_1321_; 
lean_dec_ref_known(v___x_1320_, 1);
lean_dec(v_inl_1319_);
v___x_1321_ = 1;
return v___x_1321_;
}
else
{
lean_object* v___x_1322_; 
lean_dec(v___x_1320_);
v___x_1322_ = l_Lean_Doc_TextView_of(v_inl_1319_);
if (lean_obj_tag(v___x_1322_) == 1)
{
lean_object* v_val_1323_; uint8_t v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v_decide_1331_; 
v_val_1323_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_val_1323_);
lean_dec_ref_known(v___x_1322_, 1);
v___x_1324_ = 1;
v___x_1325_ = l_Lean_Doc_TextView_getVersoText(v_val_1323_);
lean_dec(v_val_1323_);
v___x_1326_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v___x_1324_, v___x_1325_);
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = lean_string_utf8_byte_size(v___x_1326_);
v___x_1329_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1326_);
lean_ctor_set(v___x_1329_, 1, v___x_1327_);
lean_ctor_set(v___x_1329_, 2, v___x_1328_);
v___x_1330_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v___x_1329_, v___x_1327_);
lean_dec_ref_known(v___x_1329_, 3);
v_decide_1331_ = lean_nat_dec_eq(v___x_1330_, v___x_1328_);
lean_dec(v___x_1330_);
return v_decide_1331_;
}
else
{
uint8_t v___x_1332_; 
lean_dec(v___x_1322_);
v___x_1332_ = 0;
return v___x_1332_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank___boxed(lean_object* v_inl_1333_){
_start:
{
uint8_t v_res_1334_; lean_object* v_r_1335_; 
v_res_1334_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(v_inl_1333_);
v_r_1335_ = lean_box(v_res_1334_);
return v_r_1335_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(lean_object* v_stx_1336_){
_start:
{
lean_object* v___x_1337_; 
v___x_1337_ = l_Lean_Doc_BlockView_of(v_stx_1336_);
if (lean_obj_tag(v___x_1337_) == 1)
{
lean_object* v_val_1338_; 
v_val_1338_ = lean_ctor_get(v___x_1337_, 0);
lean_inc(v_val_1338_);
lean_dec_ref_known(v___x_1337_, 1);
switch(lean_obj_tag(v_val_1338_))
{
case 8:
{
uint8_t v___x_1339_; 
lean_dec_ref_known(v_val_1338_, 1);
v___x_1339_ = 1;
return v___x_1339_;
}
case 9:
{
uint8_t v___x_1340_; 
lean_dec_ref_known(v_val_1338_, 1);
v___x_1340_ = 1;
return v___x_1340_;
}
case 10:
{
uint8_t v___x_1341_; 
lean_dec_ref_known(v_val_1338_, 1);
v___x_1341_ = 1;
return v___x_1341_;
}
case 11:
{
uint8_t v___x_1342_; 
lean_dec_ref_known(v_val_1338_, 1);
v___x_1342_ = 1;
return v___x_1342_;
}
default: 
{
uint8_t v___x_1343_; 
lean_dec(v_val_1338_);
v___x_1343_ = 0;
return v___x_1343_;
}
}
}
else
{
uint8_t v___x_1344_; 
lean_dec(v___x_1337_);
v___x_1344_ = 0;
return v___x_1344_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart___boxed(lean_object* v_stx_1345_){
_start:
{
uint8_t v_res_1346_; lean_object* v_r_1347_; 
v_res_1346_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(v_stx_1345_);
v_r_1347_ = lean_box(v_res_1346_);
return v_r_1347_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(lean_object* v_inl_1348_){
_start:
{
lean_object* v___x_1349_; 
lean_inc(v_inl_1348_);
v___x_1349_ = l_Lean_Doc_LinebreakView_of(v_inl_1348_);
if (lean_obj_tag(v___x_1349_) == 1)
{
uint8_t v___x_1350_; 
lean_dec_ref_known(v___x_1349_, 1);
lean_dec(v_inl_1348_);
v___x_1350_ = 1;
return v___x_1350_;
}
else
{
lean_object* v___x_1351_; 
lean_dec(v___x_1349_);
v___x_1351_ = l_Lean_Doc_TextView_of(v_inl_1348_);
if (lean_obj_tag(v___x_1351_) == 1)
{
lean_object* v_val_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; uint8_t v_decide_1358_; 
v_val_1352_ = lean_ctor_get(v___x_1351_, 0);
lean_inc(v_val_1352_);
lean_dec_ref_known(v___x_1351_, 1);
v___x_1353_ = l_Lean_Doc_TextView_getVersoTextSource(v_val_1352_);
lean_dec(v_val_1352_);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_string_utf8_byte_size(v___x_1353_);
v___x_1356_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1353_);
lean_ctor_set(v___x_1356_, 1, v___x_1354_);
lean_ctor_set(v___x_1356_, 2, v___x_1355_);
v___x_1357_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v___x_1356_, v___x_1354_);
lean_dec_ref_known(v___x_1356_, 3);
v_decide_1358_ = lean_nat_dec_eq(v___x_1357_, v___x_1355_);
lean_dec(v___x_1357_);
return v_decide_1358_;
}
else
{
uint8_t v___x_1359_; 
lean_dec(v___x_1351_);
v___x_1359_ = 0;
return v___x_1359_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline___boxed(lean_object* v_inl_1360_){
_start:
{
uint8_t v_res_1361_; lean_object* v_r_1362_; 
v_res_1361_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v_inl_1360_);
v_r_1362_ = lean_box(v_res_1361_);
return v_r_1362_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(lean_object* v_as_1363_, size_t v_i_1364_, size_t v_stop_1365_){
_start:
{
uint8_t v___x_1366_; 
v___x_1366_ = lean_usize_dec_eq(v_i_1364_, v_stop_1365_);
if (v___x_1366_ == 0)
{
lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1367_ = lean_array_uget_borrowed(v_as_1363_, v_i_1364_);
lean_inc(v___x_1367_);
v___x_1368_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v___x_1367_);
if (v___x_1368_ == 0)
{
uint8_t v___x_1369_; 
v___x_1369_ = 1;
return v___x_1369_;
}
else
{
size_t v___x_1370_; size_t v___x_1371_; 
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1364_, v___x_1370_);
v_i_1364_ = v___x_1371_;
goto _start;
}
}
else
{
uint8_t v___x_1373_; 
v___x_1373_ = 0;
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0___boxed(lean_object* v_as_1374_, lean_object* v_i_1375_, lean_object* v_stop_1376_){
_start:
{
size_t v_i_boxed_1377_; size_t v_stop_boxed_1378_; uint8_t v_res_1379_; lean_object* v_r_1380_; 
v_i_boxed_1377_ = lean_unbox_usize(v_i_1375_);
lean_dec(v_i_1375_);
v_stop_boxed_1378_ = lean_unbox_usize(v_stop_1376_);
lean_dec(v_stop_1376_);
v_res_1379_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(v_as_1374_, v_i_boxed_1377_, v_stop_boxed_1378_);
lean_dec_ref(v_as_1374_);
v_r_1380_ = lean_box(v_res_1379_);
return v_r_1380_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(lean_object* v_stx_1381_){
_start:
{
lean_object* v___x_1382_; 
v___x_1382_ = l_Lean_Doc_ParaView_of(v_stx_1381_);
if (lean_obj_tag(v___x_1382_) == 1)
{
lean_object* v_val_1383_; lean_object* v_content_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; 
v_val_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_val_1383_);
lean_dec_ref_known(v___x_1382_, 1);
v_content_1384_ = lean_ctor_get(v_val_1383_, 1);
lean_inc_ref(v_content_1384_);
lean_dec(v_val_1383_);
v___x_1385_ = lean_unsigned_to_nat(0u);
v___x_1386_ = lean_array_get_size(v_content_1384_);
v___x_1387_ = lean_nat_dec_lt(v___x_1385_, v___x_1386_);
if (v___x_1387_ == 0)
{
uint8_t v___x_1388_; 
lean_dec_ref(v_content_1384_);
v___x_1388_ = 1;
return v___x_1388_;
}
else
{
if (v___x_1387_ == 0)
{
lean_dec_ref(v_content_1384_);
return v___x_1387_;
}
else
{
size_t v___x_1389_; size_t v___x_1390_; uint8_t v___x_1391_; 
v___x_1389_ = ((size_t)0ULL);
v___x_1390_ = lean_usize_of_nat(v___x_1386_);
v___x_1391_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(v_content_1384_, v___x_1389_, v___x_1390_);
lean_dec_ref(v_content_1384_);
if (v___x_1391_ == 0)
{
return v___x_1387_;
}
else
{
uint8_t v___x_1392_; 
v___x_1392_ = 0;
return v___x_1392_;
}
}
}
}
else
{
uint8_t v___x_1393_; 
lean_dec(v___x_1382_);
v___x_1393_ = 0;
return v___x_1393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph___boxed(lean_object* v_stx_1394_){
_start:
{
uint8_t v_res_1395_; lean_object* v_r_1396_; 
v_res_1395_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v_stx_1394_);
v_r_1396_ = lean_box(v_res_1395_);
return v_r_1396_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(lean_object* v_stx_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Lean_Doc_LinebreakView_of(v_stx_1397_);
if (lean_obj_tag(v___x_1398_) == 1)
{
uint8_t v___x_1399_; 
lean_dec_ref_known(v___x_1398_, 1);
v___x_1399_ = 1;
return v___x_1399_;
}
else
{
uint8_t v___x_1400_; 
lean_dec(v___x_1398_);
v___x_1400_ = 0;
return v___x_1400_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak___boxed(lean_object* v_stx_1401_){
_start:
{
uint8_t v_res_1402_; lean_object* v_r_1403_; 
v_res_1402_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(v_stx_1401_);
v_r_1403_ = lean_box(v_res_1402_);
return v_r_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(lean_object* v_inls_1404_){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; 
v___x_1405_ = lean_array_get_size(v_inls_1404_);
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = lean_nat_dec_eq(v___x_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; 
v___x_1408_ = lean_box(0);
return v___x_1408_;
}
else
{
lean_object* v___x_1409_; lean_object* v_inl_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_unsigned_to_nat(0u);
v_inl_1410_ = lean_array_fget_borrowed(v_inls_1404_, v___x_1409_);
lean_inc(v_inl_1410_);
v___x_1411_ = l_Lean_Doc_InlineView_of(v_inl_1410_);
if (!lean_is_scalar(v___x_1411_))
{
lean_object* v_val_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1436_; 
v_val_1413_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1415_ = v___x_1411_;
v_isShared_1416_ = v_isSharedCheck_1436_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_val_1413_);
lean_dec(v___x_1411_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1436_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
switch(lean_obj_tag(v_val_1413_))
{
case 1:
{
lean_object* v___x_1418_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1418_ = v___x_1415_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_inl_1410_);
v___x_1418_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
return v___x_1418_;
}
}
case 2:
{
lean_object* v___x_1421_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1421_ = v___x_1415_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_inl_1410_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
case 3:
{
lean_object* v___x_1424_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1424_ = v___x_1415_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_inl_1410_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
case 4:
{
lean_object* v___x_1427_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1427_ = v___x_1415_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_inl_1410_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
case 6:
{
lean_object* v___x_1430_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1430_ = v___x_1415_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_inl_1410_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
case 9:
{
lean_object* v___x_1433_; 
lean_dec_ref_known(v_val_1413_, 1);
lean_inc(v_inl_1410_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_inl_1410_);
v___x_1433_ = v___x_1415_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_inl_1410_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
default: 
{
lean_object* v___x_1435_; 
lean_del_object(v___x_1415_);
lean_dec(v_val_1413_);
v___x_1435_ = lean_box(0);
return v___x_1435_;
}
}
}
}
else
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_box(0);
return v___x_1412_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f___boxed(lean_object* v_inls_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_inls_1437_);
lean_dec_ref(v_inls_1437_);
return v_res_1438_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = 41;
v___x_1440_ = lean_box_uint32(v___x_1439_);
return v___x_1440_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0(void){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1441_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1;
v___x_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
return v___x_1442_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1443_; lean_object* v___x_1444_; 
v___x_1443_ = 93;
v___x_1444_ = lean_box_uint32(v___x_1443_);
return v___x_1444_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1(void){
_start:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1445_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1;
v___x_1446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(lean_object* v_a_1447_){
_start:
{
if (lean_ptr_tag(v_a_1447_) == 0)
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0);
return v___x_1448_;
}
else
{
lean_object* v___x_1449_; 
v___x_1449_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___boxed(lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_a_1450_);
lean_dec_ref(v_a_1450_);
return v_res_1451_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1452_; lean_object* v___x_1453_; 
v___x_1452_ = 95;
v___x_1453_ = lean_box_uint32(v___x_1452_);
return v___x_1453_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1;
v___x_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
return v___x_1455_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1456_; lean_object* v___x_1457_; 
v___x_1456_ = 42;
v___x_1457_ = lean_box_uint32(v___x_1456_);
return v___x_1457_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1(void){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1458_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1;
v___x_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1458_);
return v___x_1459_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = 96;
v___x_1461_ = lean_box_uint32(v___x_1460_);
return v___x_1461_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2(void){
_start:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1;
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(lean_object* v_inl_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_Doc_InlineView_of(v_inl_1464_);
if (lean_obj_tag(v___x_1465_) == 1)
{
lean_object* v_val_1466_; 
v_val_1466_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_val_1466_);
lean_dec_ref_known(v___x_1465_, 1);
switch(lean_obj_tag(v_val_1466_))
{
case 1:
{
lean_object* v___x_1467_; 
lean_dec_ref_known(v_val_1466_, 1);
v___x_1467_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0);
return v___x_1467_;
}
case 2:
{
lean_object* v___x_1468_; 
lean_dec_ref_known(v_val_1466_, 1);
v___x_1468_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1);
return v___x_1468_;
}
case 3:
{
lean_object* v___x_1469_; 
lean_dec_ref_known(v_val_1466_, 1);
v___x_1469_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1469_;
}
case 4:
{
lean_object* v___x_1470_; 
lean_dec_ref_known(v_val_1466_, 1);
v___x_1470_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1470_;
}
case 5:
{
lean_object* v_view_1471_; lean_object* v_target_1472_; lean_object* v___x_1473_; 
v_view_1471_ = lean_ctor_get(v_val_1466_, 0);
lean_inc_ref(v_view_1471_);
lean_dec_ref_known(v_val_1466_, 1);
v_target_1472_ = lean_ctor_get(v_view_1471_, 4);
lean_inc_ref(v_target_1472_);
lean_dec_ref(v_view_1471_);
v___x_1473_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_target_1472_);
lean_dec_ref(v_target_1472_);
return v___x_1473_;
}
case 6:
{
lean_object* v_view_1474_; lean_object* v_target_1475_; lean_object* v___x_1476_; 
v_view_1474_ = lean_ctor_get(v_val_1466_, 0);
lean_inc_ref(v_view_1474_);
lean_dec_ref_known(v_val_1466_, 1);
v_target_1475_ = lean_ctor_get(v_view_1474_, 4);
lean_inc_ref(v_target_1475_);
lean_dec_ref(v_view_1474_);
v___x_1476_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_target_1475_);
lean_dec_ref(v_target_1475_);
return v___x_1476_;
}
case 7:
{
lean_object* v___x_1477_; 
lean_dec_ref_known(v_val_1466_, 1);
v___x_1477_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1477_;
}
case 9:
{
lean_object* v_view_1478_; lean_object* v_content_1479_; lean_object* v___x_1480_; 
v_view_1478_ = lean_ctor_get(v_val_1466_, 0);
lean_inc_ref(v_view_1478_);
lean_dec_ref_known(v_val_1466_, 1);
v_content_1479_ = lean_ctor_get(v_view_1478_, 6);
lean_inc_ref(v_content_1479_);
lean_dec_ref(v_view_1478_);
v___x_1480_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_content_1479_);
lean_dec_ref(v_content_1479_);
if (lean_obj_tag(v___x_1480_) == 1)
{
lean_object* v_val_1481_; 
v_val_1481_ = lean_ctor_get(v___x_1480_, 0);
lean_inc(v_val_1481_);
lean_dec_ref_known(v___x_1480_, 1);
v_inl_1464_ = v_val_1481_;
goto _start;
}
else
{
lean_object* v___x_1483_; 
lean_dec(v___x_1480_);
v___x_1483_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1483_;
}
}
default: 
{
lean_object* v___x_1484_; 
lean_dec(v_val_1466_);
v___x_1484_ = lean_box(0);
return v___x_1484_;
}
}
}
else
{
lean_object* v___x_1485_; 
lean_dec(v___x_1465_);
v___x_1485_ = lean_box(0);
return v___x_1485_;
}
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = 36;
v___x_1487_ = lean_box_uint32(v___x_1486_);
return v___x_1487_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0(void){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1;
v___x_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(lean_object* v_stx_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_Doc_InlineView_of(v_stx_1490_);
if (lean_obj_tag(v___x_1491_) == 1)
{
lean_object* v_val_1492_; 
v_val_1492_ = lean_ctor_get(v___x_1491_, 0);
lean_inc(v_val_1492_);
lean_dec_ref_known(v___x_1491_, 1);
switch(lean_obj_tag(v_val_1492_))
{
case 1:
{
lean_object* v___x_1493_; 
lean_dec_ref_known(v_val_1492_, 1);
v___x_1493_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0);
return v___x_1493_;
}
case 2:
{
lean_object* v___x_1494_; 
lean_dec_ref_known(v_val_1492_, 1);
v___x_1494_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1);
return v___x_1494_;
}
case 3:
{
lean_object* v___x_1495_; 
lean_dec_ref_known(v_val_1492_, 1);
v___x_1495_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1495_;
}
case 4:
{
lean_object* v___x_1496_; 
lean_dec_ref_known(v_val_1492_, 1);
v___x_1496_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0);
return v___x_1496_;
}
default: 
{
lean_object* v___x_1497_; 
lean_dec(v_val_1492_);
v___x_1497_ = lean_box(0);
return v___x_1497_;
}
}
}
else
{
lean_object* v___x_1498_; 
lean_dec(v___x_1491_);
v___x_1498_ = lean_box(0);
return v___x_1498_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(lean_object* v_inl_1499_, lean_object* v_next_x3f_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(v_inl_1499_);
if (lean_obj_tag(v___x_1501_) == 1)
{
if (!lean_is_scalar(v_next_x3f_1500_))
{
lean_object* v_val_1503_; lean_object* v_val_1504_; lean_object* v___x_1505_; 
v_val_1503_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_val_1503_);
lean_dec_ref_known(v___x_1501_, 1);
v_val_1504_ = lean_ctor_get(v_next_x3f_1500_, 0);
lean_inc(v_val_1504_);
lean_dec_ref_known(v_next_x3f_1500_, 1);
v___x_1505_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v_val_1504_);
if (lean_obj_tag(v___x_1505_) == 1)
{
lean_object* v_val_1506_; uint32_t v___x_1507_; uint32_t v___x_1508_; uint8_t v___x_1509_; 
v_val_1506_ = lean_ctor_get(v___x_1505_, 0);
lean_inc(v_val_1506_);
lean_dec_ref_known(v___x_1505_, 1);
v___x_1507_ = lean_unbox_uint32(v_val_1503_);
lean_dec(v_val_1503_);
v___x_1508_ = lean_unbox_uint32(v_val_1506_);
lean_dec(v_val_1506_);
v___x_1509_ = lean_uint32_dec_eq(v___x_1507_, v___x_1508_);
return v___x_1509_;
}
else
{
uint8_t v___x_1510_; 
lean_dec(v___x_1505_);
lean_dec(v_val_1503_);
v___x_1510_ = 0;
return v___x_1510_;
}
}
else
{
uint8_t v___x_1502_; 
lean_dec_ref_known(v___x_1501_, 1);
v___x_1502_ = 0;
return v___x_1502_;
}
}
else
{
uint8_t v___x_1511_; 
lean_dec(v___x_1501_);
lean_dec(v_next_x3f_1500_);
v___x_1511_ = 0;
return v___x_1511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto___boxed(lean_object* v_inl_1512_, lean_object* v_next_x3f_1513_){
_start:
{
uint8_t v_res_1514_; lean_object* v_r_1515_; 
v_res_1514_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(v_inl_1512_, v_next_x3f_1513_);
v_r_1515_ = lean_box(v_res_1514_);
return v_r_1515_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(lean_object* v_inl_1516_, lean_object* v_next_x3f_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(v_inl_1516_);
if (lean_obj_tag(v___x_1518_) == 1)
{
lean_object* v_val_1519_; uint32_t v___x_1520_; uint32_t v___x_1521_; uint8_t v___x_1522_; 
v_val_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc(v_val_1519_);
lean_dec_ref_known(v___x_1518_, 1);
v___x_1520_ = 96;
v___x_1521_ = lean_unbox_uint32(v_val_1519_);
lean_dec(v_val_1519_);
v___x_1522_ = lean_uint32_dec_eq(v___x_1521_, v___x_1520_);
if (v___x_1522_ == 0)
{
lean_dec(v_next_x3f_1517_);
return v___x_1522_;
}
else
{
if (!lean_is_scalar(v_next_x3f_1517_))
{
lean_object* v_val_1524_; lean_object* v___x_1525_; 
v_val_1524_ = lean_ctor_get(v_next_x3f_1517_, 0);
lean_inc(v_val_1524_);
lean_dec_ref_known(v_next_x3f_1517_, 1);
v___x_1525_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v_val_1524_);
if (lean_obj_tag(v___x_1525_) == 1)
{
lean_object* v_val_1526_; uint32_t v___x_1527_; uint8_t v___x_1528_; 
v_val_1526_ = lean_ctor_get(v___x_1525_, 0);
lean_inc(v_val_1526_);
lean_dec_ref_known(v___x_1525_, 1);
v___x_1527_ = lean_unbox_uint32(v_val_1526_);
lean_dec(v_val_1526_);
v___x_1528_ = lean_uint32_dec_eq(v___x_1527_, v___x_1520_);
return v___x_1528_;
}
else
{
uint8_t v___x_1529_; 
lean_dec(v___x_1525_);
v___x_1529_ = 0;
return v___x_1529_;
}
}
else
{
uint8_t v___x_1523_; 
v___x_1523_ = 0;
return v___x_1523_;
}
}
}
else
{
uint8_t v___x_1530_; 
lean_dec(v___x_1518_);
lean_dec(v_next_x3f_1517_);
v___x_1530_ = 0;
return v___x_1530_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto___boxed(lean_object* v_inl_1531_, lean_object* v_next_x3f_1532_){
_start:
{
uint8_t v_res_1533_; lean_object* v_r_1534_; 
v_res_1533_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(v_inl_1531_, v_next_x3f_1532_);
v_r_1534_ = lean_box(v_res_1533_);
return v_r_1534_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(lean_object* v_inls_1535_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v___x_1536_ = lean_unsigned_to_nat(0u);
v___x_1537_ = lean_array_get_size(v_inls_1535_);
v___x_1538_ = lean_nat_dec_lt(v___x_1536_, v___x_1537_);
if (v___x_1538_ == 0)
{
return v___x_1538_;
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = lean_array_fget_borrowed(v_inls_1535_, v___x_1536_);
lean_inc(v___x_1539_);
v___x_1540_ = l_Lean_Doc_TextView_of(v___x_1539_);
if (lean_obj_tag(v___x_1540_) == 1)
{
lean_object* v_val_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v_val_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_val_1541_);
lean_dec_ref_known(v___x_1540_, 1);
v___x_1542_ = l_Lean_Doc_TextView_getVersoText(v_val_1541_);
lean_dec(v_val_1541_);
v___x_1543_ = lean_string_utf8_byte_size(v___x_1542_);
v___x_1544_ = lean_unsigned_to_nat(1u);
v___x_1545_ = lean_nat_dec_le(v___x_1544_, v___x_1543_);
if (v___x_1545_ == 0)
{
lean_dec_ref(v___x_1542_);
return v___x_1545_;
}
else
{
lean_object* v___x_1546_; uint8_t v___x_1547_; 
v___x_1546_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_1547_ = lean_string_memcmp(v___x_1542_, v___x_1546_, v___x_1536_, v___x_1536_, v___x_1544_);
lean_dec_ref(v___x_1542_);
return v___x_1547_;
}
}
else
{
uint8_t v___x_1548_; 
lean_dec(v___x_1540_);
v___x_1548_ = 0;
return v___x_1548_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace___boxed(lean_object* v_inls_1549_){
_start:
{
uint8_t v_res_1550_; lean_object* v_r_1551_; 
v_res_1550_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_inls_1549_);
lean_dec_ref(v_inls_1549_);
v_r_1551_ = lean_box(v_res_1550_);
return v_r_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(lean_object* v_x_1555_, lean_object* v_a_1556_){
_start:
{
if (lean_ptr_tag(v_x_1555_) == 0)
{
lean_object* v_url_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v_snd_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v_snd_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v_url_1557_ = lean_ctor_get(v_x_1555_, 2);
v___x_1558_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0));
v___x_1559_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1558_, v_a_1556_);
v_snd_1560_ = lean_ctor_get(v___x_1559_, 1);
lean_inc(v_snd_1560_);
lean_dec_ref(v___x_1559_);
v___x_1561_ = l_Lean_TSyntax_getVersoLinkUrl(v_url_1557_);
v___x_1562_ = l_Lean_Doc_escapeVersoLinkUrl(v___x_1561_);
lean_dec_ref(v___x_1561_);
v___x_1563_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1562_, v_snd_1560_);
lean_dec_ref(v___x_1562_);
v_snd_1564_ = lean_ctor_get(v___x_1563_, 1);
lean_inc(v_snd_1564_);
lean_dec_ref(v___x_1563_);
v___x_1565_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_1566_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1565_, v_snd_1564_);
return v___x_1566_;
}
else
{
lean_object* v_name_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v_snd_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v_snd_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v_name_1567_ = lean_ctor_get(v_x_1555_, 2);
v___x_1568_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_1569_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1568_, v_a_1556_);
v_snd_1570_ = lean_ctor_get(v___x_1569_, 1);
lean_inc(v_snd_1570_);
lean_dec_ref(v___x_1569_);
v___x_1571_ = l_Lean_TSyntax_getVersoRefName(v_name_1567_);
v___x_1572_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1571_, v_snd_1570_);
lean_dec_ref(v___x_1571_);
v_snd_1573_ = lean_ctor_get(v___x_1572_, 1);
lean_inc(v_snd_1573_);
lean_dec_ref(v___x_1572_);
v___x_1574_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_1575_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1574_, v_snd_1573_);
return v___x_1575_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___boxed(lean_object* v_x_1576_, lean_object* v_a_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_x_1576_, v_a_1577_);
lean_dec_ref(v_x_1576_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString(lean_object* v_x_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_x_1579_, v_a_1581_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___boxed(lean_object* v_x_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_res_1586_; 
v_res_1586_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString(v_x_1583_, v_a_1584_, v_a_1585_);
lean_dec(v_a_1584_);
lean_dec_ref(v_x_1583_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(lean_object* v_s_1587_, lean_object* v_pos_1588_){
_start:
{
lean_object* v_str_1589_; lean_object* v_startInclusive_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v_decide_1594_; 
v_str_1589_ = lean_ctor_get(v_s_1587_, 0);
v_startInclusive_1590_ = lean_ctor_get(v_s_1587_, 1);
v___x_1591_ = lean_nat_add(v_startInclusive_1590_, v_pos_1588_);
v___x_1592_ = lean_nat_sub(v___x_1591_, v_startInclusive_1590_);
v___x_1593_ = lean_unsigned_to_nat(0u);
v_decide_1594_ = lean_nat_dec_eq(v___x_1592_, v___x_1593_);
if (v_decide_1594_ == 0)
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; uint32_t v___x_1600_; uint32_t v___x_1601_; uint8_t v___x_1602_; 
lean_inc(v_startInclusive_1590_);
lean_inc_ref(v_str_1589_);
v___x_1595_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1595_, 0, v_str_1589_);
lean_ctor_set(v___x_1595_, 1, v_startInclusive_1590_);
lean_ctor_set(v___x_1595_, 2, v___x_1591_);
v___x_1596_ = lean_unsigned_to_nat(1u);
v___x_1597_ = lean_nat_sub(v___x_1592_, v___x_1596_);
lean_dec(v___x_1592_);
v___x_1598_ = l_String_Slice_posLE(v___x_1595_, v___x_1597_);
lean_dec_ref_known(v___x_1595_, 3);
v___x_1599_ = lean_nat_add(v_startInclusive_1590_, v___x_1598_);
v___x_1600_ = lean_string_utf8_get_fast(v_str_1589_, v___x_1599_);
lean_dec(v___x_1599_);
v___x_1601_ = 32;
v___x_1602_ = lean_uint32_dec_eq(v___x_1600_, v___x_1601_);
if (v___x_1602_ == 0)
{
lean_dec(v___x_1598_);
return v_pos_1588_;
}
else
{
uint8_t v___x_1603_; 
v___x_1603_ = lean_nat_dec_lt(v___x_1598_, v_pos_1588_);
if (v___x_1603_ == 0)
{
lean_dec(v___x_1598_);
return v_pos_1588_;
}
else
{
lean_dec(v_pos_1588_);
v_pos_1588_ = v___x_1598_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1592_);
lean_dec(v___x_1591_);
return v_pos_1588_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0___boxed(lean_object* v_s_1605_, lean_object* v_pos_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(v_s_1605_, v_pos_1606_);
lean_dec_ref(v_s_1605_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(lean_object* v_marker_1608_, lean_object* v_contents_1609_, lean_object* v_a_1610_){
_start:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v_alone_1615_; lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1611_ = lean_unsigned_to_nat(0u);
v___x_1612_ = lean_string_utf8_byte_size(v_marker_1608_);
lean_inc_ref(v_marker_1608_);
v___x_1613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1613_, 0, v_marker_1608_);
lean_ctor_set(v___x_1613_, 1, v___x_1611_);
lean_ctor_set(v___x_1613_, 2, v___x_1612_);
v___x_1614_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(v___x_1613_, v___x_1612_);
lean_dec_ref_known(v___x_1613_, 3);
v_alone_1615_ = lean_string_utf8_extract_fast(v_marker_1608_, v___x_1611_, v___x_1614_);
lean_dec(v___x_1614_);
v___x_1616_ = lean_array_get_size(v_contents_1609_);
v___x_1617_ = lean_nat_dec_lt(v___x_1611_, v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; 
lean_dec_ref(v_marker_1608_);
v___x_1618_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_alone_1615_, v_a_1610_);
lean_dec_ref(v_alone_1615_);
return v___x_1618_;
}
else
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = lean_array_fget_borrowed(v_contents_1609_, v___x_1611_);
lean_inc(v___x_1619_);
v___x_1620_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(v___x_1619_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1621_; 
lean_dec_ref(v_alone_1615_);
v___x_1621_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_marker_1608_, v_a_1610_);
lean_dec_ref(v_marker_1608_);
return v___x_1621_;
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec_ref(v_marker_1608_);
v___x_1622_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_1623_ = lean_string_append(v_alone_1615_, v___x_1622_);
v___x_1624_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1623_, v_a_1610_);
lean_dec_ref(v___x_1623_);
return v___x_1624_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg___boxed(lean_object* v_marker_1625_, lean_object* v_contents_1626_, lean_object* v_a_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v_marker_1625_, v_contents_1626_, v_a_1627_);
lean_dec_ref(v_contents_1626_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart(lean_object* v_marker_1629_, lean_object* v_contents_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v___x_1633_; 
v___x_1633_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v_marker_1629_, v_contents_1630_, v_a_1632_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___boxed(lean_object* v_marker_1634_, lean_object* v_contents_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart(v_marker_1634_, v_contents_1635_, v_a_1636_, v_a_1637_);
lean_dec(v_a_1636_);
lean_dec_ref(v_contents_1635_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(lean_object* v_as_1639_, size_t v_i_1640_, size_t v_stop_1641_, lean_object* v_b_1642_){
_start:
{
lean_object* v___y_1644_; uint8_t v___x_1648_; 
v___x_1648_ = lean_usize_dec_eq(v_i_1640_, v_stop_1641_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = lean_array_uget_borrowed(v_as_1639_, v_i_1640_);
lean_inc(v___x_1649_);
v___x_1650_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; 
lean_inc(v___x_1649_);
v___x_1651_ = lean_array_push(v_b_1642_, v___x_1649_);
v___y_1644_ = v___x_1651_;
goto v___jp_1643_;
}
else
{
v___y_1644_ = v_b_1642_;
goto v___jp_1643_;
}
}
else
{
return v_b_1642_;
}
v___jp_1643_:
{
size_t v___x_1645_; size_t v___x_1646_; 
v___x_1645_ = ((size_t)1ULL);
v___x_1646_ = lean_usize_add(v_i_1640_, v___x_1645_);
v_i_1640_ = v___x_1646_;
v_b_1642_ = v___y_1644_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1___boxed(lean_object* v_as_1652_, lean_object* v_i_1653_, lean_object* v_stop_1654_, lean_object* v_b_1655_){
_start:
{
size_t v_i_boxed_1656_; size_t v_stop_boxed_1657_; lean_object* v_res_1658_; 
v_i_boxed_1656_ = lean_unbox_usize(v_i_1653_);
lean_dec(v_i_1653_);
v_stop_boxed_1657_ = lean_unbox_usize(v_stop_1654_);
lean_dec(v_stop_1654_);
v_res_1658_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(v_as_1652_, v_i_boxed_1656_, v_stop_boxed_1657_, v_b_1655_);
lean_dec_ref(v_as_1652_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__13(lean_object* v_x_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v_zero_1661_; uint8_t v_isZero_1662_; 
v_zero_1661_ = lean_unsigned_to_nat(0u);
v_isZero_1662_ = lean_nat_dec_eq(v_x_1659_, v_zero_1661_);
if (v_isZero_1662_ == 1)
{
lean_dec(v_x_1659_);
return v_x_1660_;
}
else
{
uint32_t v___x_1663_; lean_object* v_one_1664_; lean_object* v_n_1665_; lean_object* v___x_1666_; 
v___x_1663_ = 35;
v_one_1664_ = lean_unsigned_to_nat(1u);
v_n_1665_ = lean_nat_sub(v_x_1659_, v_one_1664_);
lean_dec(v_x_1659_);
v___x_1666_ = lean_string_push(v_x_1660_, v___x_1663_);
v_x_1659_ = v_n_1665_;
v_x_1660_ = v___x_1666_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(size_t v_sz_1668_, size_t v_i_1669_, lean_object* v_bs_1670_){
_start:
{
uint8_t v___x_1671_; 
v___x_1671_ = lean_usize_dec_lt(v_i_1669_, v_sz_1668_);
if (v___x_1671_ == 0)
{
return v_bs_1670_;
}
else
{
lean_object* v_v_1672_; lean_object* v___x_1673_; lean_object* v_bs_x27_1674_; size_t v___x_1675_; size_t v___x_1676_; lean_object* v___x_1677_; 
v_v_1672_ = lean_array_uget(v_bs_1670_, v_i_1669_);
v___x_1673_ = lean_unsigned_to_nat(0u);
v_bs_x27_1674_ = lean_array_uset(v_bs_1670_, v_i_1669_, v___x_1673_);
v___x_1675_ = ((size_t)1ULL);
v___x_1676_ = lean_usize_add(v_i_1669_, v___x_1675_);
v___x_1677_ = lean_array_uset(v_bs_x27_1674_, v_i_1669_, v_v_1672_);
v_i_1669_ = v___x_1676_;
v_bs_1670_ = v___x_1677_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3___boxed(lean_object* v_sz_1679_, lean_object* v_i_1680_, lean_object* v_bs_1681_){
_start:
{
size_t v_sz_boxed_1682_; size_t v_i_boxed_1683_; lean_object* v_res_1684_; 
v_sz_boxed_1682_ = lean_unbox_usize(v_sz_1679_);
lean_dec(v_sz_1679_);
v_i_boxed_1683_ = lean_unbox_usize(v_i_1680_);
lean_dec(v_i_1680_);
v_res_1684_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_boxed_1682_, v_i_boxed_1683_, v_bs_1681_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(uint32_t v_char_1685_, lean_object* v_x_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v_zero_1688_; uint8_t v_isZero_1689_; 
v_zero_1688_ = lean_unsigned_to_nat(0u);
v_isZero_1689_ = lean_nat_dec_eq(v_x_1686_, v_zero_1688_);
if (v_isZero_1689_ == 1)
{
lean_dec(v_x_1686_);
return v_x_1687_;
}
else
{
lean_object* v_one_1690_; lean_object* v_n_1691_; lean_object* v___x_1692_; 
v_one_1690_ = lean_unsigned_to_nat(1u);
v_n_1691_ = lean_nat_sub(v_x_1686_, v_one_1690_);
lean_dec(v_x_1686_);
v___x_1692_ = lean_string_push(v_x_1687_, v_char_1685_);
v_x_1686_ = v_n_1691_;
v_x_1687_ = v___x_1692_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15___boxed(lean_object* v_char_1694_, lean_object* v_x_1695_, lean_object* v_x_1696_){
_start:
{
uint32_t v_char_boxed_1697_; lean_object* v_res_1698_; 
v_char_boxed_1697_ = lean_unbox_uint32(v_char_1694_);
lean_dec(v_char_1694_);
v_res_1698_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(v_char_boxed_1697_, v_x_1695_, v_x_1696_);
return v_res_1698_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(lean_object* v_x_1699_, lean_object* v_x_1700_){
_start:
{
if (!lean_is_scalar(v_x_1699_))
{
if (!lean_is_scalar(v_x_1700_))
{
lean_object* v_val_1704_; lean_object* v_val_1705_; uint32_t v___x_1706_; uint32_t v___x_1707_; uint8_t v___x_1708_; 
v_val_1704_ = lean_ctor_get(v_x_1699_, 0);
v_val_1705_ = lean_ctor_get(v_x_1700_, 0);
v___x_1706_ = lean_unbox_uint32(v_val_1704_);
v___x_1707_ = lean_unbox_uint32(v_val_1705_);
v___x_1708_ = lean_uint32_dec_eq(v___x_1706_, v___x_1707_);
return v___x_1708_;
}
else
{
uint8_t v___x_1703_; 
v___x_1703_ = 0;
return v___x_1703_;
}
}
else
{
if (!lean_is_scalar(v_x_1700_))
{
uint8_t v___x_1702_; 
v___x_1702_ = 0;
return v___x_1702_;
}
else
{
uint8_t v___x_1701_; 
v___x_1701_ = 1;
return v___x_1701_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16___boxed(lean_object* v_x_1709_, lean_object* v_x_1710_){
_start:
{
uint8_t v_res_1711_; lean_object* v_r_1712_; 
v_res_1711_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(v_x_1709_, v_x_1710_);
lean_dec(v_x_1710_);
lean_dec(v_x_1709_);
v_r_1712_ = lean_box(v_res_1711_);
return v_r_1712_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg(){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___closed__0));
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___boxed(lean_object* v___dummy_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg();
return v_res_1718_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(uint8_t v___x_1719_, lean_object* v_as_1720_, size_t v_i_1721_, size_t v_stop_1722_){
_start:
{
uint8_t v___x_1723_; 
v___x_1723_ = lean_usize_dec_eq(v_i_1721_, v_stop_1722_);
if (v___x_1723_ == 0)
{
uint8_t v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1724_ = 1;
v___x_1725_ = lean_array_uget_borrowed(v_as_1720_, v_i_1721_);
lean_inc(v___x_1725_);
v___x_1726_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v___x_1725_);
if (v___x_1726_ == 0)
{
return v___x_1724_;
}
else
{
if (v___x_1719_ == 0)
{
size_t v___x_1727_; size_t v___x_1728_; 
v___x_1727_ = ((size_t)1ULL);
v___x_1728_ = lean_usize_add(v_i_1721_, v___x_1727_);
v_i_1721_ = v___x_1728_;
goto _start;
}
else
{
return v___x_1724_;
}
}
}
else
{
uint8_t v___x_1730_; 
v___x_1730_ = 0;
return v___x_1730_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5___boxed(lean_object* v___x_1731_, lean_object* v_as_1732_, lean_object* v_i_1733_, lean_object* v_stop_1734_){
_start:
{
uint8_t v___x_42787__boxed_1735_; size_t v_i_boxed_1736_; size_t v_stop_boxed_1737_; uint8_t v_res_1738_; lean_object* v_r_1739_; 
v___x_42787__boxed_1735_ = lean_unbox(v___x_1731_);
v_i_boxed_1736_ = lean_unbox_usize(v_i_1733_);
lean_dec(v_i_1733_);
v_stop_boxed_1737_ = lean_unbox_usize(v_stop_1734_);
lean_dec(v_stop_1734_);
v_res_1738_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(v___x_42787__boxed_1735_, v_as_1732_, v_i_boxed_1736_, v_stop_boxed_1737_);
lean_dec_ref(v_as_1732_);
v_r_1739_ = lean_box(v_res_1738_);
return v_r_1739_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(uint8_t v___x_1740_, uint8_t v___x_1741_, lean_object* v_as_1742_, size_t v_i_1743_, size_t v_stop_1744_){
_start:
{
uint8_t v___x_1745_; 
v___x_1745_ = lean_usize_dec_eq(v_i_1743_, v_stop_1744_);
if (v___x_1745_ == 0)
{
uint8_t v___x_1746_; uint8_t v___y_1748_; lean_object* v___x_1752_; uint8_t v___x_1753_; 
v___x_1746_ = 1;
v___x_1752_ = lean_array_uget_borrowed(v_as_1742_, v_i_1743_);
lean_inc(v___x_1752_);
v___x_1753_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(v___x_1752_);
if (v___x_1753_ == 0)
{
v___y_1748_ = v___x_1740_;
goto v___jp_1747_;
}
else
{
v___y_1748_ = v___x_1741_;
goto v___jp_1747_;
}
v___jp_1747_:
{
if (v___y_1748_ == 0)
{
size_t v___x_1749_; size_t v___x_1750_; 
v___x_1749_ = ((size_t)1ULL);
v___x_1750_ = lean_usize_add(v_i_1743_, v___x_1749_);
v_i_1743_ = v___x_1750_;
goto _start;
}
else
{
return v___x_1746_;
}
}
}
else
{
uint8_t v___x_1754_; 
v___x_1754_ = 0;
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6___boxed(lean_object* v___x_1755_, lean_object* v___x_1756_, lean_object* v_as_1757_, lean_object* v_i_1758_, lean_object* v_stop_1759_){
_start:
{
uint8_t v___x_42806__boxed_1760_; uint8_t v___x_42807__boxed_1761_; size_t v_i_boxed_1762_; size_t v_stop_boxed_1763_; uint8_t v_res_1764_; lean_object* v_r_1765_; 
v___x_42806__boxed_1760_ = lean_unbox(v___x_1755_);
v___x_42807__boxed_1761_ = lean_unbox(v___x_1756_);
v_i_boxed_1762_ = lean_unbox_usize(v_i_1758_);
lean_dec(v_i_1758_);
v_stop_boxed_1763_ = lean_unbox_usize(v_stop_1759_);
lean_dec(v_stop_1759_);
v_res_1764_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(v___x_42806__boxed_1760_, v___x_42807__boxed_1761_, v_as_1757_, v_i_boxed_1762_, v_stop_boxed_1763_);
lean_dec_ref(v_as_1757_);
v_r_1765_ = lean_box(v_res_1764_);
return v_r_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__12(lean_object* v_x_1766_, lean_object* v_x_1767_){
_start:
{
lean_object* v_zero_1768_; uint8_t v_isZero_1769_; 
v_zero_1768_ = lean_unsigned_to_nat(0u);
v_isZero_1769_ = lean_nat_dec_eq(v_x_1766_, v_zero_1768_);
if (v_isZero_1769_ == 1)
{
lean_dec(v_x_1766_);
return v_x_1767_;
}
else
{
uint32_t v___x_1770_; lean_object* v_one_1771_; lean_object* v_n_1772_; lean_object* v___x_1773_; 
v___x_1770_ = 58;
v_one_1771_ = lean_unsigned_to_nat(1u);
v_n_1772_ = lean_nat_sub(v_x_1766_, v_one_1771_);
lean_dec(v_x_1766_);
v___x_1773_ = lean_string_push(v_x_1767_, v___x_1770_);
v_x_1766_ = v_n_1772_;
v_x_1767_ = v___x_1773_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___x_1777_, lean_object* v___x_1778_, lean_object* v_a_1779_, lean_object* v_b_1780_){
_start:
{
if (!lean_is_scalar(v_a_1779_))
{
lean_object* v_currPos_1781_; lean_object* v_searcher_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1815_; 
v_currPos_1781_ = lean_ctor_get(v_a_1779_, 0);
v_searcher_1782_ = lean_ctor_get(v_a_1779_, 1);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_a_1779_);
if (v_isSharedCheck_1815_ == 0)
{
v___x_1784_ = v_a_1779_;
v_isShared_1785_ = v_isSharedCheck_1815_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_searcher_1782_);
lean_inc(v_currPos_1781_);
lean_dec(v_a_1779_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1815_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1786_; lean_object* v_it_1788_; lean_object* v_startInclusive_1789_; lean_object* v_endExclusive_1790_; uint8_t v_decide_1796_; 
v___x_1786_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_decide_1796_ = lean_nat_dec_eq(v_searcher_1782_, v___x_1778_);
if (v_decide_1796_ == 0)
{
uint32_t v___x_1797_; uint32_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1797_ = 10;
v___x_1798_ = lean_string_utf8_get_fast(v___y_1776_, v_searcher_1782_);
v___x_1799_ = lean_uint32_dec_eq(v___x_1798_, v___x_1797_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1802_; 
v___x_1800_ = lean_string_utf8_next_fast(v___y_1776_, v_searcher_1782_);
lean_dec(v_searcher_1782_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 1, v___x_1800_);
v___x_1802_ = v___x_1784_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v_currPos_1781_);
lean_ctor_set(v_reuseFailAlloc_1804_, 1, v___x_1800_);
v___x_1802_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
v_a_1779_ = v___x_1802_;
goto _start;
}
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v_slice_1808_; lean_object* v_nextIt_1810_; 
v___x_1805_ = lean_string_utf8_next_fast(v___y_1776_, v_searcher_1782_);
v___x_1806_ = lean_nat_sub(v___x_1805_, v_searcher_1782_);
v___x_1807_ = lean_nat_add(v_searcher_1782_, v___x_1806_);
lean_dec(v___x_1806_);
v_slice_1808_ = l_String_Slice_subslice_x21(v___x_1777_, v_currPos_1781_, v_searcher_1782_);
lean_inc(v___x_1807_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 1, v___x_1807_);
lean_ctor_set(v___x_1784_, 0, v___x_1807_);
v_nextIt_1810_ = v___x_1784_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1807_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v___x_1807_);
v_nextIt_1810_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
lean_object* v_startInclusive_1811_; lean_object* v_endExclusive_1812_; 
v_startInclusive_1811_ = lean_ctor_get(v_slice_1808_, 0);
lean_inc(v_startInclusive_1811_);
v_endExclusive_1812_ = lean_ctor_get(v_slice_1808_, 1);
lean_inc(v_endExclusive_1812_);
lean_dec_ref(v_slice_1808_);
v_it_1788_ = v_nextIt_1810_;
v_startInclusive_1789_ = v_startInclusive_1811_;
v_endExclusive_1790_ = v_endExclusive_1812_;
goto v___jp_1787_;
}
}
}
else
{
lean_object* v___x_1814_; 
lean_del_object(v___x_1784_);
lean_dec(v_searcher_1782_);
v___x_1814_ = lean_box(1);
lean_inc(v___x_1778_);
v_it_1788_ = v___x_1814_;
v_startInclusive_1789_ = v_currPos_1781_;
v_endExclusive_1790_ = v___x_1778_;
goto v___jp_1787_;
}
v___jp_1787_:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
lean_inc(v___y_1775_);
v___x_1791_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v___y_1775_, v___x_1786_);
v___x_1792_ = lean_string_utf8_extract_fast(v___y_1776_, v_startInclusive_1789_, v_endExclusive_1790_);
lean_dec(v_endExclusive_1790_);
lean_dec(v_startInclusive_1789_);
v___x_1793_ = lean_string_append(v___x_1791_, v___x_1792_);
lean_dec_ref(v___x_1792_);
v___x_1794_ = lean_array_push(v_b_1780_, v___x_1793_);
v_a_1779_ = v_it_1788_;
v_b_1780_ = v___x_1794_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1778_);
return v_b_1780_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg___boxed(lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___x_1818_, lean_object* v___x_1819_, lean_object* v_a_1820_, lean_object* v_b_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_1816_, v___y_1817_, v___x_1818_, v___x_1819_, v_a_1820_, v_b_1821_);
lean_dec_ref(v___x_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(lean_object* v___x_1823_, lean_object* v___x_1824_, lean_object* v_____r_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
uint8_t v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1828_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(v___x_1823_);
v___x_1829_ = lean_box(v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1829_);
lean_ctor_set(v___x_1830_, 1, v___x_1824_);
v___x_1831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
v___x_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v___y_1827_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0___boxed(lean_object* v___x_1833_, lean_object* v___x_1834_, lean_object* v_____r_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1833_, v___x_1834_, v_____r_1835_, v___y_1836_, v___y_1837_);
lean_dec(v___y_1836_);
return v_res_1838_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0(void){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg();
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(lean_object* v_upperBound_1846_, lean_object* v___y_1847_, lean_object* v_a_1848_, lean_object* v_b_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v___y_1853_; uint8_t v___x_1870_; 
v___x_1870_ = lean_nat_dec_lt(v_a_1848_, v_upperBound_1846_);
if (v___x_1870_ == 0)
{
lean_object* v___x_1871_; 
lean_dec(v_a_1848_);
v___x_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1871_, 0, v_b_1849_);
lean_ctor_set(v___x_1871_, 1, v___y_1851_);
return v___x_1871_;
}
else
{
lean_object* v_fst_1872_; lean_object* v_snd_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___y_1877_; lean_object* v___y_1881_; uint8_t v___y_1882_; lean_object* v___y_1897_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v_fst_1872_ = lean_ctor_get(v_b_1849_, 0);
lean_inc(v_fst_1872_);
v_snd_1873_ = lean_ctor_get(v_b_1849_, 1);
lean_inc(v_snd_1873_);
lean_dec_ref(v_b_1849_);
v___x_1874_ = lean_array_fget_borrowed(v___y_1847_, v_a_1848_);
lean_inc(v___x_1874_);
v___x_1875_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(v_snd_1873_, v___x_1874_);
lean_dec(v_snd_1873_);
v___x_1901_ = lean_unsigned_to_nat(1u);
v___x_1902_ = lean_nat_add(v_a_1848_, v___x_1901_);
v___x_1903_ = lean_array_get_size(v___y_1847_);
v___x_1904_ = lean_nat_dec_lt(v___x_1902_, v___x_1903_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; 
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v___y_1897_ = v___x_1905_;
goto v___jp_1896_;
}
else
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = lean_array_fget_borrowed(v___y_1847_, v___x_1902_);
lean_dec(v___x_1902_);
lean_inc(v___x_1906_);
v___x_1907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
v___y_1897_ = v___x_1907_;
goto v___jp_1896_;
}
v___jp_1876_:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1878_ = lean_box(0);
lean_inc(v___x_1874_);
v___x_1879_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1874_, v___x_1875_, v___x_1878_, v___y_1850_, v___y_1877_);
v___y_1853_ = v___x_1879_;
goto v___jp_1852_;
}
v___jp_1880_:
{
uint8_t v___x_1883_; lean_object* v___x_1884_; 
v___x_1883_ = lean_unbox(v_fst_1872_);
lean_dec(v_fst_1872_);
lean_inc(v___y_1881_);
lean_inc(v___x_1874_);
v___x_1884_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v___x_1874_, v___y_1881_, v___x_1883_, v___y_1882_, v___y_1850_, v___y_1851_);
if (lean_obj_tag(v___y_1881_) == 1)
{
lean_object* v_snd_1885_; lean_object* v___x_1886_; 
v_snd_1885_ = lean_ctor_get(v___x_1884_, 1);
lean_inc(v_snd_1885_);
lean_dec_ref(v___x_1884_);
lean_inc(v___x_1874_);
v___x_1886_ = l_Lean_Doc_RoleView_of(v___x_1874_);
if (lean_obj_tag(v___x_1886_) == 1)
{
lean_dec_ref_known(v___x_1886_, 1);
lean_dec_ref_known(v___y_1881_, 1);
v___y_1877_ = v_snd_1885_;
goto v___jp_1876_;
}
else
{
uint8_t v___x_1887_; 
lean_dec(v___x_1886_);
lean_inc(v___x_1874_);
v___x_1887_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(v___x_1874_, v___y_1881_);
if (v___x_1887_ == 0)
{
v___y_1877_ = v_snd_1885_;
goto v___jp_1876_;
}
else
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v_fst_1890_; lean_object* v_snd_1891_; lean_object* v___x_1892_; 
v___x_1888_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0));
v___x_1889_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1888_, v_snd_1885_);
v_fst_1890_ = lean_ctor_get(v___x_1889_, 0);
lean_inc(v_fst_1890_);
v_snd_1891_ = lean_ctor_get(v___x_1889_, 1);
lean_inc(v_snd_1891_);
lean_dec_ref(v___x_1889_);
lean_inc(v___x_1874_);
v___x_1892_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1874_, v___x_1875_, v_fst_1890_, v___y_1850_, v_snd_1891_);
v___y_1853_ = v___x_1892_;
goto v___jp_1852_;
}
}
}
else
{
lean_object* v_snd_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
lean_dec(v___y_1881_);
v_snd_1893_ = lean_ctor_get(v___x_1884_, 1);
lean_inc(v_snd_1893_);
lean_dec_ref(v___x_1884_);
v___x_1894_ = lean_box(0);
lean_inc(v___x_1874_);
v___x_1895_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1874_, v___x_1875_, v___x_1894_, v___y_1850_, v_snd_1893_);
v___y_1853_ = v___x_1895_;
goto v___jp_1852_;
}
}
v___jp_1896_:
{
if (!lean_is_scalar(v___x_1875_))
{
lean_object* v_val_1899_; uint8_t v_alternate_1900_; 
v_val_1899_ = lean_ctor_get(v___x_1875_, 0);
v_alternate_1900_ = lean_ctor_get_uint8(v_val_1899_, 1);
v___y_1881_ = v___y_1897_;
v___y_1882_ = v_alternate_1900_;
goto v___jp_1880_;
}
else
{
uint8_t v___x_1898_; 
v___x_1898_ = 0;
v___y_1881_ = v___y_1897_;
v___y_1882_ = v___x_1898_;
goto v___jp_1880_;
}
}
}
v___jp_1852_:
{
lean_object* v_fst_1854_; 
v_fst_1854_ = lean_ctor_get(v___y_1853_, 0);
lean_inc(v_fst_1854_);
if (lean_obj_tag(v_fst_1854_) == 0)
{
lean_object* v_snd_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1863_; 
lean_dec(v_a_1848_);
v_snd_1855_ = lean_ctor_get(v___y_1853_, 1);
v_isSharedCheck_1863_ = !lean_is_exclusive(v___y_1853_);
if (v_isSharedCheck_1863_ == 0)
{
lean_object* v_unused_1864_; 
v_unused_1864_ = lean_ctor_get(v___y_1853_, 0);
lean_dec(v_unused_1864_);
v___x_1857_ = v___y_1853_;
v_isShared_1858_ = v_isSharedCheck_1863_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_snd_1855_);
lean_dec(v___y_1853_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1863_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v_a_1859_; lean_object* v___x_1861_; 
v_a_1859_ = lean_ctor_get(v_fst_1854_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v_fst_1854_, 1);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 0, v_a_1859_);
v___x_1861_ = v___x_1857_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_a_1859_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_snd_1855_);
v___x_1861_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
return v___x_1861_;
}
}
}
else
{
lean_object* v_snd_1865_; lean_object* v_a_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v_snd_1865_ = lean_ctor_get(v___y_1853_, 1);
lean_inc(v_snd_1865_);
lean_dec_ref(v___y_1853_);
v_a_1866_ = lean_ctor_get(v_fst_1854_, 0);
lean_inc(v_a_1866_);
lean_dec_ref_known(v_fst_1854_, 1);
v___x_1867_ = lean_unsigned_to_nat(1u);
v___x_1868_ = lean_nat_add(v_a_1848_, v___x_1867_);
lean_dec(v_a_1848_);
v_a_1848_ = v___x_1868_;
v_b_1849_ = v_a_1866_;
v___y_1851_ = v_snd_1865_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(lean_object* v_stxs_1910_, uint8_t v_lineStart_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v___x_1914_; lean_object* v___y_1916_; lean_object* v___x_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1914_ = lean_unsigned_to_nat(0u);
v___x_1932_ = lean_array_get_size(v_stxs_1910_);
v___x_1933_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___closed__0));
v___x_1934_ = lean_nat_dec_lt(v___x_1914_, v___x_1932_);
if (v___x_1934_ == 0)
{
v___y_1916_ = v___x_1933_;
goto v___jp_1915_;
}
else
{
size_t v___x_1935_; size_t v___x_1936_; lean_object* v___x_1937_; 
v___x_1935_ = ((size_t)0ULL);
v___x_1936_ = lean_usize_of_nat(v___x_1932_);
v___x_1937_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(v_stxs_1910_, v___x_1935_, v___x_1936_, v___x_1933_);
v___y_1916_ = v___x_1937_;
goto v___jp_1915_;
}
v___jp_1915_:
{
lean_object* v___x_1917_; lean_object* v_prev_x3f_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v_snd_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1930_; 
v___x_1917_ = lean_array_get_size(v___y_1916_);
v_prev_x3f_1918_ = lean_box(0);
v___x_1919_ = lean_box(v_lineStart_1911_);
v___x_1920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v_prev_x3f_1918_);
v___x_1921_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v___x_1917_, v___y_1916_, v___x_1914_, v___x_1920_, v_a_1912_, v_a_1913_);
lean_dec_ref(v___y_1916_);
v_snd_1922_ = lean_ctor_get(v___x_1921_, 1);
v_isSharedCheck_1930_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1930_ == 0)
{
lean_object* v_unused_1931_; 
v_unused_1931_ = lean_ctor_get(v___x_1921_, 0);
lean_dec(v_unused_1931_);
v___x_1924_ = v___x_1921_;
v_isShared_1925_ = v_isSharedCheck_1930_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_snd_1922_);
lean_dec(v___x_1921_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1930_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1926_; lean_object* v___x_1928_; 
v___x_1926_ = lean_box(0);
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
lean_ctor_set(v_reuseFailAlloc_1929_, 1, v_snd_1922_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(uint32_t v_char_1938_, lean_object* v_inls_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_){
_start:
{
lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v_delim_1944_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___x_1955_; lean_object* v_snd_1956_; lean_object* v___y_1958_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1942_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_1943_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(v_char_1938_, v_inls_1939_);
v_delim_1944_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(v_char_1938_, v___x_1943_, v___x_1942_);
v___x_1955_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_delim_1944_, v_a_1941_);
v_snd_1956_ = lean_ctor_get(v___x_1955_, 1);
lean_inc(v_snd_1956_);
lean_dec_ref(v___x_1955_);
v___x_1965_ = lean_unsigned_to_nat(0u);
v___x_1966_ = lean_array_get_size(v_inls_1939_);
v___x_1967_ = lean_nat_dec_lt(v___x_1965_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_object* v___x_1968_; 
v___x_1968_ = lean_box(0);
v___y_1958_ = v___x_1968_;
goto v___jp_1957_;
}
else
{
lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1969_ = lean_array_fget_borrowed(v_inls_1939_, v___x_1965_);
lean_inc(v___x_1969_);
v___x_1970_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v___x_1969_);
v___y_1958_ = v___x_1970_;
goto v___jp_1957_;
}
v___jp_1945_:
{
size_t v_sz_1948_; size_t v___x_1949_; lean_object* v___x_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; lean_object* v_snd_1953_; lean_object* v___x_1954_; 
v_sz_1948_ = lean_array_size(v_inls_1939_);
v___x_1949_ = ((size_t)0ULL);
v___x_1950_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_1948_, v___x_1949_, v_inls_1939_);
v___x_1951_ = 0;
v___x_1952_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_1950_, v___x_1951_, v___y_1946_, v___y_1947_);
lean_dec_ref(v___x_1950_);
v_snd_1953_ = lean_ctor_get(v___x_1952_, 1);
lean_inc(v_snd_1953_);
lean_dec_ref(v___x_1952_);
v___x_1954_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_delim_1944_, v_snd_1953_);
lean_dec_ref(v_delim_1944_);
return v___x_1954_;
}
v___jp_1957_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1959_ = lean_box_uint32(v_char_1938_);
v___x_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(v___y_1958_, v___x_1960_);
lean_dec_ref_known(v___x_1960_, 1);
lean_dec(v___y_1958_);
if (v___x_1961_ == 0)
{
v___y_1946_ = v_a_1940_;
v___y_1947_ = v_snd_1956_;
goto v___jp_1945_;
}
else
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v_snd_1964_; 
v___x_1962_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0));
v___x_1963_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1962_, v_snd_1956_);
v_snd_1964_ = lean_ctor_get(v___x_1963_, 1);
lean_inc(v_snd_1964_);
lean_dec_ref(v___x_1963_);
v___y_1946_ = v_a_1940_;
v___y_1947_ = v_snd_1964_;
goto v___jp_1945_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(lean_object* v___y_1977_, uint8_t v___x_1978_, lean_object* v_as_1979_, size_t v_sz_1980_, size_t v_i_1981_, lean_object* v_b_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
uint8_t v___x_1985_; 
v___x_1985_ = lean_usize_dec_lt(v_i_1981_, v_sz_1980_);
if (v___x_1985_ == 0)
{
lean_object* v___x_1986_; 
lean_dec_ref(v___y_1977_);
v___x_1986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1986_, 0, v_b_1982_);
lean_ctor_set(v___x_1986_, 1, v___y_1984_);
return v___x_1986_;
}
else
{
lean_object* v___x_1987_; lean_object* v_snd_1988_; lean_object* v_a_1989_; lean_object* v_contents_1990_; lean_object* v___x_1991_; lean_object* v_snd_1992_; size_t v_sz_1993_; size_t v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v_snd_1999_; lean_object* v___x_2000_; lean_object* v_snd_2001_; lean_object* v___x_2002_; size_t v___x_2003_; size_t v___x_2004_; 
v___x_1987_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_1983_, v___y_1984_);
v_snd_1988_ = lean_ctor_get(v___x_1987_, 1);
lean_inc(v_snd_1988_);
lean_dec_ref(v___x_1987_);
v_a_1989_ = lean_array_uget_borrowed(v_as_1979_, v_i_1981_);
v_contents_1990_ = lean_ctor_get(v_a_1989_, 2);
lean_inc_ref(v___y_1977_);
v___x_1991_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v___y_1977_, v_contents_1990_, v_snd_1988_);
v_snd_1992_ = lean_ctor_get(v___x_1991_, 1);
lean_inc(v_snd_1992_);
lean_dec_ref(v___x_1991_);
v_sz_1993_ = lean_array_size(v_contents_1990_);
v___x_1994_ = ((size_t)0ULL);
lean_inc_ref(v_contents_1990_);
v___x_1995_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_1993_, v___x_1994_, v_contents_1990_);
v___x_1996_ = lean_string_length(v___y_1977_);
v___x_1997_ = lean_nat_add(v___y_1983_, v___x_1996_);
v___x_1998_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_1995_, v___x_1978_, v___x_1997_, v_snd_1992_);
lean_dec(v___x_1997_);
lean_dec_ref(v___x_1995_);
v_snd_1999_ = lean_ctor_get(v___x_1998_, 1);
lean_inc(v_snd_1999_);
lean_dec_ref(v___x_1998_);
v___x_2000_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_1999_);
v_snd_2001_ = lean_ctor_get(v___x_2000_, 1);
lean_inc(v_snd_2001_);
lean_dec_ref(v___x_2000_);
v___x_2002_ = lean_box(0);
v___x_2003_ = ((size_t)1ULL);
v___x_2004_ = lean_usize_add(v_i_1981_, v___x_2003_);
v_i_1981_ = v___x_2004_;
v_b_1982_ = v___x_2002_;
v___y_1984_ = v_snd_2001_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(uint8_t v___x_2009_, uint8_t v_alternate_2010_, lean_object* v_as_2011_, size_t v_sz_2012_, size_t v_i_2013_, lean_object* v_b_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
uint8_t v___x_2017_; 
v___x_2017_ = lean_usize_dec_lt(v_i_2013_, v_sz_2012_);
if (v___x_2017_ == 0)
{
lean_object* v___x_2018_; 
v___x_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2018_, 0, v_b_2014_);
lean_ctor_set(v___x_2018_, 1, v___y_2016_);
return v___x_2018_;
}
else
{
lean_object* v___x_2019_; lean_object* v_snd_2020_; lean_object* v_a_2021_; lean_object* v___y_2023_; 
v___x_2019_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_2015_, v___y_2016_);
v_snd_2020_ = lean_ctor_get(v___x_2019_, 1);
lean_inc(v_snd_2020_);
lean_dec_ref(v___x_2019_);
v_a_2021_ = lean_array_uget_borrowed(v_as_2011_, v_i_2013_);
if (v_alternate_2010_ == 0)
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2041_ = l_Nat_reprFast(v_b_2014_);
v___x_2042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__0));
v___x_2043_ = lean_string_append(v___x_2041_, v___x_2042_);
v___y_2023_ = v___x_2043_;
goto v___jp_2022_;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2044_ = l_Nat_reprFast(v_b_2014_);
v___x_2045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__1));
v___x_2046_ = lean_string_append(v___x_2044_, v___x_2045_);
v___y_2023_ = v___x_2046_;
goto v___jp_2022_;
}
v___jp_2022_:
{
lean_object* v_contents_2024_; lean_object* v___x_2025_; lean_object* v_snd_2026_; size_t v_sz_2027_; size_t v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v_snd_2033_; lean_object* v___x_2034_; lean_object* v_snd_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; size_t v___x_2038_; size_t v___x_2039_; 
v_contents_2024_ = lean_ctor_get(v_a_2021_, 2);
lean_inc_ref(v___y_2023_);
v___x_2025_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v___y_2023_, v_contents_2024_, v_snd_2020_);
v_snd_2026_ = lean_ctor_get(v___x_2025_, 1);
lean_inc(v_snd_2026_);
lean_dec_ref(v___x_2025_);
v_sz_2027_ = lean_array_size(v_contents_2024_);
v___x_2028_ = ((size_t)0ULL);
lean_inc_ref(v_contents_2024_);
v___x_2029_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2027_, v___x_2028_, v_contents_2024_);
v___x_2030_ = lean_string_length(v___y_2023_);
lean_dec_ref(v___y_2023_);
v___x_2031_ = lean_nat_add(v___y_2015_, v___x_2030_);
v___x_2032_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2029_, v___x_2009_, v___x_2031_, v_snd_2026_);
lean_dec(v___x_2031_);
lean_dec_ref(v___x_2029_);
v_snd_2033_ = lean_ctor_get(v___x_2032_, 1);
lean_inc(v_snd_2033_);
lean_dec_ref(v___x_2032_);
v___x_2034_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2033_);
v_snd_2035_ = lean_ctor_get(v___x_2034_, 1);
lean_inc(v_snd_2035_);
lean_dec_ref(v___x_2034_);
v___x_2036_ = lean_unsigned_to_nat(1u);
v___x_2037_ = lean_nat_add(v_b_2014_, v___x_2036_);
lean_dec(v_b_2014_);
v___x_2038_ = ((size_t)1ULL);
v___x_2039_ = lean_usize_add(v_i_2013_, v___x_2038_);
v_i_2013_ = v___x_2039_;
v_b_2014_ = v___x_2037_;
v___y_2016_ = v_snd_2035_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(uint8_t v___x_2047_, lean_object* v_as_2048_, size_t v_sz_2049_, size_t v_i_2050_, lean_object* v_b_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
uint8_t v___x_2054_; 
v___x_2054_ = lean_usize_dec_lt(v_i_2050_, v_sz_2049_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; 
v___x_2055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2055_, 0, v_b_2051_);
lean_ctor_set(v___x_2055_, 1, v___y_2053_);
return v___x_2055_;
}
else
{
lean_object* v___x_2056_; lean_object* v_snd_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v_snd_2060_; lean_object* v_a_2061_; lean_object* v_term_2062_; lean_object* v_desc_2063_; lean_object* v___x_2064_; lean_object* v___y_2066_; lean_object* v___y_2067_; uint8_t v___x_2086_; 
v___x_2056_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_2052_, v___y_2053_);
v_snd_2057_ = lean_ctor_get(v___x_2056_, 1);
lean_inc(v_snd_2057_);
lean_dec_ref(v___x_2056_);
v___x_2058_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4));
v___x_2059_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2058_, v_snd_2057_);
v_snd_2060_ = lean_ctor_get(v___x_2059_, 1);
lean_inc(v_snd_2060_);
lean_dec_ref(v___x_2059_);
v_a_2061_ = lean_array_uget_borrowed(v_as_2048_, v_i_2050_);
v_term_2062_ = lean_ctor_get(v_a_2061_, 2);
v_desc_2063_ = lean_ctor_get(v_a_2061_, 3);
v___x_2064_ = lean_box(0);
v___x_2086_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_term_2062_);
if (v___x_2086_ == 0)
{
v___y_2066_ = v___y_2052_;
v___y_2067_ = v_snd_2060_;
goto v___jp_2065_;
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v_snd_2089_; 
v___x_2087_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2088_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2087_, v_snd_2060_);
v_snd_2089_ = lean_ctor_get(v___x_2088_, 1);
lean_inc(v_snd_2089_);
lean_dec_ref(v___x_2088_);
v___y_2066_ = v___y_2052_;
v___y_2067_ = v_snd_2089_;
goto v___jp_2065_;
}
v___jp_2065_:
{
size_t v_sz_2068_; size_t v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v_snd_2072_; lean_object* v___x_2073_; lean_object* v_snd_2074_; size_t v_sz_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v_snd_2080_; lean_object* v___x_2081_; lean_object* v_snd_2082_; size_t v___x_2083_; size_t v___x_2084_; 
v_sz_2068_ = lean_array_size(v_term_2062_);
v___x_2069_ = ((size_t)0ULL);
lean_inc_ref(v_term_2062_);
v___x_2070_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2068_, v___x_2069_, v_term_2062_);
v___x_2071_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2070_, v___x_2047_, v___y_2066_, v___y_2067_);
lean_dec_ref(v___x_2070_);
v_snd_2072_ = lean_ctor_get(v___x_2071_, 1);
lean_inc(v_snd_2072_);
lean_dec_ref(v___x_2071_);
v___x_2073_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2072_);
v_snd_2074_ = lean_ctor_get(v___x_2073_, 1);
lean_inc(v_snd_2074_);
lean_dec_ref(v___x_2073_);
v_sz_2075_ = lean_array_size(v_desc_2063_);
lean_inc_ref(v_desc_2063_);
v___x_2076_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2075_, v___x_2069_, v_desc_2063_);
v___x_2077_ = lean_unsigned_to_nat(2u);
v___x_2078_ = lean_nat_add(v___y_2066_, v___x_2077_);
v___x_2079_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2076_, v___x_2047_, v___x_2078_, v_snd_2074_);
lean_dec(v___x_2078_);
lean_dec_ref(v___x_2076_);
v_snd_2080_ = lean_ctor_get(v___x_2079_, 1);
lean_inc(v_snd_2080_);
lean_dec_ref(v___x_2079_);
v___x_2081_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2080_);
v_snd_2082_ = lean_ctor_get(v___x_2081_, 1);
lean_inc(v_snd_2082_);
lean_dec_ref(v___x_2081_);
v___x_2083_ = ((size_t)1ULL);
v___x_2084_ = lean_usize_add(v_i_2050_, v___x_2083_);
v_i_2050_ = v___x_2084_;
v_b_2051_ = v___x_2064_;
v___y_2053_ = v_snd_2082_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(lean_object* v_stx_2093_, lean_object* v_next_x3f_2094_, uint8_t v_atLineStart_2095_, uint8_t v_alternate_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_){
_start:
{
lean_object* v___y_2100_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___x_2130_; lean_object* v___x_2131_; uint8_t v___x_2132_; 
lean_inc(v_stx_2093_);
v___x_2130_ = l_Lean_Syntax_getKind(v_stx_2093_);
v___x_2131_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__3));
v___x_2132_ = lean_name_eq(v___x_2130_, v___x_2131_);
lean_dec(v___x_2130_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; 
lean_inc(v_stx_2093_);
v___x_2133_ = l_Lean_Doc_ArgValView_of(v_stx_2093_);
if (lean_obj_tag(v___x_2133_) == 1)
{
lean_object* v_val_2134_; 
lean_dec(v_next_x3f_2094_);
lean_dec(v_stx_2093_);
v_val_2134_ = lean_ctor_get(v___x_2133_, 0);
lean_inc(v_val_2134_);
lean_dec_ref_known(v___x_2133_, 1);
if (lean_obj_tag(v_val_2134_) == 1)
{
lean_object* v_x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v_x_2135_ = lean_ctor_get(v_val_2134_, 0);
lean_inc(v_x_2135_);
lean_dec_ref_known(v_val_2134_, 1);
v___x_2136_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_x_2135_);
v___x_2137_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2136_, v_a_2098_);
lean_dec_ref(v___x_2136_);
return v___x_2137_;
}
else
{
lean_object* v_lit_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
v_lit_2138_ = lean_ctor_get(v_val_2134_, 0);
lean_inc(v_lit_2138_);
lean_dec(v_val_2134_);
v___x_2139_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString(v_lit_2138_);
v___x_2140_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2139_, v_a_2098_);
lean_dec_ref(v___x_2139_);
return v___x_2140_;
}
}
else
{
lean_object* v___x_2141_; 
lean_dec(v___x_2133_);
lean_inc(v_stx_2093_);
v___x_2141_ = l_Lean_Doc_ArgView_of(v_stx_2093_);
if (lean_obj_tag(v___x_2141_) == 1)
{
lean_object* v_val_2142_; 
lean_dec(v_next_x3f_2094_);
lean_dec(v_stx_2093_);
v_val_2142_ = lean_ctor_get(v___x_2141_, 0);
lean_inc(v_val_2142_);
lean_dec_ref_known(v___x_2141_, 1);
switch(lean_obj_tag(v_val_2142_))
{
case 0:
{
lean_object* v_val_2143_; lean_object* v___x_2144_; 
v_val_2143_ = lean_ctor_get(v_val_2142_, 1);
lean_inc(v_val_2143_);
lean_dec_ref_known(v_val_2142_, 2);
v___x_2144_ = lean_box(0);
v_stx_2093_ = v_val_2143_;
v_next_x3f_2094_ = v___x_2144_;
v_atLineStart_2095_ = v___x_2132_;
v_alternate_2096_ = v___x_2132_;
goto _start;
}
case 1:
{
lean_object* v_name_2146_; lean_object* v_val_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v_snd_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v_snd_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v_snd_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v_snd_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v_name_2146_ = lean_ctor_get(v_val_2142_, 2);
lean_inc(v_name_2146_);
v_val_2147_ = lean_ctor_get(v_val_2142_, 4);
lean_inc(v_val_2147_);
lean_dec_ref_known(v_val_2142_, 5);
v___x_2148_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0));
v___x_2149_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2148_, v_a_2098_);
v_snd_2150_ = lean_ctor_get(v___x_2149_, 1);
lean_inc(v_snd_2150_);
lean_dec_ref(v___x_2149_);
v___x_2151_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2146_);
v___x_2152_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2151_, v_snd_2150_);
lean_dec_ref(v___x_2151_);
v_snd_2153_ = lean_ctor_get(v___x_2152_, 1);
lean_inc(v_snd_2153_);
lean_dec_ref(v___x_2152_);
v___x_2154_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__4));
v___x_2155_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2154_, v_snd_2153_);
v_snd_2156_ = lean_ctor_get(v___x_2155_, 1);
lean_inc(v_snd_2156_);
lean_dec_ref(v___x_2155_);
v___x_2157_ = lean_box(0);
v___x_2158_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_val_2147_, v___x_2157_, v___x_2132_, v___x_2132_, v_a_2097_, v_snd_2156_);
v_snd_2159_ = lean_ctor_get(v___x_2158_, 1);
lean_inc(v_snd_2159_);
lean_dec_ref(v___x_2158_);
v___x_2160_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_2161_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2160_, v_snd_2159_);
return v___x_2161_;
}
case 2:
{
lean_object* v_name_2162_; uint8_t v_isOn_2163_; lean_object* v___y_2165_; 
v_name_2162_ = lean_ctor_get(v_val_2142_, 2);
lean_inc(v_name_2162_);
v_isOn_2163_ = lean_ctor_get_uint8(v_val_2142_, sizeof(void*)*3);
lean_dec_ref_known(v_val_2142_, 3);
if (v_isOn_2163_ == 0)
{
lean_object* v___x_2170_; 
v___x_2170_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7));
v___y_2165_ = v___x_2170_;
goto v___jp_2164_;
}
else
{
lean_object* v___x_2171_; 
v___x_2171_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5));
v___y_2165_ = v___x_2171_;
goto v___jp_2164_;
}
v___jp_2164_:
{
lean_object* v___x_2166_; lean_object* v_snd_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2166_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2165_, v_a_2098_);
v_snd_2167_ = lean_ctor_get(v___x_2166_, 1);
lean_inc(v_snd_2167_);
lean_dec_ref(v___x_2166_);
v___x_2168_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2162_);
v___x_2169_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2168_, v_snd_2167_);
lean_dec_ref(v___x_2168_);
return v___x_2169_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2172_; 
lean_dec(v___x_2141_);
lean_inc(v_stx_2093_);
v___x_2172_ = l_Lean_Doc_LinkTargetView_of(v_stx_2093_);
if (lean_obj_tag(v___x_2172_) == 1)
{
lean_object* v_val_2173_; lean_object* v___x_2174_; 
lean_dec(v_next_x3f_2094_);
lean_dec(v_stx_2093_);
v_val_2173_ = lean_ctor_get(v___x_2172_, 0);
lean_inc(v_val_2173_);
lean_dec_ref_known(v___x_2172_, 1);
v___x_2174_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_val_2173_, v_a_2098_);
lean_dec(v_val_2173_);
return v___x_2174_;
}
else
{
lean_object* v___x_2175_; 
lean_dec(v___x_2172_);
lean_inc(v_stx_2093_);
v___x_2175_ = l_Lean_Doc_InlineView_of(v_stx_2093_);
if (lean_obj_tag(v___x_2175_) == 1)
{
lean_object* v_val_2176_; 
lean_dec(v_stx_2093_);
v_val_2176_ = lean_ctor_get(v___x_2175_, 0);
lean_inc(v_val_2176_);
lean_dec_ref_known(v___x_2175_, 1);
switch(lean_obj_tag(v_val_2176_))
{
case 0:
{
lean_object* v_view_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
lean_dec(v_next_x3f_2094_);
v_view_2177_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2177_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2178_ = l_Lean_Doc_TextView_getVersoText(v_view_2177_);
lean_dec_ref(v_view_2177_);
v___x_2179_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v_atLineStart_2095_, v___x_2178_);
v___x_2180_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2179_, v_a_2098_);
lean_dec_ref(v___x_2179_);
return v___x_2180_;
}
case 1:
{
lean_object* v_view_2181_; lean_object* v_content_2182_; uint32_t v___x_2183_; lean_object* v___x_2184_; 
lean_dec(v_next_x3f_2094_);
v_view_2181_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2181_);
lean_dec_ref_known(v_val_2176_, 1);
v_content_2182_ = lean_ctor_get(v_view_2181_, 2);
lean_inc_ref(v_content_2182_);
lean_dec_ref(v_view_2181_);
v___x_2183_ = 95;
v___x_2184_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v___x_2183_, v_content_2182_, v_a_2097_, v_a_2098_);
return v___x_2184_;
}
case 2:
{
lean_object* v_view_2185_; lean_object* v_content_2186_; uint32_t v___x_2187_; lean_object* v___x_2188_; 
lean_dec(v_next_x3f_2094_);
v_view_2185_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2185_);
lean_dec_ref_known(v_val_2176_, 1);
v_content_2186_ = lean_ctor_get(v_view_2185_, 2);
lean_inc_ref(v_content_2186_);
lean_dec_ref(v_view_2185_);
v___x_2187_ = 42;
v___x_2188_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v___x_2187_, v_content_2186_, v_a_2097_, v_a_2098_);
return v___x_2188_;
}
case 3:
{
lean_object* v_view_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
lean_dec(v_next_x3f_2094_);
v_view_2189_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2189_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2190_ = l_Lean_Doc_CodeView_getVersoCode(v_view_2189_);
lean_dec_ref(v_view_2189_);
v___x_2191_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(v___x_2190_);
v___x_2192_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2191_, v_a_2098_);
lean_dec_ref(v___x_2191_);
return v___x_2192_;
}
case 4:
{
lean_object* v_view_2193_; lean_object* v___y_2195_; uint8_t v_mode_2201_; 
lean_dec(v_next_x3f_2094_);
v_view_2193_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2193_);
lean_dec_ref_known(v_val_2176_, 1);
v_mode_2201_ = lean_ctor_get_uint8(v_view_2193_, sizeof(void*)*3);
if (v_mode_2201_ == 0)
{
lean_object* v___x_2202_; 
v___x_2202_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__5));
v___y_2195_ = v___x_2202_;
goto v___jp_2194_;
}
else
{
lean_object* v___x_2203_; 
v___x_2203_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__6));
v___y_2195_ = v___x_2203_;
goto v___jp_2194_;
}
v___jp_2194_:
{
lean_object* v___x_2196_; lean_object* v_snd_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2196_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2195_, v_a_2098_);
v_snd_2197_ = lean_ctor_get(v___x_2196_, 1);
lean_inc(v_snd_2197_);
lean_dec_ref(v___x_2196_);
v___x_2198_ = l_Lean_Doc_MathView_getVersoCode(v_view_2193_);
lean_dec_ref(v_view_2193_);
v___x_2199_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(v___x_2198_);
v___x_2200_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2199_, v_snd_2197_);
lean_dec_ref(v___x_2199_);
return v___x_2200_;
}
}
case 5:
{
lean_object* v_view_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v_snd_2207_; lean_object* v_content_2208_; lean_object* v_target_2209_; size_t v_sz_2210_; size_t v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v_snd_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v_snd_2217_; lean_object* v___x_2218_; 
lean_dec(v_next_x3f_2094_);
v_view_2204_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2204_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2205_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2206_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2205_, v_a_2098_);
v_snd_2207_ = lean_ctor_get(v___x_2206_, 1);
lean_inc(v_snd_2207_);
lean_dec_ref(v___x_2206_);
v_content_2208_ = lean_ctor_get(v_view_2204_, 2);
lean_inc_ref(v_content_2208_);
v_target_2209_ = lean_ctor_get(v_view_2204_, 4);
lean_inc_ref(v_target_2209_);
lean_dec_ref(v_view_2204_);
v_sz_2210_ = lean_array_size(v_content_2208_);
v___x_2211_ = ((size_t)0ULL);
v___x_2212_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2210_, v___x_2211_, v_content_2208_);
v___x_2213_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2212_, v___x_2132_, v_a_2097_, v_snd_2207_);
lean_dec_ref(v___x_2212_);
v_snd_2214_ = lean_ctor_get(v___x_2213_, 1);
lean_inc(v_snd_2214_);
lean_dec_ref(v___x_2213_);
v___x_2215_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2216_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2215_, v_snd_2214_);
v_snd_2217_ = lean_ctor_get(v___x_2216_, 1);
lean_inc(v_snd_2217_);
lean_dec_ref(v___x_2216_);
v___x_2218_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_target_2209_, v_snd_2217_);
lean_dec_ref(v_target_2209_);
return v___x_2218_;
}
case 6:
{
lean_object* v_view_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v_snd_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v_snd_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v_snd_2229_; lean_object* v_target_2230_; lean_object* v___x_2231_; 
lean_dec(v_next_x3f_2094_);
v_view_2219_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2219_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2220_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__7));
v___x_2221_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2220_, v_a_2098_);
v_snd_2222_ = lean_ctor_get(v___x_2221_, 1);
lean_inc(v_snd_2222_);
lean_dec_ref(v___x_2221_);
v___x_2223_ = l_Lean_Doc_ImageView_getAlt(v_view_2219_);
v___x_2224_ = l_Lean_Doc_escapeVersoImageAlt(v___x_2223_);
lean_dec_ref(v___x_2223_);
v___x_2225_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2224_, v_snd_2222_);
lean_dec_ref(v___x_2224_);
v_snd_2226_ = lean_ctor_get(v___x_2225_, 1);
lean_inc(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v___x_2227_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2228_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2227_, v_snd_2226_);
v_snd_2229_ = lean_ctor_get(v___x_2228_, 1);
lean_inc(v_snd_2229_);
lean_dec_ref(v___x_2228_);
v_target_2230_ = lean_ctor_get(v_view_2219_, 4);
lean_inc_ref(v_target_2230_);
lean_dec_ref(v_view_2219_);
v___x_2231_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_target_2230_, v_snd_2229_);
lean_dec_ref(v_target_2230_);
return v___x_2231_;
}
case 7:
{
lean_object* v_view_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v_snd_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v_snd_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
lean_dec(v_next_x3f_2094_);
v_view_2232_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2232_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2233_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8));
v___x_2234_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2233_, v_a_2098_);
v_snd_2235_ = lean_ctor_get(v___x_2234_, 1);
lean_inc(v_snd_2235_);
lean_dec_ref(v___x_2234_);
v___x_2236_ = l_Lean_Doc_FootnoteView_getName(v_view_2232_);
lean_dec_ref(v_view_2232_);
v___x_2237_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2236_, v_snd_2235_);
lean_dec_ref(v___x_2236_);
v_snd_2238_ = lean_ctor_get(v___x_2237_, 1);
lean_inc(v_snd_2238_);
lean_dec_ref(v___x_2237_);
v___x_2239_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2240_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2239_, v_snd_2238_);
return v___x_2240_;
}
case 8:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; 
lean_dec_ref_known(v_val_2176_, 1);
lean_dec(v_next_x3f_2094_);
v___x_2241_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2242_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2241_, v_a_2098_);
return v___x_2242_;
}
case 9:
{
lean_object* v_view_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v_snd_2246_; lean_object* v_name_2247_; lean_object* v_args_2248_; lean_object* v_content_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v_snd_2252_; lean_object* v___x_2253_; size_t v_sz_2254_; size_t v___x_2255_; lean_object* v___x_2256_; lean_object* v_snd_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v_snd_2260_; lean_object* v___x_2271_; 
v_view_2243_ = lean_ctor_get(v_val_2176_, 0);
lean_inc_ref(v_view_2243_);
lean_dec_ref_known(v_val_2176_, 1);
v___x_2244_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9));
v___x_2245_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2244_, v_a_2098_);
v_snd_2246_ = lean_ctor_get(v___x_2245_, 1);
lean_inc(v_snd_2246_);
lean_dec_ref(v___x_2245_);
v_name_2247_ = lean_ctor_get(v_view_2243_, 2);
lean_inc(v_name_2247_);
v_args_2248_ = lean_ctor_get(v_view_2243_, 3);
lean_inc_ref(v_args_2248_);
v_content_2249_ = lean_ctor_get(v_view_2243_, 6);
lean_inc_ref(v_content_2249_);
lean_dec_ref(v_view_2243_);
v___x_2250_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2247_);
v___x_2251_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2250_, v_snd_2246_);
lean_dec_ref(v___x_2250_);
v_snd_2252_ = lean_ctor_get(v___x_2251_, 1);
lean_inc(v_snd_2252_);
lean_dec_ref(v___x_2251_);
v___x_2253_ = lean_box(0);
v_sz_2254_ = lean_array_size(v_args_2248_);
v___x_2255_ = ((size_t)0ULL);
v___x_2256_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2132_, v_args_2248_, v_sz_2254_, v___x_2255_, v___x_2253_, v_a_2097_, v_snd_2252_);
lean_dec_ref(v_args_2248_);
v_snd_2257_ = lean_ctor_get(v___x_2256_, 1);
lean_inc(v_snd_2257_);
lean_dec_ref(v___x_2256_);
v___x_2258_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10));
v___x_2259_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2258_, v_snd_2257_);
v_snd_2260_ = lean_ctor_get(v___x_2259_, 1);
lean_inc(v_snd_2260_);
lean_dec_ref(v___x_2259_);
v___x_2271_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_content_2249_);
if (lean_obj_tag(v___x_2271_) == 1)
{
lean_object* v_val_2272_; uint8_t v___x_2273_; 
v_val_2272_ = lean_ctor_get(v___x_2271_, 0);
lean_inc(v_val_2272_);
lean_dec_ref_known(v___x_2271_, 1);
v___x_2273_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(v_val_2272_, v_next_x3f_2094_);
if (v___x_2273_ == 0)
{
size_t v_sz_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v_sz_2274_ = lean_array_size(v_content_2249_);
v___x_2275_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2274_, v___x_2255_, v_content_2249_);
v___x_2276_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2275_, v___x_2273_, v_a_2097_, v_snd_2260_);
lean_dec_ref(v___x_2275_);
return v___x_2276_;
}
else
{
goto v___jp_2261_;
}
}
else
{
lean_dec(v___x_2271_);
lean_dec(v_next_x3f_2094_);
goto v___jp_2261_;
}
v___jp_2261_:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v_snd_2264_; size_t v_sz_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v_snd_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2262_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2263_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2262_, v_snd_2260_);
v_snd_2264_ = lean_ctor_get(v___x_2263_, 1);
lean_inc(v_snd_2264_);
lean_dec_ref(v___x_2263_);
v_sz_2265_ = lean_array_size(v_content_2249_);
v___x_2266_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2265_, v___x_2255_, v_content_2249_);
v___x_2267_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2266_, v___x_2132_, v_a_2097_, v_snd_2264_);
lean_dec_ref(v___x_2266_);
v_snd_2268_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_snd_2268_);
lean_dec_ref(v___x_2267_);
v___x_2269_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2270_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2269_, v_snd_2268_);
return v___x_2270_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2277_; 
lean_dec(v___x_2175_);
lean_dec(v_next_x3f_2094_);
lean_inc(v_stx_2093_);
v___x_2277_ = l_Lean_Doc_BlockView_of(v_stx_2093_);
if (lean_obj_tag(v___x_2277_) == 1)
{
lean_object* v_val_2278_; 
v_val_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_val_2278_);
lean_dec_ref_known(v___x_2277_, 1);
switch(lean_obj_tag(v_val_2278_))
{
case 0:
{
lean_object* v_view_2279_; lean_object* v_content_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
lean_dec(v_stx_2093_);
v_view_2279_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2279_);
lean_dec_ref_known(v_val_2278_, 1);
v_content_2280_ = lean_ctor_get(v_view_2279_, 1);
lean_inc_ref(v_content_2280_);
lean_dec_ref(v_view_2279_);
v___x_2281_ = lean_unsigned_to_nat(0u);
v___x_2282_ = lean_array_get_size(v_content_2280_);
v___x_2283_ = lean_nat_dec_lt(v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_dec_ref(v_content_2280_);
goto v___jp_2127_;
}
else
{
if (v___x_2283_ == 0)
{
lean_dec_ref(v_content_2280_);
goto v___jp_2127_;
}
else
{
size_t v___x_2284_; size_t v___x_2285_; uint8_t v___x_2286_; lean_object* v___y_2288_; lean_object* v___y_2289_; 
v___x_2284_ = ((size_t)0ULL);
v___x_2285_ = lean_usize_of_nat(v___x_2282_);
v___x_2286_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(v___x_2132_, v_content_2280_, v___x_2284_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_dec_ref(v_content_2280_);
goto v___jp_2127_;
}
else
{
lean_object* v___x_2295_; lean_object* v_snd_2296_; 
v___x_2295_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2296_ = lean_ctor_get(v___x_2295_, 1);
lean_inc(v_snd_2296_);
lean_dec_ref(v___x_2295_);
if (v___x_2283_ == 0)
{
goto v___jp_2297_;
}
else
{
if (v___x_2283_ == 0)
{
goto v___jp_2297_;
}
else
{
uint8_t v___x_2301_; 
v___x_2301_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(v___x_2286_, v___x_2132_, v_content_2280_, v___x_2284_, v___x_2285_);
if (v___x_2301_ == 0)
{
goto v___jp_2297_;
}
else
{
v___y_2288_ = v_a_2097_;
v___y_2289_ = v_snd_2296_;
goto v___jp_2287_;
}
}
}
v___jp_2297_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v_snd_2300_; 
v___x_2298_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2299_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2298_, v_snd_2296_);
v_snd_2300_ = lean_ctor_get(v___x_2299_, 1);
lean_inc(v_snd_2300_);
lean_dec_ref(v___x_2299_);
v___y_2288_ = v_a_2097_;
v___y_2289_ = v_snd_2300_;
goto v___jp_2287_;
}
}
v___jp_2287_:
{
size_t v_sz_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v_snd_2293_; lean_object* v___x_2294_; 
v_sz_2290_ = lean_array_size(v_content_2280_);
v___x_2291_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2290_, v___x_2284_, v_content_2280_);
v___x_2292_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2291_, v___x_2286_, v___y_2288_, v___y_2289_);
lean_dec_ref(v___x_2291_);
v_snd_2293_ = lean_ctor_get(v___x_2292_, 1);
lean_inc(v_snd_2293_);
lean_dec_ref(v___x_2292_);
v___x_2294_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2293_);
return v___x_2294_;
}
}
}
}
case 1:
{
lean_object* v_view_2302_; lean_object* v___y_2304_; 
lean_dec(v_stx_2093_);
v_view_2302_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2302_);
lean_dec_ref_known(v_val_2278_, 1);
if (v_alternate_2096_ == 0)
{
lean_object* v___x_2312_; 
v___x_2312_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__11));
v___y_2304_ = v___x_2312_;
goto v___jp_2303_;
}
else
{
lean_object* v___x_2313_; 
v___x_2313_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8));
v___y_2304_ = v___x_2313_;
goto v___jp_2303_;
}
v___jp_2303_:
{
lean_object* v_items_2305_; lean_object* v___x_2306_; size_t v_sz_2307_; size_t v___x_2308_; lean_object* v___x_2309_; lean_object* v_snd_2310_; lean_object* v___x_2311_; 
v_items_2305_ = lean_ctor_get(v_view_2302_, 1);
lean_inc_ref(v_items_2305_);
lean_dec_ref(v_view_2302_);
v___x_2306_ = lean_box(0);
v_sz_2307_ = lean_array_size(v_items_2305_);
v___x_2308_ = ((size_t)0ULL);
lean_inc_ref(v___y_2304_);
v___x_2309_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(v___y_2304_, v___x_2132_, v_items_2305_, v_sz_2307_, v___x_2308_, v___x_2306_, v_a_2097_, v_a_2098_);
lean_dec_ref(v_items_2305_);
v_snd_2310_ = lean_ctor_get(v___x_2309_, 1);
lean_inc(v_snd_2310_);
lean_dec_ref(v___x_2309_);
v___x_2311_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2310_);
return v___x_2311_;
}
}
case 2:
{
lean_object* v_view_2314_; lean_object* v_start_2315_; lean_object* v_items_2316_; size_t v_sz_2317_; size_t v___x_2318_; lean_object* v___x_2319_; lean_object* v_snd_2320_; lean_object* v___x_2321_; 
lean_dec(v_stx_2093_);
v_view_2314_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2314_);
lean_dec_ref_known(v_val_2278_, 1);
v_start_2315_ = lean_ctor_get(v_view_2314_, 1);
lean_inc(v_start_2315_);
v_items_2316_ = lean_ctor_get(v_view_2314_, 2);
lean_inc_ref(v_items_2316_);
lean_dec_ref(v_view_2314_);
v_sz_2317_ = lean_array_size(v_items_2316_);
v___x_2318_ = ((size_t)0ULL);
v___x_2319_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(v___x_2132_, v_alternate_2096_, v_items_2316_, v_sz_2317_, v___x_2318_, v_start_2315_, v_a_2097_, v_a_2098_);
lean_dec_ref(v_items_2316_);
v_snd_2320_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_snd_2320_);
lean_dec_ref(v___x_2319_);
v___x_2321_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2320_);
return v___x_2321_;
}
case 3:
{
lean_object* v_view_2322_; lean_object* v_items_2323_; lean_object* v___x_2324_; size_t v_sz_2325_; size_t v___x_2326_; lean_object* v___x_2327_; lean_object* v_snd_2328_; lean_object* v___x_2329_; 
lean_dec(v_stx_2093_);
v_view_2322_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2322_);
lean_dec_ref_known(v_val_2278_, 1);
v_items_2323_ = lean_ctor_get(v_view_2322_, 1);
lean_inc_ref(v_items_2323_);
lean_dec_ref(v_view_2322_);
v___x_2324_ = lean_box(0);
v_sz_2325_ = lean_array_size(v_items_2323_);
v___x_2326_ = ((size_t)0ULL);
v___x_2327_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(v___x_2132_, v_items_2323_, v_sz_2325_, v___x_2326_, v___x_2324_, v_a_2097_, v_a_2098_);
lean_dec_ref(v_items_2323_);
v_snd_2328_ = lean_ctor_get(v___x_2327_, 1);
lean_inc(v_snd_2328_);
lean_dec_ref(v___x_2327_);
v___x_2329_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2328_);
return v___x_2329_;
}
case 4:
{
lean_object* v_view_2330_; lean_object* v___x_2331_; lean_object* v_snd_2332_; lean_object* v_content_2333_; lean_object* v___y_2335_; lean_object* v___x_2346_; lean_object* v___x_2347_; uint8_t v___x_2348_; 
lean_dec(v_stx_2093_);
v_view_2330_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2330_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2331_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2332_ = lean_ctor_get(v___x_2331_, 1);
lean_inc(v_snd_2332_);
lean_dec_ref(v___x_2331_);
v_content_2333_ = lean_ctor_get(v_view_2330_, 2);
lean_inc_ref(v_content_2333_);
lean_dec_ref(v_view_2330_);
v___x_2346_ = lean_array_get_size(v_content_2333_);
v___x_2347_ = lean_unsigned_to_nat(0u);
v___x_2348_ = lean_nat_dec_eq(v___x_2346_, v___x_2347_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2349_; 
v___x_2349_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__12));
v___y_2335_ = v___x_2349_;
goto v___jp_2334_;
}
else
{
lean_object* v___x_2350_; 
v___x_2350_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9));
v___y_2335_ = v___x_2350_;
goto v___jp_2334_;
}
v___jp_2334_:
{
lean_object* v___x_2336_; lean_object* v_snd_2337_; size_t v_sz_2338_; size_t v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v_snd_2344_; lean_object* v___x_2345_; 
v___x_2336_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2335_, v_snd_2332_);
v_snd_2337_ = lean_ctor_get(v___x_2336_, 1);
lean_inc(v_snd_2337_);
lean_dec_ref(v___x_2336_);
v_sz_2338_ = lean_array_size(v_content_2333_);
v___x_2339_ = ((size_t)0ULL);
v___x_2340_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2338_, v___x_2339_, v_content_2333_);
v___x_2341_ = lean_unsigned_to_nat(2u);
v___x_2342_ = lean_nat_add(v_a_2097_, v___x_2341_);
v___x_2343_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2340_, v___x_2132_, v___x_2342_, v_snd_2337_);
lean_dec(v___x_2342_);
lean_dec_ref(v___x_2340_);
v_snd_2344_ = lean_ctor_get(v___x_2343_, 1);
lean_inc(v_snd_2344_);
lean_dec_ref(v___x_2343_);
v___x_2345_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2344_);
return v___x_2345_;
}
}
case 5:
{
lean_object* v_view_2351_; lean_object* v___x_2352_; lean_object* v_snd_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2378_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; 
lean_dec(v_stx_2093_);
v_view_2351_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2351_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2352_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2353_ = lean_ctor_get(v___x_2352_, 1);
lean_inc(v_snd_2353_);
lean_dec_ref(v___x_2352_);
v___x_2354_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2355_ = lean_unsigned_to_nat(3u);
v___x_2356_ = l_Lean_Doc_CodeBlockView_getVersoCodeBlock(v_view_2351_);
v___x_2394_ = l_Lean_Doc_longestBacktickRun(v___x_2356_);
v___x_2395_ = lean_unsigned_to_nat(1u);
v___x_2396_ = lean_nat_add(v___x_2394_, v___x_2395_);
lean_dec(v___x_2394_);
v___x_2397_ = lean_nat_dec_le(v___x_2355_, v___x_2396_);
if (v___x_2397_ == 0)
{
lean_dec(v___x_2396_);
v___y_2378_ = v___x_2355_;
goto v___jp_2377_;
}
else
{
v___y_2378_ = v___x_2396_;
goto v___jp_2377_;
}
v___jp_2357_:
{
lean_object* v___x_2362_; 
v___x_2362_ = lean_string_append(v___x_2356_, v___y_2361_);
v___y_2109_ = v___y_2358_;
v___y_2110_ = v___y_2359_;
v___y_2111_ = v___y_2360_;
v___y_2112_ = v___y_2361_;
v___y_2113_ = v___x_2362_;
goto v___jp_2108_;
}
v___jp_2363_:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v_snd_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v___x_2372_; 
v___x_2367_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2368_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2367_, v___y_2366_);
v_snd_2369_ = lean_ctor_get(v___x_2368_, 1);
lean_inc(v_snd_2369_);
lean_dec_ref(v___x_2368_);
v___x_2370_ = lean_string_utf8_byte_size(v___x_2356_);
v___x_2371_ = lean_unsigned_to_nat(0u);
v___x_2372_ = lean_nat_dec_eq(v___x_2370_, v___x_2371_);
if (v___x_2372_ == 0)
{
lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2373_ = lean_unsigned_to_nat(1u);
v___x_2374_ = lean_nat_dec_le(v___x_2373_, v___x_2370_);
if (v___x_2374_ == 0)
{
v___y_2358_ = v___y_2365_;
v___y_2359_ = v_snd_2369_;
v___y_2360_ = v___y_2364_;
v___y_2361_ = v___x_2367_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2375_; uint8_t v___x_2376_; 
v___x_2375_ = lean_nat_sub(v___x_2370_, v___x_2373_);
v___x_2376_ = lean_string_memcmp(v___x_2356_, v___x_2367_, v___x_2375_, v___x_2371_, v___x_2373_);
lean_dec(v___x_2375_);
if (v___x_2376_ == 0)
{
v___y_2358_ = v___y_2365_;
v___y_2359_ = v_snd_2369_;
v___y_2360_ = v___y_2364_;
v___y_2361_ = v___x_2367_;
goto v___jp_2357_;
}
else
{
v___y_2109_ = v___y_2365_;
v___y_2110_ = v_snd_2369_;
v___y_2111_ = v___y_2364_;
v___y_2112_ = v___x_2367_;
v___y_2113_ = v___x_2356_;
goto v___jp_2108_;
}
}
}
else
{
v___y_2109_ = v___y_2365_;
v___y_2110_ = v_snd_2369_;
v___y_2111_ = v___y_2364_;
v___y_2112_ = v___x_2367_;
v___y_2113_ = v___x_2356_;
goto v___jp_2108_;
}
}
v___jp_2377_:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v_name_x3f_2381_; 
v___x_2379_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(v___y_2378_, v___x_2354_);
v___x_2380_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2379_, v_snd_2353_);
v_name_x3f_2381_ = lean_ctor_get(v_view_2351_, 2);
lean_inc(v_name_x3f_2381_);
if (lean_obj_tag(v_name_x3f_2381_) == 1)
{
lean_object* v_snd_2382_; lean_object* v_args_2383_; lean_object* v_val_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v_snd_2387_; lean_object* v___x_2388_; size_t v_sz_2389_; size_t v___x_2390_; lean_object* v___x_2391_; lean_object* v_snd_2392_; 
v_snd_2382_ = lean_ctor_get(v___x_2380_, 1);
lean_inc(v_snd_2382_);
lean_dec_ref(v___x_2380_);
v_args_2383_ = lean_ctor_get(v_view_2351_, 3);
lean_inc_ref(v_args_2383_);
lean_dec_ref(v_view_2351_);
v_val_2384_ = lean_ctor_get(v_name_x3f_2381_, 0);
lean_inc(v_val_2384_);
lean_dec_ref_known(v_name_x3f_2381_, 1);
v___x_2385_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_val_2384_);
v___x_2386_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2385_, v_snd_2382_);
lean_dec_ref(v___x_2385_);
v_snd_2387_ = lean_ctor_get(v___x_2386_, 1);
lean_inc(v_snd_2387_);
lean_dec_ref(v___x_2386_);
v___x_2388_ = lean_box(0);
v_sz_2389_ = lean_array_size(v_args_2383_);
v___x_2390_ = ((size_t)0ULL);
v___x_2391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2132_, v_args_2383_, v_sz_2389_, v___x_2390_, v___x_2388_, v_a_2097_, v_snd_2387_);
lean_dec_ref(v_args_2383_);
v_snd_2392_ = lean_ctor_get(v___x_2391_, 1);
lean_inc(v_snd_2392_);
lean_dec_ref(v___x_2391_);
v___y_2364_ = v___x_2379_;
v___y_2365_ = v_a_2097_;
v___y_2366_ = v_snd_2392_;
goto v___jp_2363_;
}
else
{
lean_object* v_snd_2393_; 
lean_dec(v_name_x3f_2381_);
lean_dec_ref(v_view_2351_);
v_snd_2393_ = lean_ctor_get(v___x_2380_, 1);
lean_inc(v_snd_2393_);
lean_dec_ref(v___x_2380_);
v___y_2364_ = v___x_2379_;
v___y_2365_ = v_a_2097_;
v___y_2366_ = v_snd_2393_;
goto v___jp_2363_;
}
}
}
case 6:
{
lean_object* v_view_2398_; lean_object* v___x_2399_; lean_object* v_snd_2400_; lean_object* v_name_2401_; lean_object* v_args_2402_; lean_object* v_content_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v_snd_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v_snd_2411_; lean_object* v___x_2412_; size_t v_sz_2413_; size_t v___x_2414_; lean_object* v___x_2415_; lean_object* v_snd_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v_snd_2419_; size_t v_sz_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v_snd_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v_snd_2426_; lean_object* v___x_2427_; lean_object* v_snd_2428_; lean_object* v___x_2429_; 
lean_dec(v_stx_2093_);
v_view_2398_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2398_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2399_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2400_ = lean_ctor_get(v___x_2399_, 1);
lean_inc(v_snd_2400_);
lean_dec_ref(v___x_2399_);
v_name_2401_ = lean_ctor_get(v_view_2398_, 2);
lean_inc(v_name_2401_);
v_args_2402_ = lean_ctor_get(v_view_2398_, 3);
lean_inc_ref(v_args_2402_);
v_content_2403_ = lean_ctor_get(v_view_2398_, 4);
lean_inc_ref(v_content_2403_);
lean_dec_ref(v_view_2398_);
v___x_2404_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2405_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(v_content_2403_);
v___x_2406_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__12(v___x_2405_, v___x_2404_);
v___x_2407_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2406_, v_snd_2400_);
v_snd_2408_ = lean_ctor_get(v___x_2407_, 1);
lean_inc(v_snd_2408_);
lean_dec_ref(v___x_2407_);
v___x_2409_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2401_);
v___x_2410_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2409_, v_snd_2408_);
lean_dec_ref(v___x_2409_);
v_snd_2411_ = lean_ctor_get(v___x_2410_, 1);
lean_inc(v_snd_2411_);
lean_dec_ref(v___x_2410_);
v___x_2412_ = lean_box(0);
v_sz_2413_ = lean_array_size(v_args_2402_);
v___x_2414_ = ((size_t)0ULL);
v___x_2415_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2132_, v_args_2402_, v_sz_2413_, v___x_2414_, v___x_2412_, v_a_2097_, v_snd_2411_);
lean_dec_ref(v_args_2402_);
v_snd_2416_ = lean_ctor_get(v___x_2415_, 1);
lean_inc(v_snd_2416_);
lean_dec_ref(v___x_2415_);
v___x_2417_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2418_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2417_, v_snd_2416_);
v_snd_2419_ = lean_ctor_get(v___x_2418_, 1);
lean_inc(v_snd_2419_);
lean_dec_ref(v___x_2418_);
v_sz_2420_ = lean_array_size(v_content_2403_);
v___x_2421_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2420_, v___x_2414_, v_content_2403_);
v___x_2422_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2421_, v___x_2132_, v_a_2097_, v_snd_2419_);
lean_dec_ref(v___x_2421_);
v_snd_2423_ = lean_ctor_get(v___x_2422_, 1);
lean_inc(v_snd_2423_);
lean_dec_ref(v___x_2422_);
lean_inc(v_a_2097_);
v___x_2424_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_a_2097_, v___x_2404_);
v___x_2425_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2424_, v_snd_2423_);
lean_dec_ref(v___x_2424_);
v_snd_2426_ = lean_ctor_get(v___x_2425_, 1);
lean_inc(v_snd_2426_);
lean_dec_ref(v___x_2425_);
v___x_2427_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2406_, v_snd_2426_);
lean_dec_ref(v___x_2406_);
v_snd_2428_ = lean_ctor_get(v___x_2427_, 1);
lean_inc(v_snd_2428_);
lean_dec_ref(v___x_2427_);
v___x_2429_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2428_);
return v___x_2429_;
}
case 7:
{
lean_object* v_view_2430_; lean_object* v___x_2431_; lean_object* v_snd_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v_snd_2435_; lean_object* v_name_2436_; lean_object* v_args_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v_snd_2440_; lean_object* v___x_2441_; size_t v_sz_2442_; size_t v___x_2443_; lean_object* v___x_2444_; lean_object* v_snd_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v_snd_2448_; lean_object* v___x_2449_; 
lean_dec(v_stx_2093_);
v_view_2430_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2430_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2431_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2432_ = lean_ctor_get(v___x_2431_, 1);
lean_inc(v_snd_2432_);
lean_dec_ref(v___x_2431_);
v___x_2433_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9));
v___x_2434_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2433_, v_snd_2432_);
v_snd_2435_ = lean_ctor_get(v___x_2434_, 1);
lean_inc(v_snd_2435_);
lean_dec_ref(v___x_2434_);
v_name_2436_ = lean_ctor_get(v_view_2430_, 2);
lean_inc(v_name_2436_);
v_args_2437_ = lean_ctor_get(v_view_2430_, 3);
lean_inc_ref(v_args_2437_);
lean_dec_ref(v_view_2430_);
v___x_2438_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2436_);
v___x_2439_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2438_, v_snd_2435_);
lean_dec_ref(v___x_2438_);
v_snd_2440_ = lean_ctor_get(v___x_2439_, 1);
lean_inc(v_snd_2440_);
lean_dec_ref(v___x_2439_);
v___x_2441_ = lean_box(0);
v_sz_2442_ = lean_array_size(v_args_2437_);
v___x_2443_ = ((size_t)0ULL);
v___x_2444_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2132_, v_args_2437_, v_sz_2442_, v___x_2443_, v___x_2441_, v_a_2097_, v_snd_2440_);
lean_dec_ref(v_args_2437_);
v_snd_2445_ = lean_ctor_get(v___x_2444_, 1);
lean_inc(v_snd_2445_);
lean_dec_ref(v___x_2444_);
v___x_2446_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10));
v___x_2447_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2446_, v_snd_2445_);
v_snd_2448_ = lean_ctor_get(v___x_2447_, 1);
lean_inc(v_snd_2448_);
lean_dec_ref(v___x_2447_);
v___x_2449_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2448_);
return v___x_2449_;
}
case 8:
{
lean_object* v_view_2450_; lean_object* v___x_2451_; lean_object* v_snd_2452_; lean_object* v_level_2453_; lean_object* v_content_2454_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v_snd_2469_; uint8_t v___x_2470_; 
lean_dec(v_stx_2093_);
v_view_2450_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2450_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2451_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2452_ = lean_ctor_get(v___x_2451_, 1);
lean_inc(v_snd_2452_);
lean_dec_ref(v___x_2451_);
v_level_2453_ = lean_ctor_get(v_view_2450_, 2);
lean_inc(v_level_2453_);
v_content_2454_ = lean_ctor_get(v_view_2450_, 3);
lean_inc_ref(v_content_2454_);
lean_dec_ref(v_view_2450_);
v___x_2464_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10));
v___x_2465_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__13(v_level_2453_, v___x_2464_);
v___x_2466_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2467_ = lean_string_append(v___x_2465_, v___x_2466_);
v___x_2468_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2467_, v_snd_2452_);
lean_dec_ref(v___x_2467_);
v_snd_2469_ = lean_ctor_get(v___x_2468_, 1);
lean_inc(v_snd_2469_);
lean_dec_ref(v___x_2468_);
v___x_2470_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_content_2454_);
if (v___x_2470_ == 0)
{
v___y_2456_ = v_a_2097_;
v___y_2457_ = v_snd_2469_;
goto v___jp_2455_;
}
else
{
lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v_snd_2473_; 
v___x_2471_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2472_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2471_, v_snd_2469_);
v_snd_2473_ = lean_ctor_get(v___x_2472_, 1);
lean_inc(v_snd_2473_);
lean_dec_ref(v___x_2472_);
v___y_2456_ = v_a_2097_;
v___y_2457_ = v_snd_2473_;
goto v___jp_2455_;
}
v___jp_2455_:
{
size_t v_sz_2458_; size_t v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v_snd_2462_; lean_object* v___x_2463_; 
v_sz_2458_ = lean_array_size(v_content_2454_);
v___x_2459_ = ((size_t)0ULL);
v___x_2460_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2458_, v___x_2459_, v_content_2454_);
v___x_2461_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2460_, v___x_2132_, v___y_2456_, v___y_2457_);
lean_dec_ref(v___x_2460_);
v_snd_2462_ = lean_ctor_get(v___x_2461_, 1);
lean_inc(v_snd_2462_);
lean_dec_ref(v___x_2461_);
v___x_2463_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2462_);
return v___x_2463_;
}
}
case 9:
{
lean_object* v_view_2474_; lean_object* v___x_2475_; lean_object* v_snd_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v_snd_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v_snd_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v_snd_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v_snd_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v_snd_2491_; lean_object* v___x_2492_; 
lean_dec(v_stx_2093_);
v_view_2474_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2474_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2475_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2476_ = lean_ctor_get(v___x_2475_, 1);
lean_inc(v_snd_2476_);
lean_dec_ref(v___x_2475_);
v___x_2477_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2478_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2477_, v_snd_2476_);
v_snd_2479_ = lean_ctor_get(v___x_2478_, 1);
lean_inc(v_snd_2479_);
lean_dec_ref(v___x_2478_);
v___x_2480_ = l_Lean_Doc_LinkRefView_getName(v_view_2474_);
v___x_2481_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2480_, v_snd_2479_);
lean_dec_ref(v___x_2480_);
v_snd_2482_ = lean_ctor_get(v___x_2481_, 1);
lean_inc(v_snd_2482_);
lean_dec_ref(v___x_2481_);
v___x_2483_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13));
v___x_2484_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2483_, v_snd_2482_);
v_snd_2485_ = lean_ctor_get(v___x_2484_, 1);
lean_inc(v_snd_2485_);
lean_dec_ref(v___x_2484_);
v___x_2486_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2487_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2486_, v_snd_2485_);
v_snd_2488_ = lean_ctor_get(v___x_2487_, 1);
lean_inc(v_snd_2488_);
lean_dec_ref(v___x_2487_);
v___x_2489_ = l_Lean_Doc_LinkRefView_getUrl(v_view_2474_);
lean_dec_ref(v_view_2474_);
v___x_2490_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2489_, v_snd_2488_);
lean_dec_ref(v___x_2489_);
v_snd_2491_ = lean_ctor_get(v___x_2490_, 1);
lean_inc(v_snd_2491_);
lean_dec_ref(v___x_2490_);
v___x_2492_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2491_);
return v___x_2492_;
}
case 10:
{
lean_object* v_view_2493_; lean_object* v___x_2494_; lean_object* v_snd_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v_snd_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v_snd_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v_snd_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v_snd_2507_; lean_object* v_content_2508_; lean_object* v___y_2510_; lean_object* v___y_2511_; uint8_t v___x_2518_; 
lean_dec(v_stx_2093_);
v_view_2493_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2493_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2494_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2495_ = lean_ctor_get(v___x_2494_, 1);
lean_inc(v_snd_2495_);
lean_dec_ref(v___x_2494_);
v___x_2496_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8));
v___x_2497_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2496_, v_snd_2495_);
v_snd_2498_ = lean_ctor_get(v___x_2497_, 1);
lean_inc(v_snd_2498_);
lean_dec_ref(v___x_2497_);
v___x_2499_ = l_Lean_Doc_FootnoteRefView_getName(v_view_2493_);
v___x_2500_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2499_, v_snd_2498_);
lean_dec_ref(v___x_2499_);
v_snd_2501_ = lean_ctor_get(v___x_2500_, 1);
lean_inc(v_snd_2501_);
lean_dec_ref(v___x_2500_);
v___x_2502_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13));
v___x_2503_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2502_, v_snd_2501_);
v_snd_2504_ = lean_ctor_get(v___x_2503_, 1);
lean_inc(v_snd_2504_);
lean_dec_ref(v___x_2503_);
v___x_2505_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2506_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2505_, v_snd_2504_);
v_snd_2507_ = lean_ctor_get(v___x_2506_, 1);
lean_inc(v_snd_2507_);
lean_dec_ref(v___x_2506_);
v_content_2508_ = lean_ctor_get(v_view_2493_, 4);
lean_inc_ref(v_content_2508_);
lean_dec_ref(v_view_2493_);
v___x_2518_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_content_2508_);
if (v___x_2518_ == 0)
{
v___y_2510_ = v_a_2097_;
v___y_2511_ = v_snd_2507_;
goto v___jp_2509_;
}
else
{
lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v_snd_2521_; 
v___x_2519_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2520_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2519_, v_snd_2507_);
v_snd_2521_ = lean_ctor_get(v___x_2520_, 1);
lean_inc(v_snd_2521_);
lean_dec_ref(v___x_2520_);
v___y_2510_ = v_a_2097_;
v___y_2511_ = v_snd_2521_;
goto v___jp_2509_;
}
v___jp_2509_:
{
size_t v_sz_2512_; size_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v_snd_2516_; lean_object* v___x_2517_; 
v_sz_2512_ = lean_array_size(v_content_2508_);
v___x_2513_ = ((size_t)0ULL);
v___x_2514_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2512_, v___x_2513_, v_content_2508_);
v___x_2515_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2514_, v___x_2132_, v___y_2510_, v___y_2511_);
lean_dec_ref(v___x_2514_);
v_snd_2516_ = lean_ctor_get(v___x_2515_, 1);
lean_inc(v_snd_2516_);
lean_dec_ref(v___x_2515_);
v___x_2517_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2516_);
return v___x_2517_;
}
}
case 11:
{
lean_object* v_view_2522_; lean_object* v___x_2523_; lean_object* v_snd_2524_; lean_object* v___y_2526_; lean_object* v___x_2539_; 
v_view_2522_ = lean_ctor_get(v_val_2278_, 0);
lean_inc_ref(v_view_2522_);
lean_dec_ref_known(v_val_2278_, 1);
v___x_2523_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2097_, v_a_2098_);
v_snd_2524_ = lean_ctor_get(v___x_2523_, 1);
lean_inc(v_snd_2524_);
lean_dec_ref(v___x_2523_);
v___x_2539_ = l_Lean_Syntax_getSubstring_x3f(v_stx_2093_, v___x_2132_, v___x_2132_);
lean_dec(v_stx_2093_);
if (!lean_is_scalar(v___x_2539_))
{
lean_object* v_val_2544_; lean_object* v_str_2545_; lean_object* v_startPos_2546_; lean_object* v_stopPos_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v_snd_2551_; lean_object* v___x_2552_; 
lean_dec_ref(v_view_2522_);
v_val_2544_ = lean_ctor_get(v___x_2539_, 0);
lean_inc(v_val_2544_);
lean_dec_ref_known(v___x_2539_, 1);
v_str_2545_ = lean_ctor_get(v_val_2544_, 0);
lean_inc_ref(v_str_2545_);
v_startPos_2546_ = lean_ctor_get(v_val_2544_, 1);
lean_inc(v_startPos_2546_);
v_stopPos_2547_ = lean_ctor_get(v_val_2544_, 2);
lean_inc(v_stopPos_2547_);
lean_dec(v_val_2544_);
v___x_2548_ = lean_string_utf8_extract(v_str_2545_, v_startPos_2546_, v_stopPos_2547_);
lean_dec(v_stopPos_2547_);
lean_dec(v_startPos_2546_);
lean_dec_ref(v_str_2545_);
lean_inc(v_a_2097_);
v___x_2549_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(v_a_2097_, v___x_2548_);
v___x_2550_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2549_, v_snd_2524_);
lean_dec_ref(v___x_2549_);
v_snd_2551_ = lean_ctor_get(v___x_2550_, 1);
lean_inc(v_snd_2551_);
lean_dec_ref(v___x_2550_);
v___x_2552_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2551_);
return v___x_2552_;
}
else
{
lean_object* v_contents_2540_; lean_object* v___x_2541_; 
v_contents_2540_ = lean_ctor_get(v_view_2522_, 2);
lean_inc(v_contents_2540_);
lean_dec_ref(v_view_2522_);
v___x_2541_ = l_Lean_Syntax_reprint(v_contents_2540_);
if (!lean_is_scalar(v___x_2541_))
{
lean_object* v_val_2543_; 
v_val_2543_ = lean_ctor_get(v___x_2541_, 0);
lean_inc(v_val_2543_);
lean_dec_ref_known(v___x_2541_, 1);
v___y_2526_ = v_val_2543_;
goto v___jp_2525_;
}
else
{
lean_object* v___x_2542_; 
v___x_2542_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___y_2526_ = v___x_2542_;
goto v___jp_2525_;
}
}
v___jp_2525_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v_snd_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v___x_2527_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__14));
v___x_2528_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2527_, v_snd_2524_);
v_snd_2529_ = lean_ctor_get(v___x_2528_, 1);
lean_inc(v_snd_2529_);
lean_dec_ref(v___x_2528_);
lean_inc(v_a_2097_);
v___x_2530_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(v_a_2097_, v___y_2526_);
v___x_2531_ = lean_string_utf8_byte_size(v___x_2530_);
v___x_2532_ = lean_unsigned_to_nat(0u);
v___x_2533_ = lean_nat_dec_eq(v___x_2531_, v___x_2532_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v_snd_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v_snd_2538_; 
v___x_2534_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2530_, v_snd_2529_);
lean_dec_ref(v___x_2530_);
v_snd_2535_ = lean_ctor_get(v___x_2534_, 1);
lean_inc(v_snd_2535_);
lean_dec_ref(v___x_2534_);
v___x_2536_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2537_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2536_, v_snd_2535_);
v_snd_2538_ = lean_ctor_get(v___x_2537_, 1);
lean_inc(v_snd_2538_);
lean_dec_ref(v___x_2537_);
v___y_2100_ = v_snd_2538_;
goto v___jp_2099_;
}
else
{
lean_dec_ref(v___x_2530_);
v___y_2100_ = v_snd_2529_;
goto v___jp_2099_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_dec(v___x_2277_);
v___x_2553_ = lean_box(0);
v___x_2554_ = l_Lean_Syntax_formatStx(v_stx_2093_, v___x_2553_, v___x_2132_);
v___x_2555_ = l_Std_Format_defWidth;
v___x_2556_ = lean_unsigned_to_nat(0u);
v___x_2557_ = l_Std_Format_pretty(v___x_2554_, v___x_2555_, v___x_2556_, v___x_2556_);
v___x_2558_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2557_, v_a_2098_);
lean_dec_ref(v___x_2557_);
return v___x_2558_;
}
}
}
}
}
}
else
{
lean_object* v___x_2559_; uint8_t v___x_2560_; lean_object* v___x_2561_; 
lean_dec(v_next_x3f_2094_);
v___x_2559_ = l_Lean_Syntax_getArgs(v_stx_2093_);
lean_dec(v_stx_2093_);
v___x_2560_ = 0;
v___x_2561_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2559_, v___x_2560_, v_a_2097_, v_a_2098_);
lean_dec_ref(v___x_2559_);
return v___x_2561_;
}
v___jp_2099_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v_snd_2106_; lean_object* v___x_2107_; 
v___x_2101_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
lean_inc(v_a_2097_);
v___x_2102_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_a_2097_, v___x_2101_);
v___x_2103_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2));
v___x_2104_ = lean_string_append(v___x_2102_, v___x_2103_);
v___x_2105_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2104_, v___y_2100_);
lean_dec_ref(v___x_2104_);
v_snd_2106_ = lean_ctor_get(v___x_2105_, 1);
lean_inc(v_snd_2106_);
lean_dec_ref(v___x_2105_);
v___x_2107_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2106_);
return v___x_2107_;
}
v___jp_2108_:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v_snd_2123_; lean_object* v___x_2124_; lean_object* v_snd_2125_; lean_object* v___x_2126_; 
v___x_2114_ = lean_unsigned_to_nat(0u);
v___x_2115_ = lean_string_utf8_byte_size(v___y_2113_);
lean_inc_ref(v___y_2113_);
v___x_2116_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2116_, 0, v___y_2113_);
lean_ctor_set(v___x_2116_, 1, v___x_2114_);
lean_ctor_set(v___x_2116_, 2, v___x_2115_);
v___x_2117_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0);
v___x_2118_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1));
v___x_2119_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_2109_, v___y_2113_, v___x_2116_, v___x_2115_, v___x_2117_, v___x_2118_);
lean_dec_ref_known(v___x_2116_, 3);
lean_dec_ref(v___y_2113_);
v___x_2120_ = lean_array_to_list(v___x_2119_);
v___x_2121_ = l_String_intercalate(v___y_2112_, v___x_2120_);
v___x_2122_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2121_, v___y_2110_);
lean_dec_ref(v___x_2121_);
v_snd_2123_ = lean_ctor_get(v___x_2122_, 1);
lean_inc(v_snd_2123_);
lean_dec_ref(v___x_2122_);
v___x_2124_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2111_, v_snd_2123_);
lean_dec_ref(v___y_2111_);
v_snd_2125_ = lean_ctor_get(v___x_2124_, 1);
lean_inc(v_snd_2125_);
lean_dec_ref(v___x_2124_);
v___x_2126_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2125_);
return v___x_2126_;
}
v___jp_2127_:
{
lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2128_ = lean_box(0);
v___x_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
lean_ctor_set(v___x_2129_, 1, v_a_2098_);
return v___x_2129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(uint8_t v___x_2562_, lean_object* v_as_2563_, size_t v_sz_2564_, size_t v_i_2565_, lean_object* v_b_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
uint8_t v___x_2569_; 
v___x_2569_ = lean_usize_dec_lt(v_i_2565_, v_sz_2564_);
if (v___x_2569_ == 0)
{
lean_object* v___x_2570_; 
v___x_2570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2570_, 0, v_b_2566_);
lean_ctor_set(v___x_2570_, 1, v___y_2568_);
return v___x_2570_;
}
else
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v_snd_2573_; lean_object* v_a_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v_snd_2577_; lean_object* v___x_2578_; size_t v___x_2579_; size_t v___x_2580_; 
v___x_2571_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2572_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2571_, v___y_2568_);
v_snd_2573_ = lean_ctor_get(v___x_2572_, 1);
lean_inc(v_snd_2573_);
lean_dec_ref(v___x_2572_);
v_a_2574_ = lean_array_uget_borrowed(v_as_2563_, v_i_2565_);
v___x_2575_ = lean_box(0);
lean_inc(v_a_2574_);
v___x_2576_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_a_2574_, v___x_2575_, v___x_2562_, v___x_2562_, v___y_2567_, v_snd_2573_);
v_snd_2577_ = lean_ctor_get(v___x_2576_, 1);
lean_inc(v_snd_2577_);
lean_dec_ref(v___x_2576_);
v___x_2578_ = lean_box(0);
v___x_2579_ = ((size_t)1ULL);
v___x_2580_ = lean_usize_add(v_i_2565_, v___x_2579_);
v_i_2565_ = v___x_2580_;
v_b_2566_ = v___x_2578_;
v___y_2568_ = v_snd_2577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4___boxed(lean_object* v___x_2582_, lean_object* v_as_2583_, lean_object* v_sz_2584_, lean_object* v_i_2585_, lean_object* v_b_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_){
_start:
{
uint8_t v___x_43000__boxed_2589_; size_t v_sz_boxed_2590_; size_t v_i_boxed_2591_; lean_object* v_res_2592_; 
v___x_43000__boxed_2589_ = lean_unbox(v___x_2582_);
v_sz_boxed_2590_ = lean_unbox_usize(v_sz_2584_);
lean_dec(v_sz_2584_);
v_i_boxed_2591_ = lean_unbox_usize(v_i_2585_);
lean_dec(v_i_2585_);
v_res_2592_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_43000__boxed_2589_, v_as_2583_, v_sz_boxed_2590_, v_i_boxed_2591_, v_b_2586_, v___y_2587_, v___y_2588_);
lean_dec(v___y_2587_);
lean_dec_ref(v_as_2583_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___boxed(lean_object* v_stxs_2593_, lean_object* v_lineStart_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
uint8_t v_lineStart_boxed_2597_; lean_object* v_res_2598_; 
v_lineStart_boxed_2597_ = lean_unbox(v_lineStart_2594_);
v_res_2598_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v_stxs_2593_, v_lineStart_boxed_2597_, v_a_2595_, v_a_2596_);
lean_dec(v_a_2595_);
lean_dec_ref(v_stxs_2593_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7___boxed(lean_object* v___y_2599_, lean_object* v___x_2600_, lean_object* v_as_2601_, lean_object* v_sz_2602_, lean_object* v_i_2603_, lean_object* v_b_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_){
_start:
{
uint8_t v___x_43037__boxed_2607_; size_t v_sz_boxed_2608_; size_t v_i_boxed_2609_; lean_object* v_res_2610_; 
v___x_43037__boxed_2607_ = lean_unbox(v___x_2600_);
v_sz_boxed_2608_ = lean_unbox_usize(v_sz_2602_);
lean_dec(v_sz_2602_);
v_i_boxed_2609_ = lean_unbox_usize(v_i_2603_);
lean_dec(v_i_2603_);
v_res_2610_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(v___y_2599_, v___x_43037__boxed_2607_, v_as_2601_, v_sz_boxed_2608_, v_i_boxed_2609_, v_b_2604_, v___y_2605_, v___y_2606_);
lean_dec(v___y_2605_);
lean_dec_ref(v_as_2601_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike___boxed(lean_object* v_char_2611_, lean_object* v_inls_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_){
_start:
{
uint32_t v_char_boxed_2615_; lean_object* v_res_2616_; 
v_char_boxed_2615_ = lean_unbox_uint32(v_char_2611_);
lean_dec(v_char_2611_);
v_res_2616_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v_char_boxed_2615_, v_inls_2612_, v_a_2613_, v_a_2614_);
lean_dec(v_a_2613_);
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___boxed(lean_object* v___x_2617_, lean_object* v_alternate_2618_, lean_object* v_as_2619_, lean_object* v_sz_2620_, lean_object* v_i_2621_, lean_object* v_b_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_){
_start:
{
uint8_t v___x_43094__boxed_2625_; uint8_t v_alternate_boxed_2626_; size_t v_sz_boxed_2627_; size_t v_i_boxed_2628_; lean_object* v_res_2629_; 
v___x_43094__boxed_2625_ = lean_unbox(v___x_2617_);
v_alternate_boxed_2626_ = lean_unbox(v_alternate_2618_);
v_sz_boxed_2627_ = lean_unbox_usize(v_sz_2620_);
lean_dec(v_sz_2620_);
v_i_boxed_2628_ = lean_unbox_usize(v_i_2621_);
lean_dec(v_i_2621_);
v_res_2629_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(v___x_43094__boxed_2625_, v_alternate_boxed_2626_, v_as_2619_, v_sz_boxed_2627_, v_i_boxed_2628_, v_b_2622_, v___y_2623_, v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v_as_2619_);
return v_res_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9___boxed(lean_object* v___x_2630_, lean_object* v_as_2631_, lean_object* v_sz_2632_, lean_object* v_i_2633_, lean_object* v_b_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
uint8_t v___x_43128__boxed_2637_; size_t v_sz_boxed_2638_; size_t v_i_boxed_2639_; lean_object* v_res_2640_; 
v___x_43128__boxed_2637_ = lean_unbox(v___x_2630_);
v_sz_boxed_2638_ = lean_unbox_usize(v_sz_2632_);
lean_dec(v_sz_2632_);
v_i_boxed_2639_ = lean_unbox_usize(v_i_2633_);
lean_dec(v_i_2633_);
v_res_2640_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(v___x_43128__boxed_2637_, v_as_2631_, v_sz_boxed_2638_, v_i_boxed_2639_, v_b_2634_, v___y_2635_, v___y_2636_);
lean_dec(v___y_2635_);
lean_dec_ref(v_as_2631_);
return v_res_2640_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___boxed(lean_object* v_upperBound_2641_, lean_object* v___y_2642_, lean_object* v_a_2643_, lean_object* v_b_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v_upperBound_2641_, v___y_2642_, v_a_2643_, v_b_2644_, v___y_2645_, v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2642_);
lean_dec(v_upperBound_2641_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___boxed(lean_object* v_stx_2648_, lean_object* v_next_x3f_2649_, lean_object* v_atLineStart_2650_, lean_object* v_alternate_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_){
_start:
{
uint8_t v_atLineStart_boxed_2654_; uint8_t v_alternate_boxed_2655_; lean_object* v_res_2656_; 
v_atLineStart_boxed_2654_ = lean_unbox(v_atLineStart_2650_);
v_alternate_boxed_2655_ = lean_unbox(v_alternate_2651_);
v_res_2656_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_stx_2648_, v_next_x3f_2649_, v_atLineStart_boxed_2654_, v_alternate_boxed_2655_, v_a_2652_, v_a_2653_);
lean_dec(v_a_2652_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10(lean_object* v_s_2657_){
_start:
{
lean_object* v___x_2658_; 
v___x_2658_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0);
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___boxed(lean_object* v_s_2659_){
_start:
{
lean_object* v_res_2660_; 
v_res_2660_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10(v_s_2659_);
lean_dec_ref(v_s_2659_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0(lean_object* v_upperBound_2661_, lean_object* v___y_2662_, lean_object* v_inst_2663_, lean_object* v_R_2664_, lean_object* v_a_2665_, lean_object* v_b_2666_, lean_object* v_c_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v_upperBound_2661_, v___y_2662_, v_a_2665_, v_b_2666_, v___y_2668_, v___y_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___boxed(lean_object* v_upperBound_2671_, lean_object* v___y_2672_, lean_object* v_inst_2673_, lean_object* v_R_2674_, lean_object* v_a_2675_, lean_object* v_b_2676_, lean_object* v_c_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0(v_upperBound_2671_, v___y_2672_, v_inst_2673_, v_R_2674_, v_a_2675_, v_b_2676_, v_c_2677_, v___y_2678_, v___y_2679_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2672_);
lean_dec(v_upperBound_2671_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11(lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___x_2683_, lean_object* v___x_2684_, lean_object* v_inst_2685_, lean_object* v_R_2686_, lean_object* v_a_2687_, lean_object* v_b_2688_){
_start:
{
lean_object* v___x_2689_; 
v___x_2689_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_2681_, v___y_2682_, v___x_2683_, v___x_2684_, v_a_2687_, v_b_2688_);
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___boxed(lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___x_2692_, lean_object* v___x_2693_, lean_object* v_inst_2694_, lean_object* v_R_2695_, lean_object* v_a_2696_, lean_object* v_b_2697_){
_start:
{
lean_object* v_res_2698_; 
v_res_2698_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11(v___y_2690_, v___y_2691_, v___x_2692_, v___x_2693_, v_inst_2694_, v_R_2695_, v_a_2696_, v_b_2697_);
lean_dec_ref(v___x_2692_);
lean_dec_ref(v___y_2691_);
lean_dec(v___y_2690_);
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(lean_object* v_s_2699_, lean_object* v_pos_2700_){
_start:
{
lean_object* v_str_2701_; lean_object* v_startInclusive_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; uint8_t v_decide_2706_; 
v_str_2701_ = lean_ctor_get(v_s_2699_, 0);
v_startInclusive_2702_ = lean_ctor_get(v_s_2699_, 1);
v___x_2703_ = lean_nat_add(v_startInclusive_2702_, v_pos_2700_);
v___x_2704_ = lean_nat_sub(v___x_2703_, v_startInclusive_2702_);
v___x_2705_ = lean_unsigned_to_nat(0u);
v_decide_2706_ = lean_nat_dec_eq(v___x_2704_, v___x_2705_);
if (v_decide_2706_ == 0)
{
uint32_t v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; uint32_t v___x_2713_; uint8_t v___x_2714_; 
v___x_2707_ = 10;
lean_inc(v_startInclusive_2702_);
lean_inc_ref(v_str_2701_);
v___x_2708_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2708_, 0, v_str_2701_);
lean_ctor_set(v___x_2708_, 1, v_startInclusive_2702_);
lean_ctor_set(v___x_2708_, 2, v___x_2703_);
v___x_2709_ = lean_unsigned_to_nat(1u);
v___x_2710_ = lean_nat_sub(v___x_2704_, v___x_2709_);
lean_dec(v___x_2704_);
v___x_2711_ = l_String_Slice_posLE(v___x_2708_, v___x_2710_);
lean_dec_ref_known(v___x_2708_, 3);
v___x_2712_ = lean_nat_add(v_startInclusive_2702_, v___x_2711_);
v___x_2713_ = lean_string_utf8_get_fast(v_str_2701_, v___x_2712_);
lean_dec(v___x_2712_);
v___x_2714_ = lean_uint32_dec_eq(v___x_2713_, v___x_2707_);
if (v___x_2714_ == 0)
{
lean_dec(v___x_2711_);
return v_pos_2700_;
}
else
{
uint8_t v___x_2715_; 
v___x_2715_ = lean_nat_dec_lt(v___x_2711_, v_pos_2700_);
if (v___x_2715_ == 0)
{
lean_dec(v___x_2711_);
return v_pos_2700_;
}
else
{
lean_dec(v_pos_2700_);
v_pos_2700_ = v___x_2711_;
goto _start;
}
}
}
else
{
lean_dec(v___x_2704_);
lean_dec(v___x_2703_);
return v_pos_2700_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0___boxed(lean_object* v_s_2717_, lean_object* v_pos_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(v_s_2717_, v_pos_2718_);
lean_dec_ref(v_s_2717_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(lean_object* v_s_2720_){
_start:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; uint8_t v___x_2723_; 
v___x_2721_ = lean_string_utf8_byte_size(v_s_2720_);
v___x_2722_ = lean_unsigned_to_nat(1u);
v___x_2723_ = lean_nat_dec_le(v___x_2722_, v___x_2721_);
if (v___x_2723_ == 0)
{
return v_s_2720_;
}
else
{
lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; uint8_t v___x_2727_; 
v___x_2724_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2725_ = lean_unsigned_to_nat(0u);
v___x_2726_ = lean_nat_sub(v___x_2721_, v___x_2722_);
v___x_2727_ = lean_string_memcmp(v_s_2720_, v___x_2724_, v___x_2726_, v___x_2725_, v___x_2722_);
lean_dec(v___x_2726_);
if (v___x_2727_ == 0)
{
return v_s_2720_;
}
else
{
uint32_t v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2728_ = 10;
lean_inc_ref(v_s_2720_);
v___x_2729_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2729_, 0, v_s_2720_);
lean_ctor_set(v___x_2729_, 1, v___x_2725_);
lean_ctor_set(v___x_2729_, 2, v___x_2721_);
v___x_2730_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(v___x_2729_, v___x_2721_);
lean_dec_ref_known(v___x_2729_, 3);
v___x_2731_ = lean_string_utf8_extract_fast(v_s_2720_, v___x_2725_, v___x_2730_);
lean_dec(v___x_2730_);
lean_dec_ref(v_s_2720_);
v___x_2732_ = lean_string_push(v___x_2731_, v___x_2728_);
return v___x_2732_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(lean_object* v_stx_2733_, uint8_t v_alternate_2734_){
_start:
{
lean_object* v___x_2735_; uint8_t v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v_snd_2740_; 
v___x_2735_ = lean_box(0);
v___x_2736_ = 0;
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2739_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_stx_2733_, v___x_2735_, v___x_2736_, v_alternate_2734_, v___x_2737_, v___x_2738_);
v_snd_2740_ = lean_ctor_get(v___x_2739_, 1);
lean_inc(v_snd_2740_);
lean_dec_ref(v___x_2739_);
return v_snd_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString___boxed(lean_object* v_stx_2741_, lean_object* v_alternate_2742_){
_start:
{
uint8_t v_alternate_boxed_2743_; lean_object* v_res_2744_; 
v_alternate_boxed_2743_ = lean_unbox(v_alternate_2742_);
v_res_2744_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_stx_2741_, v_alternate_boxed_2743_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString(lean_object* v_stx_2745_, uint8_t v_alternate_2746_){
_start:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2747_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_stx_2745_, v_alternate_2746_);
v___x_2748_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString___boxed(lean_object* v_stx_2749_, lean_object* v_alternate_2750_){
_start:
{
uint8_t v_alternate_boxed_2751_; lean_object* v_res_2752_; 
v_alternate_boxed_2751_ = lean_unbox(v_alternate_2750_);
v_res_2752_ = l_Lean_Doc_Parser_versoSyntaxToString(v_stx_2749_, v_alternate_boxed_2751_);
return v_res_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___lam__0(lean_object* v_b_2753_, lean_object* v___y_2754_){
_start:
{
uint8_t v___x_2755_; 
lean_inc(v_b_2753_);
v___x_2755_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v_b_2753_);
if (v___x_2755_ == 0)
{
lean_object* v___x_2756_; uint8_t v___y_2758_; 
lean_inc(v_b_2753_);
v___x_2756_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(v___y_2754_, v_b_2753_);
lean_dec(v___y_2754_);
if (!lean_is_scalar(v___x_2756_))
{
lean_object* v_val_2761_; uint8_t v_alternate_2762_; 
v_val_2761_ = lean_ctor_get(v___x_2756_, 0);
v_alternate_2762_ = lean_ctor_get_uint8(v_val_2761_, 1);
v___y_2758_ = v_alternate_2762_;
goto v___jp_2757_;
}
else
{
v___y_2758_ = v___x_2755_;
goto v___jp_2757_;
}
v___jp_2757_:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; 
v___x_2759_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_b_2753_, v___y_2758_);
v___x_2760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2760_, 0, v___x_2759_);
lean_ctor_set(v___x_2760_, 1, v___x_2756_);
return v___x_2760_;
}
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
lean_dec(v_b_2753_);
v___x_2763_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2763_);
lean_ctor_set(v___x_2764_, 1, v___y_2754_);
return v___x_2764_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(lean_object* v_n_2765_, lean_object* v_f_2766_, lean_object* v_xs_2767_, lean_object* v_k_2768_, lean_object* v_acc_2769_, lean_object* v___y_2770_){
_start:
{
uint8_t v___x_2771_; 
v___x_2771_ = lean_nat_dec_lt(v_k_2768_, v_n_2765_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; 
lean_dec(v_k_2768_);
lean_dec_ref(v_f_2766_);
v___x_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2772_, 0, v_acc_2769_);
lean_ctor_set(v___x_2772_, 1, v___y_2770_);
return v___x_2772_;
}
else
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v_fst_2775_; lean_object* v_snd_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; 
v___x_2773_ = lean_array_fget_borrowed(v_xs_2767_, v_k_2768_);
lean_inc_ref(v_f_2766_);
lean_inc(v___x_2773_);
v___x_2774_ = lean_apply_2(v_f_2766_, v___x_2773_, v___y_2770_);
v_fst_2775_ = lean_ctor_get(v___x_2774_, 0);
lean_inc(v_fst_2775_);
v_snd_2776_ = lean_ctor_get(v___x_2774_, 1);
lean_inc(v_snd_2776_);
lean_dec_ref(v___x_2774_);
v___x_2777_ = lean_unsigned_to_nat(1u);
v___x_2778_ = lean_nat_add(v_k_2768_, v___x_2777_);
lean_dec(v_k_2768_);
v___x_2779_ = lean_array_push(v_acc_2769_, v_fst_2775_);
v_k_2768_ = v___x_2778_;
v_acc_2769_ = v___x_2779_;
v___y_2770_ = v_snd_2776_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg___boxed(lean_object* v_n_2781_, lean_object* v_f_2782_, lean_object* v_xs_2783_, lean_object* v_k_2784_, lean_object* v_acc_2785_, lean_object* v___y_2786_){
_start:
{
lean_object* v_res_2787_; 
v_res_2787_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v_n_2781_, v_f_2782_, v_xs_2783_, v_k_2784_, v_acc_2785_, v___y_2786_);
lean_dec_ref(v_xs_2783_);
lean_dec(v_n_2781_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(lean_object* v_blocks_2789_){
_start:
{
lean_object* v___f_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v_fst_2796_; 
v___f_2790_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___closed__0));
v___x_2791_ = lean_array_get_size(v_blocks_2789_);
v___x_2792_ = lean_unsigned_to_nat(0u);
v___x_2793_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1));
v___x_2794_ = lean_box(0);
v___x_2795_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v___x_2791_, v___f_2790_, v_blocks_2789_, v___x_2792_, v___x_2793_, v___x_2794_);
v_fst_2796_ = lean_ctor_get(v___x_2795_, 0);
lean_inc(v_fst_2796_);
lean_dec_ref(v___x_2795_);
return v_fst_2796_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___boxed(lean_object* v_blocks_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2797_);
lean_dec_ref(v_blocks_2797_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0(lean_object* v_00_u03b1_2799_, lean_object* v_00_u03b2_2800_, lean_object* v_n_2801_, lean_object* v_f_2802_, lean_object* v_xs_2803_, lean_object* v_k_2804_, lean_object* v_h_2805_, lean_object* v_acc_2806_, lean_object* v___y_2807_){
_start:
{
lean_object* v___x_2808_; 
v___x_2808_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v_n_2801_, v_f_2802_, v_xs_2803_, v_k_2804_, v_acc_2806_, v___y_2807_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___boxed(lean_object* v_00_u03b1_2809_, lean_object* v_00_u03b2_2810_, lean_object* v_n_2811_, lean_object* v_f_2812_, lean_object* v_xs_2813_, lean_object* v_k_2814_, lean_object* v_h_2815_, lean_object* v_acc_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
v_res_2818_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0(v_00_u03b1_2809_, v_00_u03b2_2810_, v_n_2811_, v_f_2812_, v_xs_2813_, v_k_2814_, v_h_2815_, v_acc_2816_, v___y_2817_);
lean_dec_ref(v_xs_2813_);
lean_dec(v_n_2811_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(lean_object* v_as_2819_, size_t v_i_2820_, size_t v_stop_2821_, lean_object* v_b_2822_){
_start:
{
uint8_t v___x_2823_; 
v___x_2823_ = lean_usize_dec_eq(v_i_2820_, v_stop_2821_);
if (v___x_2823_ == 0)
{
lean_object* v___x_2824_; lean_object* v___x_2825_; size_t v___x_2826_; size_t v___x_2827_; 
v___x_2824_ = lean_array_uget_borrowed(v_as_2819_, v_i_2820_);
v___x_2825_ = lean_string_append(v_b_2822_, v___x_2824_);
v___x_2826_ = ((size_t)1ULL);
v___x_2827_ = lean_usize_add(v_i_2820_, v___x_2826_);
v_i_2820_ = v___x_2827_;
v_b_2822_ = v___x_2825_;
goto _start;
}
else
{
return v_b_2822_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0___boxed(lean_object* v_as_2829_, lean_object* v_i_2830_, lean_object* v_stop_2831_, lean_object* v_b_2832_){
_start:
{
size_t v_i_boxed_2833_; size_t v_stop_boxed_2834_; lean_object* v_res_2835_; 
v_i_boxed_2833_ = lean_unbox_usize(v_i_2830_);
lean_dec(v_i_2830_);
v_stop_boxed_2834_ = lean_unbox_usize(v_stop_2831_);
lean_dec(v_stop_2831_);
v_res_2835_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(v_as_2829_, v_i_boxed_2833_, v_stop_boxed_2834_, v_b_2832_);
lean_dec_ref(v_as_2829_);
return v_res_2835_;
}
}
static lean_object* _init_l_Lean_Doc_Parser_versoDocumentToString___closed__0(void){
_start:
{
lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2836_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2837_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString(lean_object* v_blocks_2838_){
_start:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; uint8_t v___x_2843_; 
v___x_2839_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2840_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2838_);
v___x_2841_ = lean_unsigned_to_nat(0u);
v___x_2842_ = lean_array_get_size(v___x_2840_);
v___x_2843_ = lean_nat_dec_lt(v___x_2841_, v___x_2842_);
if (v___x_2843_ == 0)
{
lean_object* v___x_2844_; 
lean_dec_ref(v___x_2840_);
v___x_2844_ = lean_obj_once(&l_Lean_Doc_Parser_versoDocumentToString___closed__0, &l_Lean_Doc_Parser_versoDocumentToString___closed__0_once, _init_l_Lean_Doc_Parser_versoDocumentToString___closed__0);
return v___x_2844_;
}
else
{
size_t v___x_2845_; size_t v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2845_ = ((size_t)0ULL);
v___x_2846_ = lean_usize_of_nat(v___x_2842_);
v___x_2847_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(v___x_2840_, v___x_2845_, v___x_2846_, v___x_2839_);
lean_dec_ref(v___x_2840_);
v___x_2848_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2847_);
return v___x_2848_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString___boxed(lean_object* v_blocks_2849_){
_start:
{
lean_object* v_res_2850_; 
v_res_2850_ = l_Lean_Doc_Parser_versoDocumentToString(v_blocks_2849_);
lean_dec_ref(v_blocks_2849_);
return v_res_2850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(lean_object* v___y_2851_){
_start:
{
lean_object* v___x_2853_; lean_object* v_stxTrav_2854_; lean_object* v_cur_2855_; uint8_t v_tag_2856_; 
v___x_2853_ = lean_st_ref_get(v___y_2851_);
v_stxTrav_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc_ref(v_stxTrav_2854_);
lean_dec(v___x_2853_);
v_cur_2855_ = lean_ctor_get(v_stxTrav_2854_, 0);
lean_inc(v_cur_2855_);
lean_dec_ref(v_stxTrav_2854_);
v_tag_2856_ = 0;
struct lean_results_1 _res = {v_cur_2855_, v_tag_2856_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg___boxed(lean_object* v___y_2857_, lean_object* v___y_2858_){
_start:
{
lean_object* v_res_2859_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2857_);
v_res_2859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2859_, 0, _res.v0);
}
lean_dec(v___y_2857_);
return v_res_2859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
return l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2861_);
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___boxed(lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_){
_start:
{
lean_object* v_res_2872_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v_res_2872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2872_, 0, _res.v0);
}
lean_dec(v___y_2870_);
lean_dec_ref(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2867_);
return v_res_2872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(lean_object* v___y_2873_){
_start:
{
lean_object* v___x_2875_; lean_object* v_stxTrav_2876_; lean_object* v_leadWord_2877_; uint8_t v_leadWordIdent_2878_; uint8_t v_isUngrouped_2879_; uint8_t v_mustBeGrouped_2880_; lean_object* v_stack_2881_; lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_2892_; 
v___x_2875_ = lean_st_ref_take(v___y_2873_);
v_stxTrav_2876_ = lean_ctor_get(v___x_2875_, 0);
v_leadWord_2877_ = lean_ctor_get(v___x_2875_, 1);
v_leadWordIdent_2878_ = lean_ctor_get_uint8(v___x_2875_, sizeof(void*)*3);
v_isUngrouped_2879_ = lean_ctor_get_uint8(v___x_2875_, sizeof(void*)*3 + 1);
v_mustBeGrouped_2880_ = lean_ctor_get_uint8(v___x_2875_, sizeof(void*)*3 + 2);
v_stack_2881_ = lean_ctor_get(v___x_2875_, 2);
v_isSharedCheck_2892_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_2892_ == 0)
{
v___x_2883_ = v___x_2875_;
v_isShared_2884_ = v_isSharedCheck_2892_;
goto v_resetjp_2882_;
}
else
{
lean_inc(v_stack_2881_);
lean_inc(v_leadWord_2877_);
lean_inc(v_stxTrav_2876_);
lean_dec(v___x_2875_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_2892_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2888_; 
v___x_2885_ = lean_box(0);
v___x_2886_ = l_Lean_Syntax_Traverser_left(v_stxTrav_2876_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2886_);
v___x_2888_ = v___x_2883_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v___x_2886_);
lean_ctor_set(v_reuseFailAlloc_2891_, 1, v_leadWord_2877_);
lean_ctor_set(v_reuseFailAlloc_2891_, 2, v_stack_2881_);
lean_ctor_set_uint8(v_reuseFailAlloc_2891_, sizeof(void*)*3, v_leadWordIdent_2878_);
lean_ctor_set_uint8(v_reuseFailAlloc_2891_, sizeof(void*)*3 + 1, v_isUngrouped_2879_);
lean_ctor_set_uint8(v_reuseFailAlloc_2891_, sizeof(void*)*3 + 2, v_mustBeGrouped_2880_);
v___x_2888_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
lean_object* v___x_2889_; uint8_t v_tag_2890_; 
v___x_2889_ = lean_st_ref_put(v___y_2873_, v___x_2888_);
v_tag_2890_ = 0;
struct lean_results_1 _res = {v___x_2885_, v_tag_2890_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg___boxed(lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v_res_2895_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2893_);
v_res_2895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2895_, 0, _res.v0);
}
lean_dec(v___y_2893_);
return v_res_2895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
return l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2897_);
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___boxed(lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_){
_start:
{
lean_object* v_res_2908_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_);
v_res_2908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2908_, 0, _res.v0);
}
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec(v___y_2904_);
lean_dec_ref(v___y_2903_);
return v_res_2908_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(lean_object* v_upperBound_2909_, lean_object* v___x_2910_, lean_object* v_rendered_2911_, lean_object* v_a_2912_, lean_object* v_b_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_){
_start:
{
uint8_t v___x_2919_; 
v___x_2919_ = lean_nat_dec_lt(v_a_2912_, v_upperBound_2909_);
if (v___x_2919_ == 0)
{
uint8_t v_tag_2920_; 
lean_dec(v_a_2912_);
v_tag_2920_ = 0;
struct lean_results_1 _res = {v_b_2913_, v_tag_2920_};
return _res;
}
else
{
lean_object* v___x_2921_; lean_object* v___y_2923_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; uint8_t v___x_2937_; 
v___x_2921_ = lean_box(0);
v___x_2932_ = lean_unsigned_to_nat(0u);
v___x_2933_ = lean_unsigned_to_nat(1u);
v___x_2934_ = lean_nat_sub(v___x_2910_, v___x_2933_);
v___x_2935_ = lean_nat_sub(v___x_2934_, v_a_2912_);
lean_dec(v___x_2934_);
v___x_2936_ = lean_array_fget_borrowed(v_rendered_2911_, v___x_2935_);
lean_dec(v___x_2935_);
v___x_2937_ = lean_nat_dec_eq(v_a_2912_, v___x_2932_);
if (v___x_2937_ == 0)
{
lean_object* v___x_2938_; 
lean_inc(v___x_2936_);
v___x_2938_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2936_);
v___y_2923_ = v___x_2938_;
goto v___jp_2922_;
}
else
{
lean_object* v___x_2939_; lean_object* v___x_2940_; 
lean_inc(v___x_2936_);
v___x_2939_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2936_);
v___x_2940_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2939_);
v___y_2923_ = v___x_2940_;
goto v___jp_2922_;
}
v___jp_2922_:
{
lean_object* v___y_2924_; uint8_t v___y_2925_; 
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_push___redArg(v___y_2923_, v___y_2915_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
lean_object* v___y_2926_; uint8_t v___y_2927_; 
lean_dec(v___y_2924_);
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2915_);
v___y_2926_ = _res.v0;
v___y_2927_ = _res.v1;
}
if (v___y_2927_ == 0)
{
lean_object* v___x_2928_; lean_object* v___x_2929_; 
lean_dec(v___y_2926_);
v___x_2928_ = lean_unsigned_to_nat(1u);
v___x_2929_ = lean_nat_add(v_a_2912_, v___x_2928_);
lean_dec(v_a_2912_);
v_a_2912_ = v___x_2929_;
v_b_2913_ = v___x_2921_;
goto _start;
}
else
{
lean_dec(v_a_2912_);
struct lean_results_1 _res = {v___y_2926_, v___y_2927_};
return _res;
}
}
else
{
lean_dec(v_a_2912_);
struct lean_results_1 _res = {v___y_2924_, v___y_2925_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg___boxed(lean_object* v_upperBound_2941_, lean_object* v___x_2942_, lean_object* v_rendered_2943_, lean_object* v_a_2944_, lean_object* v_b_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v_res_2951_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v_upperBound_2941_, v___x_2942_, v_rendered_2943_, v_a_2944_, v_b_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_);
v_res_2951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2951_, 0, _res.v0);
}
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec_ref(v_rendered_2943_);
lean_dec(v___x_2942_);
lean_dec(v_upperBound_2941_);
return v_res_2951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter___lam__0(lean_object* v___x_2952_, lean_object* v_rendered_2953_, lean_object* v___x_2954_, lean_object* v___x_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_){
_start:
{
lean_object* v___y_2961_; uint8_t v___y_2962_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v___x_2952_, v___x_2952_, v_rendered_2953_, v___x_2954_, v___x_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
if (v___y_2962_ == 0)
{
uint8_t v_tag_2963_; 
lean_dec(v___y_2961_);
v_tag_2963_ = 0;
struct lean_results_1 _res = {v___x_2955_, v_tag_2963_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2961_, v___y_2962_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0___boxed(lean_object* v___x_2964_, lean_object* v_rendered_2965_, lean_object* v___x_2966_, lean_object* v___x_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_){
_start:
{
lean_object* v_res_2973_; 
{
struct lean_results_1 _res = l_Lean_Doc_Parser_document_formatter___lam__0(v___x_2964_, v_rendered_2965_, v___x_2966_, v___x_2967_, v___y_2968_, v___y_2969_, v___y_2970_, v___y_2971_);
v_res_2973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2973_, 0, _res.v0);
}
lean_dec(v___y_2971_);
lean_dec_ref(v___y_2970_);
lean_dec(v___y_2969_);
lean_dec_ref(v___y_2968_);
lean_dec_ref(v_rendered_2965_);
lean_dec(v___x_2964_);
return v_res_2973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter___lam__1(lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
lean_object* v___y_2979_; uint8_t v___y_2980_; lean_object* v_blocks_2981_; lean_object* v_rendered_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___f_2986_; lean_object* v___x_2987_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2975_);
v___y_2979_ = _res.v0;
v___y_2980_ = _res.v1;
}
v_blocks_2981_ = l_Lean_TSyntax_getVersoBlocks(v___y_2979_);
lean_dec(v___y_2979_);
v_rendered_2982_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2981_);
v___x_2983_ = lean_unsigned_to_nat(0u);
v___x_2984_ = lean_array_get_size(v_blocks_2981_);
lean_dec_ref(v_blocks_2981_);
v___x_2985_ = lean_box(0);
v___f_2986_ = lean_alloc_closure((void*)(l_Lean_Doc_Parser_document_formatter___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2986_, 0, v___x_2984_);
lean_closure_set(v___f_2986_, 1, v_rendered_2982_);
lean_closure_set(v___f_2986_, 2, v___x_2983_);
lean_closure_set(v___f_2986_, 3, v___x_2985_);
v___x_2987_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_visitArgs___boxed), 6, 1);
lean_closure_set(v___x_2987_, 0, v___f_2986_);
return l_Lean_PrettyPrinter_Formatter_visitArgs(v___x_2987_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1___boxed(lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v_res_2995_; 
{
struct lean_results_1 _res = l_Lean_Doc_Parser_document_formatter___lam__1(v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
v_res_2995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2995_, 0, _res.v0);
}
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
return v_res_2995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Doc_Parser_document_formatter(lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_){
_start:
{
lean_object* v___f_3002_; 
v___f_3002_ = ((lean_object*)(l_Lean_Doc_Parser_document_formatter___closed__0));
return l_Lean_PrettyPrinter_Formatter_concat(v___f_3002_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_);
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___boxed(lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_){
_start:
{
lean_object* v_res_3010_; 
{
struct lean_results_1 _res = l_Lean_Doc_Parser_document_formatter(v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_);
v_res_3010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3010_, 0, _res.v0);
}
lean_dec(v_a_3008_);
lean_dec_ref(v_a_3007_);
lean_dec(v_a_3006_);
lean_dec_ref(v_a_3005_);
return v_res_3010_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(lean_object* v_upperBound_3011_, lean_object* v___x_3012_, lean_object* v_rendered_3013_, lean_object* v_inst_3014_, lean_object* v_R_3015_, lean_object* v_a_3016_, lean_object* v_b_3017_, lean_object* v_c_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v_upperBound_3011_, v___x_3012_, v_rendered_3013_, v_a_3016_, v_b_3017_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___boxed(lean_object* v_upperBound_3026_, lean_object* v___x_3027_, lean_object* v_rendered_3028_, lean_object* v_inst_3029_, lean_object* v_R_3030_, lean_object* v_a_3031_, lean_object* v_b_3032_, lean_object* v_c_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_){
_start:
{
lean_object* v_res_3039_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(v_upperBound_3026_, v___x_3027_, v_rendered_3028_, v_inst_3029_, v_R_3030_, v_a_3031_, v_b_3032_, v_c_3033_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_);
v_res_3039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3039_, 0, _res.v0);
}
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec(v___y_3035_);
lean_dec_ref(v___y_3034_);
lean_dec_ref(v_rendered_3028_);
lean_dec(v___x_3027_);
lean_dec(v_upperBound_3026_);
return v_res_3039_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1(){
_start:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3057_ = l_Lean_PrettyPrinter_formatterAttribute;
v___x_3058_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4));
v___x_3059_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6));
v___x_3060_ = lean_alloc_closure((void*)(l_Lean_Doc_Parser_document_formatter___boxed), 5, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3057_, v___x_3058_, v___x_3059_, v___x_3060_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___boxed(lean_object* v_a_3063_){
_start:
{
lean_object* v_res_3064_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1();
v_res_3064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3064_, 0, _res.v0);
}
return v_res_3064_;
}
}
lean_object* runtime_initialize_Lean_PrettyPrinter_Formatter(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_View(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DocString_Formatter(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_PrettyPrinter_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_View(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1);
l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1 = _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1);
res = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_GetElemTactic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DocString_Formatter(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Range_Polymorphic_GetElemTactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_PrettyPrinter_Formatter(uint8_t builtin);
lean_object* initialize_Lean_DocString_Syntax(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_GetElemTactic(uint8_t builtin);
lean_object* initialize_Lean_DocString_View(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DocString_Formatter(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_PrettyPrinter_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_GetElemTactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_View(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DocString_Formatter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DocString_Formatter(builtin);
}
#ifdef __cplusplus
}
#endif
