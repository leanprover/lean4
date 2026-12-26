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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* l_Lean_PrettyPrinter_Formatter_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Syntax_Traverser_left(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_TSyntax_getVersoBlocks(lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_visitArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_visitArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_concat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_PrettyPrinter_formatterAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Doc_Parser_document_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Doc_Parser_document_formatter___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_Parser_document_formatter___closed__0 = (const lean_object*)&l_Lean_Doc_Parser_document_formatter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1();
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
if (lean_obj_tag(v___x_123_) == 0)
{
lean_object* v___x_124_; 
v___x_124_ = lean_box(0);
return v___x_124_;
}
else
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
if (lean_obj_tag(v_prev_x3f_121_) == 0)
{
uint8_t v___x_136_; 
v___x_136_ = 0;
v___y_130_ = v___x_136_;
goto v___jp_129_;
}
else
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
uint8_t v___x_1742__boxed_211_; uint8_t v_b_boxed_212_; uint8_t v_res_213_; lean_object* v_r_214_; 
v___x_1742__boxed_211_ = lean_unbox(v___x_205_);
v_b_boxed_212_ = lean_unbox(v_b_210_);
v_res_213_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_1742__boxed_211_, v___x_206_, v___x_207_, v___x_208_, v_a_209_, v_b_boxed_212_);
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
lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_231_ = lean_nat_add(v___x_226_, v___x_224_);
v___x_232_ = lean_nat_dec_le(v___x_231_, v_pos_216_);
lean_dec(v___x_231_);
if (v___x_232_ == 0)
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
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0___boxed(lean_object* v_s_234_, lean_object* v_pos_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(v_s_234_, v_pos_235_);
lean_dec_ref(v_s_234_);
return v_res_236_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(lean_object* v_s_237_){
_start:
{
lean_object* v_str_238_; lean_object* v_startInclusive_239_; lean_object* v_endExclusive_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v_str_238_ = lean_ctor_get(v_s_237_, 0);
lean_inc_ref(v_str_238_);
v_startInclusive_239_ = lean_ctor_get(v_s_237_, 1);
lean_inc(v_startInclusive_239_);
v_endExclusive_240_ = lean_ctor_get(v_s_237_, 2);
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = lean_nat_sub(v_endExclusive_240_, v_startInclusive_239_);
v___x_243_ = lean_nat_dec_le(v___x_241_, v___x_242_);
if (v___x_243_ == 0)
{
lean_dec(v___x_242_);
lean_dec(v_startInclusive_239_);
lean_dec_ref(v_str_238_);
lean_dec_ref(v_s_237_);
return v___x_243_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_244_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_245_ = lean_unsigned_to_nat(0u);
v___x_246_ = lean_nat_sub(v___x_242_, v___x_241_);
v___x_247_ = lean_nat_add(v_startInclusive_239_, v___x_246_);
lean_dec(v___x_246_);
v___x_248_ = lean_string_memcmp(v_str_238_, v___x_244_, v___x_247_, v___x_245_, v___x_241_);
lean_dec(v___x_247_);
if (v___x_248_ == 0)
{
lean_dec(v___x_242_);
lean_dec(v_startInclusive_239_);
lean_dec_ref(v_str_238_);
lean_dec_ref(v_s_237_);
return v___x_248_;
}
else
{
lean_object* v___x_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_262_; 
v___x_249_ = l_String_Slice_Pos_prevn(v_s_237_, v___x_242_, v___x_241_);
v_isSharedCheck_262_ = !lean_is_exclusive(v_s_237_);
if (v_isSharedCheck_262_ == 0)
{
lean_object* v_unused_263_; lean_object* v_unused_264_; lean_object* v_unused_265_; 
v_unused_263_ = lean_ctor_get(v_s_237_, 2);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_s_237_, 1);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_s_237_, 0);
lean_dec(v_unused_265_);
v___x_251_ = v_s_237_;
v_isShared_252_ = v_isSharedCheck_262_;
goto v_resetjp_250_;
}
else
{
lean_dec(v_s_237_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_262_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_253_ = lean_nat_add(v_startInclusive_239_, v___x_249_);
lean_dec(v___x_249_);
lean_inc(v___x_253_);
lean_inc(v_startInclusive_239_);
lean_inc_ref(v_str_238_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 2, v___x_253_);
v___x_255_ = v___x_251_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_str_238_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v_startInclusive_239_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v___x_253_);
v___x_255_ = v_reuseFailAlloc_261_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; uint8_t v___x_260_; 
v___x_256_ = lean_nat_sub(v___x_253_, v_startInclusive_239_);
v___x_257_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__0(v___x_255_, v___x_256_);
lean_dec_ref(v___x_255_);
v___x_258_ = lean_nat_add(v_startInclusive_239_, v___x_257_);
lean_dec(v___x_257_);
lean_dec(v_startInclusive_239_);
v___x_259_ = 0;
v___x_260_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_248_, v___x_253_, v___x_258_, v_str_238_, v___x_245_, v___x_259_);
lean_dec_ref(v_str_238_);
lean_dec(v___x_258_);
lean_dec(v___x_253_);
return v___x_260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline___boxed(lean_object* v_s_266_){
_start:
{
uint8_t v_res_267_; lean_object* v_r_268_; 
v_res_267_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_266_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1(uint8_t v___x_269_, lean_object* v___x_270_, lean_object* v___x_271_, lean_object* v___x_272_, lean_object* v___x_273_, lean_object* v_inst_274_, lean_object* v_R_275_, lean_object* v_a_276_, uint8_t v_b_277_, lean_object* v_c_278_){
_start:
{
uint8_t v___x_279_; 
v___x_279_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___redArg(v___x_269_, v___x_270_, v___x_271_, v___x_273_, v_a_276_, v_b_277_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1___boxed(lean_object* v___x_280_, lean_object* v___x_281_, lean_object* v___x_282_, lean_object* v___x_283_, lean_object* v___x_284_, lean_object* v_inst_285_, lean_object* v_R_286_, lean_object* v_a_287_, lean_object* v_b_288_, lean_object* v_c_289_){
_start:
{
uint8_t v___x_1849__boxed_290_; uint8_t v_b_boxed_291_; uint8_t v_res_292_; lean_object* v_r_293_; 
v___x_1849__boxed_290_ = lean_unbox(v___x_280_);
v_b_boxed_291_ = lean_unbox(v_b_288_);
v_res_292_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline_spec__1(v___x_1849__boxed_290_, v___x_281_, v___x_282_, v___x_283_, v___x_284_, v_inst_285_, v_R_286_, v_a_287_, v_b_boxed_291_, v_c_289_);
lean_dec_ref(v___x_284_);
lean_dec_ref(v___x_283_);
lean_dec(v___x_282_);
lean_dec(v___x_281_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_trailingLineEndings(lean_object* v_s_294_){
_start:
{
lean_object* v_str_295_; lean_object* v_startInclusive_296_; lean_object* v_endExclusive_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v_str_295_ = lean_ctor_get(v_s_294_, 0);
lean_inc_ref(v_str_295_);
v_startInclusive_296_ = lean_ctor_get(v_s_294_, 1);
lean_inc(v_startInclusive_296_);
v_endExclusive_297_ = lean_ctor_get(v_s_294_, 2);
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = lean_nat_sub(v_endExclusive_297_, v_startInclusive_296_);
v___x_300_ = lean_nat_dec_le(v___x_298_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; 
lean_dec(v___x_299_);
lean_dec(v_startInclusive_296_);
lean_dec_ref(v_str_295_);
lean_dec_ref(v_s_294_);
v___x_301_ = lean_unsigned_to_nat(0u);
return v___x_301_;
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_302_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = lean_nat_sub(v___x_299_, v___x_298_);
v___x_305_ = lean_nat_add(v_startInclusive_296_, v___x_304_);
lean_dec(v___x_304_);
v___x_306_ = lean_string_memcmp(v_str_295_, v___x_302_, v___x_305_, v___x_303_, v___x_298_);
lean_dec(v___x_305_);
if (v___x_306_ == 0)
{
lean_dec(v___x_299_);
lean_dec(v_startInclusive_296_);
lean_dec_ref(v_str_295_);
lean_dec_ref(v_s_294_);
return v___x_303_;
}
else
{
uint8_t v___x_307_; 
lean_inc_ref(v_s_294_);
v___x_307_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_294_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_323_; 
v___x_308_ = l_String_Slice_Pos_prevn(v_s_294_, v___x_299_, v___x_298_);
v_isSharedCheck_323_ = !lean_is_exclusive(v_s_294_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; lean_object* v_unused_325_; lean_object* v_unused_326_; 
v_unused_324_ = lean_ctor_get(v_s_294_, 2);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_s_294_, 1);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_s_294_, 0);
lean_dec(v_unused_326_);
v___x_310_ = v_s_294_;
v_isShared_311_ = v_isSharedCheck_323_;
goto v_resetjp_309_;
}
else
{
lean_dec(v_s_294_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_323_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_312_ = lean_nat_add(v_startInclusive_296_, v___x_308_);
lean_dec(v___x_308_);
v___x_313_ = lean_nat_sub(v___x_312_, v_startInclusive_296_);
v___x_314_ = lean_nat_dec_le(v___x_298_, v___x_313_);
if (v___x_314_ == 0)
{
lean_dec(v___x_313_);
lean_dec(v___x_312_);
lean_del_object(v___x_310_);
lean_dec(v_startInclusive_296_);
lean_dec_ref(v_str_295_);
return v___x_298_;
}
else
{
lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_315_ = lean_nat_sub(v___x_313_, v___x_298_);
lean_dec(v___x_313_);
v___x_316_ = lean_nat_add(v_startInclusive_296_, v___x_315_);
lean_dec(v___x_315_);
v___x_317_ = lean_string_memcmp(v_str_295_, v___x_302_, v___x_316_, v___x_303_, v___x_298_);
lean_dec(v___x_316_);
if (v___x_317_ == 0)
{
lean_dec(v___x_312_);
lean_del_object(v___x_310_);
lean_dec(v_startInclusive_296_);
lean_dec_ref(v_str_295_);
return v___x_298_;
}
else
{
lean_object* v_s_319_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 2, v___x_312_);
v_s_319_ = v___x_310_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_str_295_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_startInclusive_296_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v___x_312_);
v_s_319_ = v_reuseFailAlloc_322_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
uint8_t v___x_320_; 
v___x_320_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endsWithEscapedNewline(v_s_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; 
v___x_321_ = lean_unsigned_to_nat(2u);
return v___x_321_;
}
else
{
return v___x_298_;
}
}
}
}
}
}
else
{
lean_dec(v___x_299_);
lean_dec(v_startInclusive_296_);
lean_dec_ref(v_str_295_);
lean_dec_ref(v_s_294_);
return v___x_303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
lean_object* v_zero_329_; uint8_t v_isZero_330_; 
v_zero_329_ = lean_unsigned_to_nat(0u);
v_isZero_330_ = lean_nat_dec_eq(v_x_327_, v_zero_329_);
if (v_isZero_330_ == 1)
{
lean_dec(v_x_327_);
return v_x_328_;
}
else
{
uint32_t v___x_331_; lean_object* v_one_332_; lean_object* v_n_333_; lean_object* v___x_334_; 
v___x_331_ = 10;
v_one_332_ = lean_unsigned_to_nat(1u);
v_n_333_ = lean_nat_sub(v_x_327_, v_one_332_);
lean_dec(v_x_327_);
v___x_334_ = lean_string_push(v_x_328_, v___x_331_);
v_x_327_ = v_n_333_;
v_x_328_ = v___x_334_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(lean_object* v_a_336_){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_337_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_338_ = lean_unsigned_to_nat(2u);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lean_string_utf8_byte_size(v_a_336_);
lean_inc_ref(v_a_336_);
v___x_341_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_341_, 0, v_a_336_);
lean_ctor_set(v___x_341_, 1, v___x_339_);
lean_ctor_set(v___x_341_, 2, v___x_340_);
v___x_342_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_trailingLineEndings(v___x_341_);
v___x_343_ = lean_nat_sub(v___x_338_, v___x_342_);
lean_dec(v___x_342_);
v___x_344_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_343_, v___x_337_);
v___x_345_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_344_, v_a_336_);
lean_dec_ref(v___x_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock(lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_a_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___boxed(lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock(v_a_349_, v_a_350_);
lean_dec(v_a_349_);
return v_res_351_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(uint32_t v_a_352_){
_start:
{
uint32_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = 92;
v___x_354_ = lean_uint32_dec_eq(v_a_352_, v___x_353_);
if (v___x_354_ == 0)
{
uint32_t v___x_355_; uint8_t v___x_356_; 
v___x_355_ = 42;
v___x_356_ = lean_uint32_dec_eq(v_a_352_, v___x_355_);
if (v___x_356_ == 0)
{
uint32_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 95;
v___x_358_ = lean_uint32_dec_eq(v_a_352_, v___x_357_);
if (v___x_358_ == 0)
{
uint32_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 91;
v___x_360_ = lean_uint32_dec_eq(v_a_352_, v___x_359_);
if (v___x_360_ == 0)
{
uint32_t v___x_361_; uint8_t v___x_362_; 
v___x_361_ = 93;
v___x_362_ = lean_uint32_dec_eq(v_a_352_, v___x_361_);
if (v___x_362_ == 0)
{
uint32_t v___x_363_; uint8_t v___x_364_; 
v___x_363_ = 123;
v___x_364_ = lean_uint32_dec_eq(v_a_352_, v___x_363_);
if (v___x_364_ == 0)
{
uint32_t v___x_365_; uint8_t v___x_366_; 
v___x_365_ = 125;
v___x_366_ = lean_uint32_dec_eq(v_a_352_, v___x_365_);
if (v___x_366_ == 0)
{
uint32_t v___x_367_; uint8_t v___x_368_; 
v___x_367_ = 96;
v___x_368_ = lean_uint32_dec_eq(v_a_352_, v___x_367_);
if (v___x_368_ == 0)
{
uint32_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 33;
v___x_370_ = lean_uint32_dec_eq(v_a_352_, v___x_369_);
if (v___x_370_ == 0)
{
uint32_t v___x_371_; uint8_t v___x_372_; 
v___x_371_ = 36;
v___x_372_ = lean_uint32_dec_eq(v_a_352_, v___x_371_);
if (v___x_372_ == 0)
{
uint32_t v___x_373_; uint8_t v___x_374_; 
v___x_373_ = 10;
v___x_374_ = lean_uint32_dec_eq(v_a_352_, v___x_373_);
return v___x_374_;
}
else
{
return v___x_372_;
}
}
else
{
return v___x_370_;
}
}
else
{
return v___x_368_;
}
}
else
{
return v___x_366_;
}
}
else
{
return v___x_364_;
}
}
else
{
return v___x_362_;
}
}
else
{
return v___x_360_;
}
}
else
{
return v___x_358_;
}
}
else
{
return v___x_356_;
}
}
else
{
return v___x_354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial___boxed(lean_object* v_a_375_){
_start:
{
uint32_t v_a_242__boxed_376_; uint8_t v_res_377_; lean_object* v_r_378_; 
v_a_242__boxed_376_ = lean_unbox_uint32(v_a_375_);
lean_dec(v_a_375_);
v_res_377_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(v_a_242__boxed_376_);
v_r_378_ = lean_box(v_res_377_);
return v_r_378_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(lean_object* v___x_379_, lean_object* v_value_380_, lean_object* v_a_381_, lean_object* v_b_382_){
_start:
{
uint8_t v_decide_383_; 
v_decide_383_ = lean_nat_dec_eq(v_a_381_, v___x_379_);
if (v_decide_383_ == 0)
{
uint32_t v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_string_utf8_get_fast(v_value_380_, v_a_381_);
v___x_385_ = lean_string_utf8_next_fast(v_value_380_, v_a_381_);
lean_dec(v_a_381_);
v___x_386_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_isSpecial(v___x_384_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; 
v___x_387_ = lean_string_push(v_b_382_, v___x_384_);
v_a_381_ = v___x_385_;
v_b_382_ = v___x_387_;
goto _start;
}
else
{
uint32_t v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_389_ = 92;
v___x_390_ = lean_string_push(v_b_382_, v___x_389_);
v___x_391_ = lean_string_push(v___x_390_, v___x_384_);
v_a_381_ = v___x_385_;
v_b_382_ = v___x_391_;
goto _start;
}
}
else
{
lean_dec(v_a_381_);
return v_b_382_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg___boxed(lean_object* v___x_393_, lean_object* v_value_394_, lean_object* v_a_395_, lean_object* v_b_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_393_, v_value_394_, v_a_395_, v_b_396_);
lean_dec_ref(v_value_394_);
lean_dec(v___x_393_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(lean_object* v_value_398_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_399_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_400_ = lean_string_utf8_byte_size(v_value_398_);
v___x_401_ = lean_unsigned_to_nat(0u);
v___x_402_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_400_, v_value_398_, v___x_401_, v___x_399_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped___boxed(lean_object* v_value_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(v_value_403_);
lean_dec_ref(v_value_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0(lean_object* v___x_405_, lean_object* v___x_406_, lean_object* v_value_407_, lean_object* v_inst_408_, lean_object* v_R_409_, lean_object* v_a_410_, lean_object* v_b_411_, lean_object* v_c_412_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___redArg(v___x_406_, v_value_407_, v_a_410_, v_b_411_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0___boxed(lean_object* v___x_414_, lean_object* v___x_415_, lean_object* v_value_416_, lean_object* v_inst_417_, lean_object* v_R_418_, lean_object* v_a_419_, lean_object* v_b_420_, lean_object* v_c_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped_spec__0(v___x_414_, v___x_415_, v_value_416_, v_inst_417_, v_R_418_, v_a_419_, v_b_420_, v_c_421_);
lean_dec_ref(v_value_416_);
lean_dec(v___x_415_);
lean_dec_ref(v___x_414_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(lean_object* v_s_423_, lean_object* v_pos_424_){
_start:
{
lean_object* v_str_425_; lean_object* v_startInclusive_426_; lean_object* v_endExclusive_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v_decide_431_; 
v_str_425_ = lean_ctor_get(v_s_423_, 0);
v_startInclusive_426_ = lean_ctor_get(v_s_423_, 1);
v_endExclusive_427_ = lean_ctor_get(v_s_423_, 2);
v___x_428_ = lean_nat_add(v_startInclusive_426_, v_pos_424_);
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_nat_sub(v_endExclusive_427_, v___x_428_);
v_decide_431_ = lean_nat_dec_eq(v___x_429_, v___x_430_);
lean_dec(v___x_430_);
if (v_decide_431_ == 0)
{
uint32_t v___x_432_; uint32_t v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_string_utf8_get_fast(v_str_425_, v___x_428_);
v___x_433_ = 48;
v___x_434_ = lean_uint32_dec_le(v___x_433_, v___x_432_);
if (v___x_434_ == 0)
{
lean_dec(v___x_428_);
return v_pos_424_;
}
else
{
uint32_t v___x_435_; uint8_t v___x_436_; 
v___x_435_ = 57;
v___x_436_ = lean_uint32_dec_le(v___x_432_, v___x_435_);
if (v___x_436_ == 0)
{
lean_dec(v___x_428_);
return v_pos_424_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_437_ = lean_string_utf8_next_fast(v_str_425_, v___x_428_);
v___x_438_ = lean_nat_sub(v___x_437_, v___x_428_);
lean_dec(v___x_428_);
v___x_439_ = lean_nat_add(v_pos_424_, v___x_438_);
lean_dec(v___x_438_);
v___x_440_ = lean_unsigned_to_nat(1u);
v___x_441_ = lean_nat_add(v_pos_424_, v___x_440_);
v___x_442_ = lean_nat_dec_le(v___x_441_, v___x_439_);
lean_dec(v___x_441_);
if (v___x_442_ == 0)
{
lean_dec(v___x_439_);
return v_pos_424_;
}
else
{
lean_dec(v_pos_424_);
v_pos_424_ = v___x_439_;
goto _start;
}
}
}
}
else
{
lean_dec(v___x_428_);
return v_pos_424_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0___boxed(lean_object* v_s_444_, lean_object* v_pos_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(v_s_444_, v_pos_445_);
lean_dec_ref(v_s_444_);
return v_res_446_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(lean_object* v_text_460_){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v_afterDigits_465_; uint8_t v___y_467_; uint8_t v___y_477_; lean_object* v___x_540_; uint8_t v___x_541_; 
v___x_461_ = lean_unsigned_to_nat(0u);
v___x_462_ = lean_string_utf8_byte_size(v_text_460_);
lean_inc_ref_n(v_text_460_, 2);
v___x_463_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_463_, 0, v_text_460_);
lean_ctor_set(v___x_463_, 1, v___x_461_);
lean_ctor_set(v___x_463_, 2, v___x_462_);
v___x_464_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape_spec__0(v___x_463_, v___x_461_);
lean_dec_ref_known(v___x_463_, 3);
lean_inc(v___x_464_);
v_afterDigits_465_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_afterDigits_465_, 0, v_text_460_);
lean_ctor_set(v_afterDigits_465_, 1, v___x_464_);
lean_ctor_set(v_afterDigits_465_, 2, v___x_462_);
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_dec_le(v___x_540_, v___x_462_);
if (v___x_541_ == 0)
{
goto v___jp_535_;
}
else
{
lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_542_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_543_ = lean_string_memcmp(v_text_460_, v___x_542_, v___x_461_, v___x_461_, v___x_540_);
if (v___x_543_ == 0)
{
goto v___jp_535_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_543_;
}
}
v___jp_466_:
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v_decide_472_; 
v___x_468_ = lean_unsigned_to_nat(1u);
v___x_469_ = l_String_Slice_Pos_nextn(v_afterDigits_465_, v___x_461_, v___x_468_);
lean_dec_ref_known(v_afterDigits_465_, 3);
v___x_470_ = lean_nat_add(v___x_464_, v___x_469_);
lean_dec(v___x_469_);
lean_dec(v___x_464_);
v___x_471_ = lean_nat_sub(v___x_462_, v___x_470_);
v_decide_472_ = lean_nat_dec_eq(v___x_461_, v___x_471_);
lean_dec(v___x_471_);
if (v_decide_472_ == 0)
{
uint32_t v___x_473_; uint32_t v___x_474_; uint8_t v___x_475_; 
v___x_473_ = lean_string_utf8_get_fast(v_text_460_, v___x_470_);
lean_dec(v___x_470_);
lean_dec_ref(v_text_460_);
v___x_474_ = 32;
v___x_475_ = lean_uint32_dec_eq(v___x_473_, v___x_474_);
return v___x_475_;
}
else
{
lean_dec(v___x_470_);
lean_dec_ref(v_text_460_);
return v___y_467_;
}
}
v___jp_476_:
{
lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_478_ = lean_unsigned_to_nat(1u);
v___x_479_ = lean_nat_sub(v___x_462_, v___x_464_);
v___x_480_ = lean_nat_dec_le(v___x_478_, v___x_479_);
lean_dec(v___x_479_);
if (v___x_480_ == 0)
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_480_;
}
else
{
lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_481_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_482_ = lean_string_memcmp(v_text_460_, v___x_481_, v___x_464_, v___x_461_, v___x_478_);
if (v___x_482_ == 0)
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_482_;
}
else
{
v___y_467_ = v___y_477_;
goto v___jp_466_;
}
}
}
v___jp_483_:
{
uint8_t v_decide_484_; 
v_decide_484_ = lean_nat_dec_eq(v___x_461_, v___x_462_);
if (v_decide_484_ == 0)
{
uint32_t v___x_485_; uint32_t v___x_486_; uint8_t v___x_487_; 
v___x_485_ = lean_string_utf8_get_fast(v_text_460_, v___x_461_);
v___x_486_ = 48;
v___x_487_ = lean_uint32_dec_le(v___x_486_, v___x_485_);
if (v___x_487_ == 0)
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_487_;
}
else
{
uint32_t v___x_488_; uint8_t v___x_489_; 
v___x_488_ = 57;
v___x_489_ = lean_uint32_dec_le(v___x_485_, v___x_488_);
if (v___x_489_ == 0)
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_489_;
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_490_ = lean_unsigned_to_nat(1u);
v___x_491_ = lean_nat_sub(v___x_462_, v___x_464_);
v___x_492_ = lean_nat_dec_le(v___x_490_, v___x_491_);
lean_dec(v___x_491_);
if (v___x_492_ == 0)
{
v___y_477_ = v___x_489_;
goto v___jp_476_;
}
else
{
lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_493_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__1));
v___x_494_ = lean_string_memcmp(v_text_460_, v___x_493_, v___x_464_, v___x_461_, v___x_490_);
if (v___x_494_ == 0)
{
v___y_477_ = v___x_489_;
goto v___jp_476_;
}
else
{
v___y_467_ = v___x_489_;
goto v___jp_466_;
}
}
}
}
}
else
{
uint8_t v___x_495_; 
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
v___x_495_ = 0;
return v___x_495_;
}
}
v___jp_496_:
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = lean_unsigned_to_nat(3u);
v___x_498_ = lean_nat_dec_le(v___x_497_, v___x_462_);
if (v___x_498_ == 0)
{
goto v___jp_483_;
}
else
{
lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_499_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2));
v___x_500_ = lean_string_memcmp(v_text_460_, v___x_499_, v___x_461_, v___x_461_, v___x_497_);
if (v___x_500_ == 0)
{
goto v___jp_483_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_500_;
}
}
}
v___jp_501_:
{
lean_object* v___x_502_; uint8_t v___x_503_; 
v___x_502_ = lean_unsigned_to_nat(3u);
v___x_503_ = lean_nat_dec_le(v___x_502_, v___x_462_);
if (v___x_503_ == 0)
{
goto v___jp_496_;
}
else
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__3));
v___x_505_ = lean_string_memcmp(v_text_460_, v___x_504_, v___x_461_, v___x_461_, v___x_502_);
if (v___x_505_ == 0)
{
goto v___jp_496_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_505_;
}
}
}
v___jp_506_:
{
lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_507_ = lean_unsigned_to_nat(2u);
v___x_508_ = lean_nat_dec_le(v___x_507_, v___x_462_);
if (v___x_508_ == 0)
{
goto v___jp_501_;
}
else
{
lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_509_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4));
v___x_510_ = lean_string_memcmp(v_text_460_, v___x_509_, v___x_461_, v___x_461_, v___x_507_);
if (v___x_510_ == 0)
{
goto v___jp_501_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_510_;
}
}
}
v___jp_511_:
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5));
v___x_513_ = lean_string_dec_eq(v_text_460_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_514_ = lean_unsigned_to_nat(2u);
v___x_515_ = lean_nat_dec_le(v___x_514_, v___x_462_);
if (v___x_515_ == 0)
{
goto v___jp_506_;
}
else
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__6));
v___x_517_ = lean_string_memcmp(v_text_460_, v___x_516_, v___x_461_, v___x_461_, v___x_514_);
if (v___x_517_ == 0)
{
goto v___jp_506_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_517_;
}
}
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_513_;
}
}
v___jp_518_:
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7));
v___x_520_ = lean_string_dec_eq(v_text_460_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = lean_unsigned_to_nat(2u);
v___x_522_ = lean_nat_dec_le(v___x_521_, v___x_462_);
if (v___x_522_ == 0)
{
goto v___jp_511_;
}
else
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8));
v___x_524_ = lean_string_memcmp(v_text_460_, v___x_523_, v___x_461_, v___x_461_, v___x_521_);
if (v___x_524_ == 0)
{
goto v___jp_511_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_524_;
}
}
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_520_;
}
}
v___jp_525_:
{
lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_nat_dec_le(v___x_526_, v___x_462_);
if (v___x_527_ == 0)
{
goto v___jp_518_;
}
else
{
lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_528_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9));
v___x_529_ = lean_string_memcmp(v_text_460_, v___x_528_, v___x_461_, v___x_461_, v___x_526_);
if (v___x_529_ == 0)
{
goto v___jp_518_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_529_;
}
}
}
v___jp_530_:
{
lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_531_ = lean_unsigned_to_nat(1u);
v___x_532_ = lean_nat_dec_le(v___x_531_, v___x_462_);
if (v___x_532_ == 0)
{
goto v___jp_525_;
}
else
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10));
v___x_534_ = lean_string_memcmp(v_text_460_, v___x_533_, v___x_461_, v___x_461_, v___x_531_);
if (v___x_534_ == 0)
{
goto v___jp_525_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_534_;
}
}
}
v___jp_535_:
{
lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_536_ = lean_unsigned_to_nat(1u);
v___x_537_ = lean_nat_dec_le(v___x_536_, v___x_462_);
if (v___x_537_ == 0)
{
goto v___jp_530_;
}
else
{
lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__11));
v___x_539_ = lean_string_memcmp(v_text_460_, v___x_538_, v___x_461_, v___x_461_, v___x_536_);
if (v___x_539_ == 0)
{
goto v___jp_530_;
}
else
{
lean_dec_ref_known(v_afterDigits_465_, 3);
lean_dec(v___x_464_);
lean_dec_ref(v_text_460_);
return v___x_539_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___boxed(lean_object* v_text_544_){
_start:
{
uint8_t v_res_545_; lean_object* v_r_546_; 
v_res_545_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(v_text_544_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(uint8_t v_atLineStart_548_, lean_object* v_value_549_){
_start:
{
lean_object* v_text_550_; 
v_text_550_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_escaped(v_value_549_);
if (v_atLineStart_548_ == 0)
{
lean_dec_ref(v_value_549_);
return v_text_550_;
}
else
{
uint8_t v___x_551_; 
v___x_551_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape(v_value_549_);
if (v___x_551_ == 0)
{
return v_text_550_;
}
else
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_553_ = lean_string_append(v___x_552_, v_text_550_);
lean_dec_ref(v_text_550_);
return v___x_553_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___boxed(lean_object* v_atLineStart_554_, lean_object* v_value_555_){
_start:
{
uint8_t v_atLineStart_boxed_556_; lean_object* v_res_557_; 
v_atLineStart_boxed_556_ = lean_unbox(v_atLineStart_554_);
v_res_557_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v_atLineStart_boxed_556_, v_value_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(lean_object* v_s_558_, lean_object* v_pos_559_){
_start:
{
lean_object* v_str_560_; lean_object* v_startInclusive_561_; lean_object* v_endExclusive_562_; lean_object* v___x_563_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v_decide_574_; 
v_str_560_ = lean_ctor_get(v_s_558_, 0);
v_startInclusive_561_ = lean_ctor_get(v_s_558_, 1);
v_endExclusive_562_ = lean_ctor_get(v_s_558_, 2);
v___x_563_ = lean_nat_add(v_startInclusive_561_, v_pos_559_);
v___x_572_ = lean_unsigned_to_nat(0u);
v___x_573_ = lean_nat_sub(v_endExclusive_562_, v___x_563_);
v_decide_574_ = lean_nat_dec_eq(v___x_572_, v___x_573_);
lean_dec(v___x_573_);
if (v_decide_574_ == 0)
{
uint32_t v___x_575_; uint32_t v___x_576_; uint8_t v___x_577_; 
v___x_575_ = lean_string_utf8_get_fast(v_str_560_, v___x_563_);
v___x_576_ = 32;
v___x_577_ = lean_uint32_dec_eq(v___x_575_, v___x_576_);
if (v___x_577_ == 0)
{
uint32_t v___x_578_; uint8_t v___x_579_; 
v___x_578_ = 9;
v___x_579_ = lean_uint32_dec_eq(v___x_575_, v___x_578_);
if (v___x_579_ == 0)
{
uint32_t v___x_580_; uint8_t v___x_581_; 
v___x_580_ = 13;
v___x_581_ = lean_uint32_dec_eq(v___x_575_, v___x_580_);
if (v___x_581_ == 0)
{
uint32_t v___x_582_; uint8_t v___x_583_; 
v___x_582_ = 10;
v___x_583_ = lean_uint32_dec_eq(v___x_575_, v___x_582_);
if (v___x_583_ == 0)
{
lean_dec(v___x_563_);
return v_pos_559_;
}
else
{
goto v___jp_564_;
}
}
else
{
goto v___jp_564_;
}
}
else
{
goto v___jp_564_;
}
}
else
{
goto v___jp_564_;
}
}
else
{
lean_dec(v___x_563_);
return v_pos_559_;
}
v___jp_564_:
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_565_ = lean_string_utf8_next_fast(v_str_560_, v___x_563_);
v___x_566_ = lean_nat_sub(v___x_565_, v___x_563_);
lean_dec(v___x_563_);
v___x_567_ = lean_nat_add(v_pos_559_, v___x_566_);
lean_dec(v___x_566_);
v___x_568_ = lean_unsigned_to_nat(1u);
v___x_569_ = lean_nat_add(v_pos_559_, v___x_568_);
v___x_570_ = lean_nat_dec_le(v___x_569_, v___x_567_);
lean_dec(v___x_569_);
if (v___x_570_ == 0)
{
lean_dec(v___x_567_);
return v_pos_559_;
}
else
{
lean_dec(v_pos_559_);
v_pos_559_ = v___x_567_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0___boxed(lean_object* v_s_584_, lean_object* v_pos_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v_s_584_, v_pos_585_);
lean_dec_ref(v_s_584_);
return v_res_586_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(lean_object* v_s_587_){
_start:
{
lean_object* v_startInclusive_588_; lean_object* v_endExclusive_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v_decide_593_; 
v_startInclusive_588_ = lean_ctor_get(v_s_587_, 1);
v_endExclusive_589_ = lean_ctor_get(v_s_587_, 2);
v___x_590_ = lean_unsigned_to_nat(0u);
v___x_591_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v_s_587_, v___x_590_);
v___x_592_ = lean_nat_sub(v_endExclusive_589_, v_startInclusive_588_);
v_decide_593_ = lean_nat_dec_eq(v___x_591_, v___x_592_);
lean_dec(v___x_592_);
lean_dec(v___x_591_);
return v_decide_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank___boxed(lean_object* v_s_594_){
_start:
{
uint8_t v_res_595_; lean_object* v_r_596_; 
v_res_595_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v_s_594_);
lean_dec_ref(v_s_594_);
v_r_596_ = lean_box(v_res_595_);
return v_r_596_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(lean_object* v_s_597_, lean_object* v_a_598_, lean_object* v_b_599_){
_start:
{
lean_object* v_str_600_; lean_object* v_startInclusive_601_; lean_object* v_endExclusive_602_; lean_object* v___x_603_; uint8_t v_decide_604_; 
v_str_600_ = lean_ctor_get(v_s_597_, 0);
v_startInclusive_601_ = lean_ctor_get(v_s_597_, 1);
v_endExclusive_602_ = lean_ctor_get(v_s_597_, 2);
v___x_603_ = lean_nat_sub(v_endExclusive_602_, v_startInclusive_601_);
v_decide_604_ = lean_nat_dec_eq(v_a_598_, v___x_603_);
lean_dec(v___x_603_);
if (v_decide_604_ == 0)
{
lean_object* v___x_605_; uint32_t v___x_606_; uint32_t v___x_607_; uint8_t v___x_608_; 
v___x_605_ = lean_nat_add(v_startInclusive_601_, v_a_598_);
lean_dec(v_a_598_);
v___x_606_ = lean_string_utf8_get_fast(v_str_600_, v___x_605_);
v___x_607_ = 32;
v___x_608_ = lean_uint32_dec_eq(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
lean_dec(v___x_605_);
return v_b_599_;
}
else
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_609_ = lean_string_utf8_next_fast(v_str_600_, v___x_605_);
lean_dec(v___x_605_);
v___x_610_ = lean_nat_sub(v___x_609_, v_startInclusive_601_);
v___x_611_ = lean_unsigned_to_nat(1u);
v___x_612_ = lean_nat_add(v_b_599_, v___x_611_);
lean_dec(v_b_599_);
v_a_598_ = v___x_610_;
v_b_599_ = v___x_612_;
goto _start;
}
}
else
{
lean_dec(v_a_598_);
return v_b_599_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg___boxed(lean_object* v_s_614_, lean_object* v_a_615_, lean_object* v_b_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_614_, v_a_615_, v_b_616_);
lean_dec_ref(v_s_614_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(lean_object* v_s_618_){
_start:
{
lean_object* v_n_619_; lean_object* v___x_620_; 
v_n_619_ = lean_unsigned_to_nat(0u);
v___x_620_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_618_, v_n_619_, v_n_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation___boxed(lean_object* v_s_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v_s_621_);
lean_dec_ref(v_s_621_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0(lean_object* v_s_623_, lean_object* v_inst_624_, lean_object* v_R_625_, lean_object* v_a_626_, lean_object* v_b_627_, lean_object* v_c_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___redArg(v_s_623_, v_a_626_, v_b_627_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0___boxed(lean_object* v_s_630_, lean_object* v_inst_631_, lean_object* v_R_632_, lean_object* v_a_633_, lean_object* v_b_634_, lean_object* v_c_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation_spec__0(v_s_630_, v_inst_631_, v_R_632_, v_a_633_, v_b_634_, v_c_635_);
lean_dec_ref(v_s_630_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(lean_object* v___x_637_, lean_object* v___x_638_, lean_object* v_src_639_, lean_object* v___x_640_, lean_object* v_a_641_, lean_object* v_b_642_){
_start:
{
lean_object* v_it_644_; lean_object* v_out_645_; 
if (lean_obj_tag(v_a_641_) == 0)
{
lean_object* v_currPos_664_; lean_object* v_searcher_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_694_; 
v_currPos_664_ = lean_ctor_get(v_a_641_, 0);
v_searcher_665_ = lean_ctor_get(v_a_641_, 1);
v_isSharedCheck_694_ = !lean_is_exclusive(v_a_641_);
if (v_isSharedCheck_694_ == 0)
{
v___x_667_ = v_a_641_;
v_isShared_668_ = v_isSharedCheck_694_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_searcher_665_);
lean_inc(v_currPos_664_);
lean_dec(v_a_641_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_694_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v_str_669_; lean_object* v_startInclusive_670_; lean_object* v_endExclusive_671_; lean_object* v___x_672_; uint8_t v_decide_673_; 
v_str_669_ = lean_ctor_get(v___x_637_, 0);
v_startInclusive_670_ = lean_ctor_get(v___x_637_, 1);
v_endExclusive_671_ = lean_ctor_get(v___x_637_, 2);
v___x_672_ = lean_nat_sub(v_endExclusive_671_, v_startInclusive_670_);
v_decide_673_ = lean_nat_dec_eq(v_searcher_665_, v___x_672_);
lean_dec(v___x_672_);
if (v_decide_673_ == 0)
{
uint32_t v___x_674_; lean_object* v___x_675_; uint32_t v___x_676_; uint8_t v___x_677_; 
v___x_674_ = 10;
v___x_675_ = lean_nat_add(v_startInclusive_670_, v_searcher_665_);
v___x_676_ = lean_string_utf8_get_fast(v_str_669_, v___x_675_);
v___x_677_ = lean_uint32_dec_eq(v___x_676_, v___x_674_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
lean_dec(v_searcher_665_);
v___x_678_ = lean_string_utf8_next_fast(v_str_669_, v___x_675_);
lean_dec(v___x_675_);
v___x_679_ = lean_nat_sub(v___x_678_, v_startInclusive_670_);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 1, v___x_679_);
v___x_681_ = v___x_667_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_currPos_664_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v___x_679_);
v___x_681_ = v_reuseFailAlloc_683_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
v_a_641_ = v___x_681_;
goto _start;
}
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_slice_687_; lean_object* v_nextIt_689_; 
v___x_684_ = lean_string_utf8_next_fast(v_str_669_, v___x_675_);
v___x_685_ = lean_nat_sub(v___x_684_, v___x_675_);
lean_dec(v___x_675_);
v___x_686_ = lean_nat_add(v_searcher_665_, v___x_685_);
lean_dec(v___x_685_);
lean_dec(v_searcher_665_);
lean_inc_ref(v___x_637_);
v_slice_687_ = l_String_Slice_slice_x21(v___x_637_, v_currPos_664_, v___x_686_);
lean_dec(v_currPos_664_);
lean_inc(v___x_686_);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 1, v___x_686_);
lean_ctor_set(v___x_667_, 0, v___x_686_);
v_nextIt_689_ = v___x_667_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v___x_686_);
v_nextIt_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
v_it_644_ = v_nextIt_689_;
v_out_645_ = v_slice_687_;
goto v___jp_643_;
}
}
}
else
{
uint8_t v_decide_691_; 
lean_del_object(v___x_667_);
lean_dec(v_searcher_665_);
v_decide_691_ = lean_nat_dec_eq(v_currPos_664_, v___x_638_);
if (v_decide_691_ == 0)
{
lean_object* v_slice_692_; lean_object* v___x_693_; 
lean_inc(v___x_640_);
lean_inc_ref(v_src_639_);
v_slice_692_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_692_, 0, v_src_639_);
lean_ctor_set(v_slice_692_, 1, v_currPos_664_);
lean_ctor_set(v_slice_692_, 2, v___x_640_);
v___x_693_ = lean_box(1);
v_it_644_ = v___x_693_;
v_out_645_ = v_slice_692_;
goto v___jp_643_;
}
else
{
lean_dec(v_currPos_664_);
lean_dec(v___x_640_);
lean_dec_ref(v_src_639_);
lean_dec_ref(v___x_637_);
return v_b_642_;
}
}
}
}
else
{
lean_dec(v___x_640_);
lean_dec_ref(v_src_639_);
lean_dec_ref(v___x_637_);
return v_b_642_;
}
v___jp_643_:
{
lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_646_ = l_String_Slice_lines_lineMap(v_out_645_);
v___x_647_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_646_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v___x_646_);
lean_dec_ref(v___x_646_);
if (lean_obj_tag(v_b_642_) == 0)
{
lean_object* v___x_649_; 
v___x_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_649_, 0, v___x_648_);
v_a_641_ = v_it_644_;
v_b_642_ = v___x_649_;
goto _start;
}
else
{
lean_object* v_val_651_; uint8_t v___x_652_; 
v_val_651_ = lean_ctor_get(v_b_642_, 0);
v___x_652_ = lean_nat_dec_le(v___x_648_, v_val_651_);
if (v___x_652_ == 0)
{
lean_dec(v___x_648_);
v_a_641_ = v_it_644_;
goto _start;
}
else
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_661_; 
v_isSharedCheck_661_ = !lean_is_exclusive(v_b_642_);
if (v_isSharedCheck_661_ == 0)
{
lean_object* v_unused_662_; 
v_unused_662_ = lean_ctor_get(v_b_642_, 0);
lean_dec(v_unused_662_);
v___x_655_ = v_b_642_;
v_isShared_656_ = v_isSharedCheck_661_;
goto v_resetjp_654_;
}
else
{
lean_dec(v_b_642_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_661_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_648_);
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_648_);
v___x_658_ = v_reuseFailAlloc_660_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
v_a_641_ = v_it_644_;
v_b_642_ = v___x_658_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v___x_646_);
v_a_641_ = v_it_644_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg___boxed(lean_object* v___x_695_, lean_object* v___x_696_, lean_object* v_src_697_, lean_object* v___x_698_, lean_object* v_a_699_, lean_object* v_b_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_695_, v___x_696_, v_src_697_, v___x_698_, v_a_699_, v_b_700_);
lean_dec(v___x_696_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(lean_object* v___x_702_, lean_object* v___x_703_, lean_object* v_src_704_, lean_object* v___x_705_, lean_object* v_a_706_, lean_object* v_b_707_){
_start:
{
lean_object* v_it_709_; lean_object* v_out_710_; 
if (lean_obj_tag(v_a_706_) == 0)
{
lean_object* v_currPos_729_; lean_object* v_searcher_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_759_; 
v_currPos_729_ = lean_ctor_get(v_a_706_, 0);
v_searcher_730_ = lean_ctor_get(v_a_706_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v_a_706_);
if (v_isSharedCheck_759_ == 0)
{
v___x_732_ = v_a_706_;
v_isShared_733_ = v_isSharedCheck_759_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_searcher_730_);
lean_inc(v_currPos_729_);
lean_dec(v_a_706_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_759_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v_str_734_; lean_object* v_startInclusive_735_; lean_object* v_endExclusive_736_; lean_object* v___x_737_; uint8_t v_decide_738_; 
v_str_734_ = lean_ctor_get(v___x_702_, 0);
v_startInclusive_735_ = lean_ctor_get(v___x_702_, 1);
v_endExclusive_736_ = lean_ctor_get(v___x_702_, 2);
v___x_737_ = lean_nat_sub(v_endExclusive_736_, v_startInclusive_735_);
v_decide_738_ = lean_nat_dec_eq(v_searcher_730_, v___x_737_);
lean_dec(v___x_737_);
if (v_decide_738_ == 0)
{
lean_object* v___x_739_; uint32_t v___x_740_; uint32_t v___x_741_; uint8_t v___x_742_; 
v___x_739_ = lean_nat_add(v_startInclusive_735_, v_searcher_730_);
v___x_740_ = lean_string_utf8_get_fast(v_str_734_, v___x_739_);
v___x_741_ = 10;
v___x_742_ = lean_uint32_dec_eq(v___x_740_, v___x_741_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
lean_dec(v_searcher_730_);
v___x_743_ = lean_string_utf8_next_fast(v_str_734_, v___x_739_);
lean_dec(v___x_739_);
v___x_744_ = lean_nat_sub(v___x_743_, v_startInclusive_735_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 1, v___x_744_);
v___x_746_ = v___x_732_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_currPos_729_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_748_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; 
v___x_747_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_702_, v___x_703_, v_src_704_, v___x_705_, v___x_746_, v_b_707_);
return v___x_747_;
}
}
else
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v_slice_752_; lean_object* v_nextIt_754_; 
v___x_749_ = lean_string_utf8_next_fast(v_str_734_, v___x_739_);
v___x_750_ = lean_nat_sub(v___x_749_, v___x_739_);
lean_dec(v___x_739_);
v___x_751_ = lean_nat_add(v_searcher_730_, v___x_750_);
lean_dec(v___x_750_);
lean_dec(v_searcher_730_);
lean_inc_ref(v___x_702_);
v_slice_752_ = l_String_Slice_slice_x21(v___x_702_, v_currPos_729_, v___x_751_);
lean_dec(v_currPos_729_);
lean_inc(v___x_751_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 1, v___x_751_);
lean_ctor_set(v___x_732_, 0, v___x_751_);
v_nextIt_754_ = v___x_732_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_751_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v___x_751_);
v_nextIt_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
v_it_709_ = v_nextIt_754_;
v_out_710_ = v_slice_752_;
goto v___jp_708_;
}
}
}
else
{
uint8_t v_decide_756_; 
lean_del_object(v___x_732_);
lean_dec(v_searcher_730_);
v_decide_756_ = lean_nat_dec_eq(v_currPos_729_, v___x_703_);
if (v_decide_756_ == 0)
{
lean_object* v_slice_757_; lean_object* v___x_758_; 
lean_inc(v___x_705_);
lean_inc_ref(v_src_704_);
v_slice_757_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_757_, 0, v_src_704_);
lean_ctor_set(v_slice_757_, 1, v_currPos_729_);
lean_ctor_set(v_slice_757_, 2, v___x_705_);
v___x_758_ = lean_box(1);
v_it_709_ = v___x_758_;
v_out_710_ = v_slice_757_;
goto v___jp_708_;
}
else
{
lean_dec(v_currPos_729_);
lean_dec(v___x_705_);
lean_dec_ref(v_src_704_);
lean_dec_ref(v___x_702_);
return v_b_707_;
}
}
}
}
else
{
lean_dec(v___x_705_);
lean_dec_ref(v_src_704_);
lean_dec_ref(v___x_702_);
return v_b_707_;
}
v___jp_708_:
{
lean_object* v___x_711_; uint8_t v___x_712_; 
v___x_711_ = l_String_Slice_lines_lineMap(v_out_710_);
v___x_712_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; 
v___x_713_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_indentation(v___x_711_);
lean_dec_ref(v___x_711_);
if (lean_obj_tag(v_b_707_) == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
v___x_715_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_702_, v___x_703_, v_src_704_, v___x_705_, v_it_709_, v___x_714_);
return v___x_715_;
}
else
{
lean_object* v_val_716_; uint8_t v___x_717_; 
v_val_716_ = lean_ctor_get(v_b_707_, 0);
v___x_717_ = lean_nat_dec_le(v___x_713_, v_val_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; 
lean_dec(v___x_713_);
v___x_718_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_702_, v___x_703_, v_src_704_, v___x_705_, v_it_709_, v_b_707_);
return v___x_718_;
}
else
{
lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_726_; 
v_isSharedCheck_726_ = !lean_is_exclusive(v_b_707_);
if (v_isSharedCheck_726_ == 0)
{
lean_object* v_unused_727_; 
v_unused_727_ = lean_ctor_get(v_b_707_, 0);
lean_dec(v_unused_727_);
v___x_720_ = v_b_707_;
v_isShared_721_ = v_isSharedCheck_726_;
goto v_resetjp_719_;
}
else
{
lean_dec(v_b_707_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_726_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_723_; 
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v___x_713_);
v___x_723_ = v___x_720_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_713_);
v___x_723_ = v_reuseFailAlloc_725_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_724_; 
v___x_724_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_702_, v___x_703_, v_src_704_, v___x_705_, v_it_709_, v___x_723_);
return v___x_724_;
}
}
}
}
}
else
{
lean_object* v___x_728_; 
lean_dec_ref(v___x_711_);
v___x_728_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_702_, v___x_703_, v_src_704_, v___x_705_, v_it_709_, v_b_707_);
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg___boxed(lean_object* v___x_760_, lean_object* v___x_761_, lean_object* v_src_762_, lean_object* v___x_763_, lean_object* v_a_764_, lean_object* v_b_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_760_, v___x_761_, v_src_762_, v___x_763_, v_a_764_, v_b_765_);
lean_dec(v___x_761_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(lean_object* v___x_767_, lean_object* v_i_768_, lean_object* v_out_769_, lean_object* v_pending_770_, lean_object* v___y_771_, lean_object* v_____r_772_, lean_object* v_out_773_){
_start:
{
lean_object* v_str_774_; lean_object* v_startInclusive_775_; lean_object* v_endExclusive_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_str_774_ = lean_ctor_get(v___x_767_, 0);
v_startInclusive_775_ = lean_ctor_get(v___x_767_, 1);
v_endExclusive_776_ = lean_ctor_get(v___x_767_, 2);
v___x_777_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_i_768_, v_out_769_);
v___x_778_ = lean_string_append(v_out_773_, v___x_777_);
lean_dec_ref(v___x_777_);
lean_inc(v_pending_770_);
v___x_779_ = l_String_Slice_Pos_nextn(v___x_767_, v_pending_770_, v___y_771_);
v___x_780_ = lean_nat_add(v_startInclusive_775_, v___x_779_);
lean_dec(v___x_779_);
v___x_781_ = lean_string_utf8_extract_fast(v_str_774_, v___x_780_, v_endExclusive_776_);
lean_dec(v___x_780_);
v___x_782_ = lean_string_append(v___x_778_, v___x_781_);
lean_dec_ref(v___x_781_);
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v_pending_770_);
v___x_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0___boxed(lean_object* v___x_785_, lean_object* v_i_786_, lean_object* v_out_787_, lean_object* v_pending_788_, lean_object* v___y_789_, lean_object* v_____r_790_, lean_object* v_out_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_785_, v_i_786_, v_out_787_, v_pending_788_, v___y_789_, v_____r_790_, v_out_791_);
lean_dec_ref(v___x_785_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(lean_object* v_i_793_, lean_object* v___y_794_, lean_object* v___x_795_, lean_object* v___x_796_, lean_object* v_src_797_, lean_object* v___x_798_, lean_object* v_a_799_, lean_object* v_b_800_){
_start:
{
lean_object* v___y_802_; lean_object* v_val_803_; 
if (lean_obj_tag(v_a_799_) == 0)
{
lean_object* v_currPos_807_; lean_object* v_searcher_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_871_; 
v_currPos_807_ = lean_ctor_get(v_a_799_, 0);
v_searcher_808_ = lean_ctor_get(v_a_799_, 1);
v_isSharedCheck_871_ = !lean_is_exclusive(v_a_799_);
if (v_isSharedCheck_871_ == 0)
{
v___x_810_ = v_a_799_;
v_isShared_811_ = v_isSharedCheck_871_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_searcher_808_);
lean_inc(v_currPos_807_);
lean_dec(v_a_799_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_871_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_str_812_; lean_object* v_startInclusive_813_; lean_object* v_endExclusive_814_; lean_object* v_out_815_; lean_object* v_pending_816_; lean_object* v_it_818_; lean_object* v_out_819_; lean_object* v___x_849_; uint8_t v_decide_850_; 
v_str_812_ = lean_ctor_get(v___x_795_, 0);
v_startInclusive_813_ = lean_ctor_get(v___x_795_, 1);
v_endExclusive_814_ = lean_ctor_get(v___x_795_, 2);
v_out_815_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_pending_816_ = lean_unsigned_to_nat(0u);
v___x_849_ = lean_nat_sub(v_endExclusive_814_, v_startInclusive_813_);
v_decide_850_ = lean_nat_dec_eq(v_searcher_808_, v___x_849_);
lean_dec(v___x_849_);
if (v_decide_850_ == 0)
{
uint32_t v___x_851_; lean_object* v___x_852_; uint32_t v___x_853_; uint8_t v___x_854_; 
v___x_851_ = 10;
v___x_852_ = lean_nat_add(v_startInclusive_813_, v_searcher_808_);
v___x_853_ = lean_string_utf8_get_fast(v_str_812_, v___x_852_);
v___x_854_ = lean_uint32_dec_eq(v___x_853_, v___x_851_);
if (v___x_854_ == 0)
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_858_; 
lean_dec(v_searcher_808_);
v___x_855_ = lean_string_utf8_next_fast(v_str_812_, v___x_852_);
lean_dec(v___x_852_);
v___x_856_ = lean_nat_sub(v___x_855_, v_startInclusive_813_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_856_);
v___x_858_ = v___x_810_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_currPos_807_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v___x_856_);
v___x_858_ = v_reuseFailAlloc_860_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
v_a_799_ = v___x_858_;
goto _start;
}
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v_slice_864_; lean_object* v_nextIt_866_; 
v___x_861_ = lean_string_utf8_next_fast(v_str_812_, v___x_852_);
v___x_862_ = lean_nat_sub(v___x_861_, v___x_852_);
lean_dec(v___x_852_);
v___x_863_ = lean_nat_add(v_searcher_808_, v___x_862_);
lean_dec(v___x_862_);
lean_dec(v_searcher_808_);
lean_inc_ref(v___x_795_);
v_slice_864_ = l_String_Slice_slice_x21(v___x_795_, v_currPos_807_, v___x_863_);
lean_dec(v_currPos_807_);
lean_inc(v___x_863_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_863_);
lean_ctor_set(v___x_810_, 0, v___x_863_);
v_nextIt_866_ = v___x_810_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v___x_863_);
v_nextIt_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
v_it_818_ = v_nextIt_866_;
v_out_819_ = v_slice_864_;
goto v___jp_817_;
}
}
}
else
{
uint8_t v_decide_868_; 
lean_del_object(v___x_810_);
lean_dec(v_searcher_808_);
v_decide_868_ = lean_nat_dec_eq(v_currPos_807_, v___x_796_);
if (v_decide_868_ == 0)
{
lean_object* v_slice_869_; lean_object* v___x_870_; 
lean_inc(v___x_798_);
lean_inc_ref(v_src_797_);
v_slice_869_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_869_, 0, v_src_797_);
lean_ctor_set(v_slice_869_, 1, v_currPos_807_);
lean_ctor_set(v_slice_869_, 2, v___x_798_);
v___x_870_ = lean_box(1);
v_it_818_ = v___x_870_;
v_out_819_ = v_slice_869_;
goto v___jp_817_;
}
else
{
lean_dec(v_currPos_807_);
lean_dec(v___x_798_);
lean_dec_ref(v_src_797_);
lean_dec_ref(v___x_795_);
lean_dec(v___y_794_);
lean_dec(v_i_793_);
return v_b_800_;
}
}
v___jp_817_:
{
lean_object* v_fst_820_; lean_object* v_snd_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_848_; 
v_fst_820_ = lean_ctor_get(v_b_800_, 0);
v_snd_821_ = lean_ctor_get(v_b_800_, 1);
v_isSharedCheck_848_ = !lean_is_exclusive(v_b_800_);
if (v_isSharedCheck_848_ == 0)
{
v___x_823_ = v_b_800_;
v_isShared_824_ = v_isSharedCheck_848_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_snd_821_);
lean_inc(v_fst_820_);
lean_dec(v_b_800_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_848_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_825_ = l_String_Slice_lines_lineMap(v_out_819_);
v___x_826_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; uint8_t v___x_828_; 
lean_del_object(v___x_823_);
v___x_827_ = lean_string_utf8_byte_size(v_fst_820_);
v___x_828_ = lean_nat_dec_eq(v___x_827_, v_pending_816_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_829_ = lean_unsigned_to_nat(1u);
v___x_830_ = lean_nat_add(v_snd_821_, v___x_829_);
lean_dec(v_snd_821_);
v___x_831_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_830_, v_fst_820_);
v___x_832_ = lean_box(0);
lean_inc(v___y_794_);
lean_inc(v_i_793_);
v___x_833_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_825_, v_i_793_, v_out_815_, v_pending_816_, v___y_794_, v___x_832_, v___x_831_);
lean_dec_ref(v___x_825_);
v___y_802_ = v_it_818_;
v_val_803_ = v___x_833_;
goto v___jp_801_;
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_dec(v_snd_821_);
v___x_834_ = lean_box(0);
lean_inc(v___y_794_);
lean_inc(v_i_793_);
v___x_835_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_825_, v_i_793_, v_out_815_, v_pending_816_, v___y_794_, v___x_834_, v_fst_820_);
lean_dec_ref(v___x_825_);
v___y_802_ = v_it_818_;
v_val_803_ = v___x_835_;
goto v___jp_801_;
}
}
else
{
lean_object* v___x_836_; uint8_t v___x_837_; 
lean_dec_ref(v___x_825_);
v___x_836_ = lean_string_utf8_byte_size(v_fst_820_);
v___x_837_ = lean_nat_dec_eq(v___x_836_, v_pending_816_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_838_ = lean_unsigned_to_nat(1u);
v___x_839_ = lean_nat_add(v_snd_821_, v___x_838_);
lean_dec(v_snd_821_);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 1, v___x_839_);
v___x_841_ = v___x_823_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_fst_820_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v___x_839_);
v___x_841_ = v_reuseFailAlloc_843_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
v_a_799_ = v_it_818_;
v_b_800_ = v___x_841_;
goto _start;
}
}
else
{
lean_object* v___x_845_; 
if (v_isShared_824_ == 0)
{
v___x_845_ = v___x_823_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_fst_820_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_snd_821_);
v___x_845_ = v_reuseFailAlloc_847_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
v_a_799_ = v_it_818_;
v_b_800_ = v___x_845_;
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
lean_dec(v___x_798_);
lean_dec_ref(v_src_797_);
lean_dec_ref(v___x_795_);
lean_dec(v___y_794_);
lean_dec(v_i_793_);
return v_b_800_;
}
v___jp_801_:
{
if (lean_obj_tag(v_val_803_) == 0)
{
lean_object* v_a_804_; 
lean_dec(v___y_802_);
lean_dec(v___x_798_);
lean_dec_ref(v_src_797_);
lean_dec_ref(v___x_795_);
lean_dec(v___y_794_);
lean_dec(v_i_793_);
v_a_804_ = lean_ctor_get(v_val_803_, 0);
lean_inc(v_a_804_);
lean_dec_ref_known(v_val_803_, 1);
return v_a_804_;
}
else
{
lean_object* v_a_805_; 
v_a_805_ = lean_ctor_get(v_val_803_, 0);
lean_inc(v_a_805_);
lean_dec_ref_known(v_val_803_, 1);
v_a_799_ = v___y_802_;
v_b_800_ = v_a_805_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg___boxed(lean_object* v_i_872_, lean_object* v___y_873_, lean_object* v___x_874_, lean_object* v___x_875_, lean_object* v_src_876_, lean_object* v___x_877_, lean_object* v_a_878_, lean_object* v_b_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_872_, v___y_873_, v___x_874_, v___x_875_, v_src_876_, v___x_877_, v_a_878_, v_b_879_);
lean_dec(v___x_875_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(lean_object* v_i_881_, lean_object* v___y_882_, lean_object* v___x_883_, lean_object* v___x_884_, lean_object* v_src_885_, lean_object* v___x_886_, lean_object* v_a_887_, lean_object* v_b_888_){
_start:
{
lean_object* v___y_890_; lean_object* v_val_891_; 
if (lean_obj_tag(v_a_887_) == 0)
{
lean_object* v_currPos_895_; lean_object* v_searcher_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_959_; 
v_currPos_895_ = lean_ctor_get(v_a_887_, 0);
v_searcher_896_ = lean_ctor_get(v_a_887_, 1);
v_isSharedCheck_959_ = !lean_is_exclusive(v_a_887_);
if (v_isSharedCheck_959_ == 0)
{
v___x_898_ = v_a_887_;
v_isShared_899_ = v_isSharedCheck_959_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_searcher_896_);
lean_inc(v_currPos_895_);
lean_dec(v_a_887_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_959_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v_str_900_; lean_object* v_startInclusive_901_; lean_object* v_endExclusive_902_; lean_object* v_out_903_; lean_object* v_pending_904_; lean_object* v_it_906_; lean_object* v_out_907_; lean_object* v___x_937_; uint8_t v_decide_938_; 
v_str_900_ = lean_ctor_get(v___x_883_, 0);
v_startInclusive_901_ = lean_ctor_get(v___x_883_, 1);
v_endExclusive_902_ = lean_ctor_get(v___x_883_, 2);
v_out_903_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_pending_904_ = lean_unsigned_to_nat(0u);
v___x_937_ = lean_nat_sub(v_endExclusive_902_, v_startInclusive_901_);
v_decide_938_ = lean_nat_dec_eq(v_searcher_896_, v___x_937_);
lean_dec(v___x_937_);
if (v_decide_938_ == 0)
{
lean_object* v___x_939_; uint32_t v___x_940_; uint32_t v___x_941_; uint8_t v___x_942_; 
v___x_939_ = lean_nat_add(v_startInclusive_901_, v_searcher_896_);
v___x_940_ = lean_string_utf8_get_fast(v_str_900_, v___x_939_);
v___x_941_ = 10;
v___x_942_ = lean_uint32_dec_eq(v___x_940_, v___x_941_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
lean_dec(v_searcher_896_);
v___x_943_ = lean_string_utf8_next_fast(v_str_900_, v___x_939_);
lean_dec(v___x_939_);
v___x_944_ = lean_nat_sub(v___x_943_, v_startInclusive_901_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v___x_944_);
v___x_946_ = v___x_898_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_currPos_895_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_944_);
v___x_946_ = v_reuseFailAlloc_948_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; 
v___x_947_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_881_, v___y_882_, v___x_883_, v___x_884_, v_src_885_, v___x_886_, v___x_946_, v_b_888_);
return v___x_947_;
}
}
else
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v_slice_952_; lean_object* v_nextIt_954_; 
v___x_949_ = lean_string_utf8_next_fast(v_str_900_, v___x_939_);
v___x_950_ = lean_nat_sub(v___x_949_, v___x_939_);
lean_dec(v___x_939_);
v___x_951_ = lean_nat_add(v_searcher_896_, v___x_950_);
lean_dec(v___x_950_);
lean_dec(v_searcher_896_);
lean_inc_ref(v___x_883_);
v_slice_952_ = l_String_Slice_slice_x21(v___x_883_, v_currPos_895_, v___x_951_);
lean_dec(v_currPos_895_);
lean_inc(v___x_951_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v___x_951_);
lean_ctor_set(v___x_898_, 0, v___x_951_);
v_nextIt_954_ = v___x_898_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_951_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v___x_951_);
v_nextIt_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
v_it_906_ = v_nextIt_954_;
v_out_907_ = v_slice_952_;
goto v___jp_905_;
}
}
}
else
{
uint8_t v_decide_956_; 
lean_del_object(v___x_898_);
lean_dec(v_searcher_896_);
v_decide_956_ = lean_nat_dec_eq(v_currPos_895_, v___x_884_);
if (v_decide_956_ == 0)
{
lean_object* v_slice_957_; lean_object* v___x_958_; 
lean_inc(v___x_886_);
lean_inc_ref(v_src_885_);
v_slice_957_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_slice_957_, 0, v_src_885_);
lean_ctor_set(v_slice_957_, 1, v_currPos_895_);
lean_ctor_set(v_slice_957_, 2, v___x_886_);
v___x_958_ = lean_box(1);
v_it_906_ = v___x_958_;
v_out_907_ = v_slice_957_;
goto v___jp_905_;
}
else
{
lean_dec(v_currPos_895_);
lean_dec(v___x_886_);
lean_dec_ref(v_src_885_);
lean_dec_ref(v___x_883_);
lean_dec(v___y_882_);
lean_dec(v_i_881_);
return v_b_888_;
}
}
v___jp_905_:
{
lean_object* v_fst_908_; lean_object* v_snd_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_936_; 
v_fst_908_ = lean_ctor_get(v_b_888_, 0);
v_snd_909_ = lean_ctor_get(v_b_888_, 1);
v_isSharedCheck_936_ = !lean_is_exclusive(v_b_888_);
if (v_isSharedCheck_936_ == 0)
{
v___x_911_ = v_b_888_;
v_isShared_912_ = v_isSharedCheck_936_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_snd_909_);
lean_inc(v_fst_908_);
lean_dec(v_b_888_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_936_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_913_ = l_String_Slice_lines_lineMap(v_out_907_);
v___x_914_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank(v___x_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; uint8_t v___x_916_; 
lean_del_object(v___x_911_);
v___x_915_ = lean_string_utf8_byte_size(v_fst_908_);
v___x_916_ = lean_nat_dec_eq(v___x_915_, v_pending_904_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_917_ = lean_unsigned_to_nat(1u);
v___x_918_ = lean_nat_add(v_snd_909_, v___x_917_);
lean_dec(v_snd_909_);
v___x_919_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock_spec__0(v___x_918_, v_fst_908_);
v___x_920_ = lean_box(0);
lean_inc(v___y_882_);
lean_inc(v_i_881_);
v___x_921_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_913_, v_i_881_, v_out_903_, v_pending_904_, v___y_882_, v___x_920_, v___x_919_);
lean_dec_ref(v___x_913_);
v___y_890_ = v_it_906_;
v_val_891_ = v___x_921_;
goto v___jp_889_;
}
else
{
lean_object* v___x_922_; lean_object* v___x_923_; 
lean_dec(v_snd_909_);
v___x_922_ = lean_box(0);
lean_inc(v___y_882_);
lean_inc(v_i_881_);
v___x_923_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___lam__0(v___x_913_, v_i_881_, v_out_903_, v_pending_904_, v___y_882_, v___x_922_, v_fst_908_);
lean_dec_ref(v___x_913_);
v___y_890_ = v_it_906_;
v_val_891_ = v___x_923_;
goto v___jp_889_;
}
}
else
{
lean_object* v___x_924_; uint8_t v___x_925_; 
lean_dec_ref(v___x_913_);
v___x_924_ = lean_string_utf8_byte_size(v_fst_908_);
v___x_925_ = lean_nat_dec_eq(v___x_924_, v_pending_904_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_926_ = lean_unsigned_to_nat(1u);
v___x_927_ = lean_nat_add(v_snd_909_, v___x_926_);
lean_dec(v_snd_909_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v___x_927_);
v___x_929_ = v___x_911_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_fst_908_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v___x_927_);
v___x_929_ = v_reuseFailAlloc_931_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
lean_object* v___x_930_; 
v___x_930_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_881_, v___y_882_, v___x_883_, v___x_884_, v_src_885_, v___x_886_, v_it_906_, v___x_929_);
return v___x_930_;
}
}
else
{
lean_object* v___x_933_; 
if (v_isShared_912_ == 0)
{
v___x_933_ = v___x_911_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_fst_908_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_snd_909_);
v___x_933_ = v_reuseFailAlloc_935_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
lean_object* v___x_934_; 
v___x_934_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_881_, v___y_882_, v___x_883_, v___x_884_, v_src_885_, v___x_886_, v_it_906_, v___x_933_);
return v___x_934_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_886_);
lean_dec_ref(v_src_885_);
lean_dec_ref(v___x_883_);
lean_dec(v___y_882_);
lean_dec(v_i_881_);
return v_b_888_;
}
v___jp_889_:
{
if (lean_obj_tag(v_val_891_) == 0)
{
lean_object* v_a_892_; 
lean_dec(v___y_890_);
lean_dec(v___x_886_);
lean_dec_ref(v_src_885_);
lean_dec_ref(v___x_883_);
lean_dec(v___y_882_);
lean_dec(v_i_881_);
v_a_892_ = lean_ctor_get(v_val_891_, 0);
lean_inc(v_a_892_);
lean_dec_ref_known(v_val_891_, 1);
return v_a_892_;
}
else
{
lean_object* v_a_893_; lean_object* v___x_894_; 
v_a_893_ = lean_ctor_get(v_val_891_, 0);
lean_inc(v_a_893_);
lean_dec_ref_known(v_val_891_, 1);
v___x_894_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_881_, v___y_882_, v___x_883_, v___x_884_, v_src_885_, v___x_886_, v___y_890_, v_a_893_);
return v___x_894_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg___boxed(lean_object* v_i_960_, lean_object* v___y_961_, lean_object* v___x_962_, lean_object* v___x_963_, lean_object* v_src_964_, lean_object* v___x_965_, lean_object* v_a_966_, lean_object* v_b_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_960_, v___y_961_, v___x_962_, v___x_963_, v_src_964_, v___x_965_, v_a_966_, v_b_967_);
lean_dec(v___x_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(lean_object* v_i_972_, lean_object* v_src_973_){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___y_980_; lean_object* v___x_984_; 
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = lean_string_utf8_byte_size(v_src_973_);
lean_inc_ref_n(v_src_973_, 3);
v___x_976_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_976_, 0, v_src_973_);
lean_ctor_set(v___x_976_, 1, v___x_974_);
lean_ctor_set(v___x_976_, 2, v___x_975_);
v___x_977_ = lean_box(0);
v___x_978_ = l_String_lines(v_src_973_);
lean_inc(v___x_978_);
lean_inc_ref(v___x_976_);
v___x_984_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_976_, v___x_975_, v_src_973_, v___x_975_, v___x_978_, v___x_977_);
if (lean_obj_tag(v___x_984_) == 0)
{
v___y_980_ = v___x_974_;
goto v___jp_979_;
}
else
{
lean_object* v_val_985_; 
v_val_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc(v_val_985_);
lean_dec_ref_known(v___x_984_, 1);
v___y_980_ = v_val_985_;
goto v___jp_979_;
}
v___jp_979_:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v_fst_983_; 
v___x_981_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented___closed__0));
v___x_982_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_972_, v___y_980_, v___x_976_, v___x_975_, v_src_973_, v___x_975_, v___x_978_, v___x_981_);
v_fst_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_fst_983_);
lean_dec_ref(v___x_982_);
return v_fst_983_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0(lean_object* v_i_986_, lean_object* v___y_987_, lean_object* v___x_988_, lean_object* v___x_989_, lean_object* v_src_990_, lean_object* v___x_991_, lean_object* v_inst_992_, lean_object* v_R_993_, lean_object* v_a_994_, lean_object* v_b_995_, lean_object* v_c_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___redArg(v_i_986_, v___y_987_, v___x_988_, v___x_989_, v_src_990_, v___x_991_, v_a_994_, v_b_995_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0___boxed(lean_object* v_i_998_, lean_object* v___y_999_, lean_object* v___x_1000_, lean_object* v___x_1001_, lean_object* v_src_1002_, lean_object* v___x_1003_, lean_object* v_inst_1004_, lean_object* v_R_1005_, lean_object* v_a_1006_, lean_object* v_b_1007_, lean_object* v_c_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0(v_i_998_, v___y_999_, v___x_1000_, v___x_1001_, v_src_1002_, v___x_1003_, v_inst_1004_, v_R_1005_, v_a_1006_, v_b_1007_, v_c_1008_);
lean_dec(v___x_1001_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1(lean_object* v___x_1010_, lean_object* v___x_1011_, lean_object* v_src_1012_, lean_object* v___x_1013_, lean_object* v_inst_1014_, lean_object* v_R_1015_, lean_object* v_a_1016_, lean_object* v_b_1017_, lean_object* v_c_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___redArg(v___x_1010_, v___x_1011_, v_src_1012_, v___x_1013_, v_a_1016_, v_b_1017_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1___boxed(lean_object* v___x_1020_, lean_object* v___x_1021_, lean_object* v_src_1022_, lean_object* v___x_1023_, lean_object* v_inst_1024_, lean_object* v_R_1025_, lean_object* v_a_1026_, lean_object* v_b_1027_, lean_object* v_c_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1(v___x_1020_, v___x_1021_, v_src_1022_, v___x_1023_, v_inst_1024_, v_R_1025_, v_a_1026_, v_b_1027_, v_c_1028_);
lean_dec(v___x_1021_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0(lean_object* v_i_1030_, lean_object* v___y_1031_, lean_object* v___x_1032_, lean_object* v___x_1033_, lean_object* v_src_1034_, lean_object* v___x_1035_, lean_object* v_inst_1036_, lean_object* v_R_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_, lean_object* v_c_1040_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___redArg(v_i_1030_, v___y_1031_, v___x_1032_, v___x_1033_, v_src_1034_, v___x_1035_, v_a_1038_, v_b_1039_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0___boxed(lean_object* v_i_1042_, lean_object* v___y_1043_, lean_object* v___x_1044_, lean_object* v___x_1045_, lean_object* v_src_1046_, lean_object* v___x_1047_, lean_object* v_inst_1048_, lean_object* v_R_1049_, lean_object* v_a_1050_, lean_object* v_b_1051_, lean_object* v_c_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__0_spec__0(v_i_1042_, v___y_1043_, v___x_1044_, v___x_1045_, v_src_1046_, v___x_1047_, v_inst_1048_, v_R_1049_, v_a_1050_, v_b_1051_, v_c_1052_);
lean_dec(v___x_1045_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2(lean_object* v___x_1054_, lean_object* v___x_1055_, lean_object* v_src_1056_, lean_object* v___x_1057_, lean_object* v_inst_1058_, lean_object* v_R_1059_, lean_object* v_a_1060_, lean_object* v_b_1061_, lean_object* v_c_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___redArg(v___x_1054_, v___x_1055_, v_src_1056_, v___x_1057_, v_a_1060_, v_b_1061_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2___boxed(lean_object* v___x_1064_, lean_object* v___x_1065_, lean_object* v_src_1066_, lean_object* v___x_1067_, lean_object* v_inst_1068_, lean_object* v_R_1069_, lean_object* v_a_1070_, lean_object* v_b_1071_, lean_object* v_c_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented_spec__1_spec__2(v___x_1064_, v___x_1065_, v_src_1066_, v___x_1067_, v_inst_1068_, v_R_1069_, v_a_1070_, v_b_1071_, v_c_1072_);
lean_dec(v___x_1065_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(lean_object* v_x_1074_, lean_object* v_x_1075_){
_start:
{
lean_object* v_zero_1076_; uint8_t v_isZero_1077_; 
v_zero_1076_ = lean_unsigned_to_nat(0u);
v_isZero_1077_ = lean_nat_dec_eq(v_x_1074_, v_zero_1076_);
if (v_isZero_1077_ == 1)
{
lean_dec(v_x_1074_);
return v_x_1075_;
}
else
{
uint32_t v___x_1078_; lean_object* v_one_1079_; lean_object* v_n_1080_; lean_object* v___x_1081_; 
v___x_1078_ = 96;
v_one_1079_ = lean_unsigned_to_nat(1u);
v_n_1080_ = lean_nat_sub(v_x_1074_, v_one_1079_);
lean_dec(v_x_1074_);
v___x_1081_ = lean_string_push(v_x_1075_, v___x_1078_);
v_x_1074_ = v_n_1080_;
v_x_1075_ = v___x_1081_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(lean_object* v_value_1084_){
_start:
{
lean_object* v___y_1086_; lean_object* v___x_1100_; lean_object* v___x_1101_; uint8_t v___x_1108_; 
v___x_1100_ = lean_string_utf8_byte_size(v_value_1084_);
v___x_1101_ = lean_unsigned_to_nat(0u);
v___x_1108_ = lean_nat_dec_eq(v___x_1100_, v___x_1101_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1109_ = lean_unsigned_to_nat(1u);
v___x_1110_ = lean_nat_dec_le(v___x_1109_, v___x_1100_);
if (v___x_1110_ == 0)
{
goto v___jp_1102_;
}
else
{
lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1111_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0));
v___x_1112_ = lean_string_memcmp(v_value_1084_, v___x_1111_, v___x_1101_, v___x_1101_, v___x_1109_);
if (v___x_1112_ == 0)
{
goto v___jp_1102_;
}
else
{
goto v___jp_1094_;
}
}
}
else
{
lean_object* v___x_1113_; 
lean_dec_ref(v_value_1084_);
v___x_1113_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___y_1086_ = v___x_1113_;
goto v___jp_1085_;
}
v___jp_1085_:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v_delim_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1087_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_1088_ = l_Lean_Doc_longestBacktickRun(v___y_1086_);
v___x_1089_ = lean_unsigned_to_nat(1u);
v___x_1090_ = lean_nat_add(v___x_1088_, v___x_1089_);
lean_dec(v___x_1088_);
v_delim_1091_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(v___x_1090_, v___x_1087_);
lean_inc_ref(v_delim_1091_);
v___x_1092_ = lean_string_append(v_delim_1091_, v___y_1086_);
lean_dec_ref(v___y_1086_);
v___x_1093_ = lean_string_append(v___x_1092_, v_delim_1091_);
lean_dec_ref(v_delim_1091_);
return v___x_1093_;
}
v___jp_1094_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1095_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_1096_ = lean_string_append(v___x_1095_, v_value_1084_);
lean_dec_ref(v_value_1084_);
v___x_1097_ = lean_string_append(v___x_1096_, v___x_1095_);
v___y_1086_ = v___x_1097_;
goto v___jp_1085_;
}
v___jp_1098_:
{
uint8_t v___x_1099_; 
lean_inc_ref(v_value_1084_);
v___x_1099_ = l_Lean_Doc_versoCodeBoundarySpaces(v_value_1084_);
if (v___x_1099_ == 0)
{
v___y_1086_ = v_value_1084_;
goto v___jp_1085_;
}
else
{
goto v___jp_1094_;
}
}
v___jp_1102_:
{
lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = lean_unsigned_to_nat(1u);
v___x_1104_ = lean_nat_dec_le(v___x_1103_, v___x_1100_);
if (v___x_1104_ == 0)
{
goto v___jp_1098_;
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1105_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString___closed__0));
v___x_1106_ = lean_nat_sub(v___x_1100_, v___x_1103_);
v___x_1107_ = lean_string_memcmp(v_value_1084_, v___x_1105_, v___x_1106_, v___x_1101_, v___x_1103_);
lean_dec(v___x_1106_);
if (v___x_1107_ == 0)
{
goto v___jp_1098_;
}
else
{
goto v___jp_1094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(uint32_t v_char_1114_, lean_object* v_as_1115_, size_t v_i_1116_, size_t v_stop_1117_, lean_object* v_b_1118_){
_start:
{
lean_object* v___y_1120_; uint8_t v___x_1124_; 
v___x_1124_ = lean_usize_dec_eq(v_i_1116_, v_stop_1117_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = lean_array_uget_borrowed(v_as_1115_, v_i_1116_);
lean_inc(v___x_1125_);
v___x_1126_ = l_Lean_Doc_InlineView_of(v___x_1125_);
if (lean_obj_tag(v___x_1126_) == 1)
{
lean_object* v_val_1127_; 
v_val_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_val_1127_);
lean_dec_ref_known(v___x_1126_, 1);
switch(lean_obj_tag(v_val_1127_))
{
case 1:
{
lean_object* v_view_1128_; lean_object* v___y_1130_; uint32_t v___x_1135_; uint8_t v___x_1136_; 
v_view_1128_ = lean_ctor_get(v_val_1127_, 0);
lean_inc_ref(v_view_1128_);
lean_dec_ref_known(v_val_1127_, 1);
v___x_1135_ = 95;
v___x_1136_ = lean_uint32_dec_eq(v_char_1114_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_unsigned_to_nat(0u);
v___y_1130_ = v___x_1137_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_unsigned_to_nat(1u);
v___y_1130_ = v___x_1138_;
goto v___jp_1129_;
}
v___jp_1129_:
{
lean_object* v_content_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v_content_1131_ = lean_ctor_get(v_view_1128_, 2);
lean_inc_ref(v_content_1131_);
lean_dec_ref(v_view_1128_);
v___x_1132_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1114_, v_content_1131_);
lean_dec_ref(v_content_1131_);
v___x_1133_ = lean_nat_add(v___y_1130_, v___x_1132_);
lean_dec(v___x_1132_);
v___x_1134_ = lean_nat_dec_le(v_b_1118_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_dec(v___x_1133_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
else
{
lean_dec(v_b_1118_);
v___y_1120_ = v___x_1133_;
goto v___jp_1119_;
}
}
}
case 2:
{
lean_object* v_view_1139_; lean_object* v___y_1141_; uint32_t v___x_1146_; uint8_t v___x_1147_; 
v_view_1139_ = lean_ctor_get(v_val_1127_, 0);
lean_inc_ref(v_view_1139_);
lean_dec_ref_known(v_val_1127_, 1);
v___x_1146_ = 42;
v___x_1147_ = lean_uint32_dec_eq(v_char_1114_, v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; 
v___x_1148_ = lean_unsigned_to_nat(0u);
v___y_1141_ = v___x_1148_;
goto v___jp_1140_;
}
else
{
lean_object* v___x_1149_; 
v___x_1149_ = lean_unsigned_to_nat(1u);
v___y_1141_ = v___x_1149_;
goto v___jp_1140_;
}
v___jp_1140_:
{
lean_object* v_content_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; 
v_content_1142_ = lean_ctor_get(v_view_1139_, 2);
lean_inc_ref(v_content_1142_);
lean_dec_ref(v_view_1139_);
v___x_1143_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1114_, v_content_1142_);
lean_dec_ref(v_content_1142_);
v___x_1144_ = lean_nat_add(v___y_1141_, v___x_1143_);
lean_dec(v___x_1143_);
v___x_1145_ = lean_nat_dec_le(v_b_1118_, v___x_1144_);
if (v___x_1145_ == 0)
{
lean_dec(v___x_1144_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
else
{
lean_dec(v_b_1118_);
v___y_1120_ = v___x_1144_;
goto v___jp_1119_;
}
}
}
case 5:
{
lean_object* v_view_1150_; lean_object* v_content_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v_view_1150_ = lean_ctor_get(v_val_1127_, 0);
lean_inc_ref(v_view_1150_);
lean_dec_ref_known(v_val_1127_, 1);
v_content_1151_ = lean_ctor_get(v_view_1150_, 2);
lean_inc_ref(v_content_1151_);
lean_dec_ref(v_view_1150_);
v___x_1152_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1114_, v_content_1151_);
lean_dec_ref(v_content_1151_);
v___x_1153_ = lean_nat_dec_le(v_b_1118_, v___x_1152_);
if (v___x_1153_ == 0)
{
lean_dec(v___x_1152_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
else
{
lean_dec(v_b_1118_);
v___y_1120_ = v___x_1152_;
goto v___jp_1119_;
}
}
case 9:
{
lean_object* v_view_1154_; lean_object* v_content_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; 
v_view_1154_ = lean_ctor_get(v_val_1127_, 0);
lean_inc_ref(v_view_1154_);
lean_dec_ref_known(v_val_1127_, 1);
v_content_1155_ = lean_ctor_get(v_view_1154_, 6);
lean_inc_ref(v_content_1155_);
lean_dec_ref(v_view_1154_);
v___x_1156_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1114_, v_content_1155_);
lean_dec_ref(v_content_1155_);
v___x_1157_ = lean_nat_dec_le(v_b_1118_, v___x_1156_);
if (v___x_1157_ == 0)
{
lean_dec(v___x_1156_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
else
{
lean_dec(v_b_1118_);
v___y_1120_ = v___x_1156_;
goto v___jp_1119_;
}
}
default: 
{
lean_dec(v_val_1127_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
}
}
else
{
lean_dec(v___x_1126_);
v___y_1120_ = v_b_1118_;
goto v___jp_1119_;
}
}
else
{
return v_b_1118_;
}
v___jp_1119_:
{
size_t v___x_1121_; size_t v___x_1122_; 
v___x_1121_ = ((size_t)1ULL);
v___x_1122_ = lean_usize_add(v_i_1116_, v___x_1121_);
v_i_1116_ = v___x_1122_;
v_b_1118_ = v___y_1120_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(uint32_t v_char_1158_, lean_object* v_inls_1159_){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; uint8_t v___x_1162_; 
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = lean_array_get_size(v_inls_1159_);
v___x_1162_ = lean_nat_dec_lt(v___x_1160_, v___x_1161_);
if (v___x_1162_ == 0)
{
return v___x_1160_;
}
else
{
size_t v___x_1163_; size_t v___x_1164_; lean_object* v___x_1165_; 
v___x_1163_ = ((size_t)0ULL);
v___x_1164_ = lean_usize_of_nat(v___x_1161_);
v___x_1165_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(v_char_1158_, v_inls_1159_, v___x_1163_, v___x_1164_, v___x_1160_);
return v___x_1165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth___boxed(lean_object* v_char_1166_, lean_object* v_inls_1167_){
_start:
{
uint32_t v_char_boxed_1168_; lean_object* v_res_1169_; 
v_char_boxed_1168_ = lean_unbox_uint32(v_char_1166_);
lean_dec(v_char_1166_);
v_res_1169_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_boxed_1168_, v_inls_1167_);
lean_dec_ref(v_inls_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0___boxed(lean_object* v_char_1170_, lean_object* v_as_1171_, lean_object* v_i_1172_, lean_object* v_stop_1173_, lean_object* v_b_1174_){
_start:
{
uint32_t v_char_boxed_1175_; size_t v_i_boxed_1176_; size_t v_stop_boxed_1177_; lean_object* v_res_1178_; 
v_char_boxed_1175_ = lean_unbox_uint32(v_char_1170_);
lean_dec(v_char_1170_);
v_i_boxed_1176_ = lean_unbox_usize(v_i_1172_);
lean_dec(v_i_1172_);
v_stop_boxed_1177_ = lean_unbox_usize(v_stop_1173_);
lean_dec(v_stop_1173_);
v_res_1178_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth_spec__0(v_char_boxed_1175_, v_as_1171_, v_i_boxed_1176_, v_stop_boxed_1177_, v_b_1174_);
lean_dec_ref(v_as_1171_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(uint32_t v_char_1179_, lean_object* v_inls_1180_){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_unsigned_to_nat(1u);
v___x_1182_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun_depth(v_char_1179_, v_inls_1180_);
v___x_1183_ = lean_nat_add(v___x_1181_, v___x_1182_);
lean_dec(v___x_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun___boxed(lean_object* v_char_1184_, lean_object* v_inls_1185_){
_start:
{
uint32_t v_char_boxed_1186_; lean_object* v_res_1187_; 
v_char_boxed_1186_ = lean_unbox_uint32(v_char_1184_);
lean_dec(v_char_1184_);
v_res_1187_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(v_char_boxed_1186_, v_inls_1185_);
lean_dec_ref(v_inls_1185_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(lean_object* v_as_1188_, size_t v_i_1189_, size_t v_stop_1190_, lean_object* v_b_1191_){
_start:
{
lean_object* v___y_1193_; uint8_t v___x_1197_; 
v___x_1197_ = lean_usize_dec_eq(v_i_1189_, v_stop_1190_);
if (v___x_1197_ == 0)
{
lean_object* v___x_1198_; lean_object* v_contents_1199_; lean_object* v___x_1200_; uint8_t v___x_1201_; 
v___x_1198_ = lean_array_uget_borrowed(v_as_1188_, v_i_1189_);
v_contents_1199_ = lean_ctor_get(v___x_1198_, 2);
v___x_1200_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_contents_1199_);
v___x_1201_ = lean_nat_dec_le(v_b_1191_, v___x_1200_);
if (v___x_1201_ == 0)
{
lean_dec(v___x_1200_);
v___y_1193_ = v_b_1191_;
goto v___jp_1192_;
}
else
{
lean_dec(v_b_1191_);
v___y_1193_ = v___x_1200_;
goto v___jp_1192_;
}
}
else
{
return v_b_1191_;
}
v___jp_1192_:
{
size_t v___x_1194_; size_t v___x_1195_; 
v___x_1194_ = ((size_t)1ULL);
v___x_1195_ = lean_usize_add(v_i_1189_, v___x_1194_);
v_i_1189_ = v___x_1195_;
v_b_1191_ = v___y_1193_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(lean_object* v_as_1202_, size_t v_i_1203_, size_t v_stop_1204_, lean_object* v_b_1205_){
_start:
{
lean_object* v___y_1207_; uint8_t v___x_1211_; 
v___x_1211_ = lean_usize_dec_eq(v_i_1203_, v_stop_1204_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; lean_object* v_contents_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v___x_1212_ = lean_array_uget_borrowed(v_as_1202_, v_i_1203_);
v_contents_1213_ = lean_ctor_get(v___x_1212_, 2);
v___x_1214_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_contents_1213_);
v___x_1215_ = lean_nat_dec_le(v_b_1205_, v___x_1214_);
if (v___x_1215_ == 0)
{
lean_dec(v___x_1214_);
v___y_1207_ = v_b_1205_;
goto v___jp_1206_;
}
else
{
lean_dec(v_b_1205_);
v___y_1207_ = v___x_1214_;
goto v___jp_1206_;
}
}
else
{
return v_b_1205_;
}
v___jp_1206_:
{
size_t v___x_1208_; size_t v___x_1209_; 
v___x_1208_ = ((size_t)1ULL);
v___x_1209_ = lean_usize_add(v_i_1203_, v___x_1208_);
v_i_1203_ = v___x_1209_;
v_b_1205_ = v___y_1207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(lean_object* v_as_1216_, size_t v_i_1217_, size_t v_stop_1218_, lean_object* v_b_1219_){
_start:
{
lean_object* v___y_1221_; uint8_t v___x_1225_; 
v___x_1225_ = lean_usize_dec_eq(v_i_1217_, v_stop_1218_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v_desc_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v___x_1226_ = lean_array_uget_borrowed(v_as_1216_, v_i_1217_);
v_desc_1227_ = lean_ctor_get(v___x_1226_, 3);
v___x_1228_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_desc_1227_);
v___x_1229_ = lean_nat_dec_le(v_b_1219_, v___x_1228_);
if (v___x_1229_ == 0)
{
lean_dec(v___x_1228_);
v___y_1221_ = v_b_1219_;
goto v___jp_1220_;
}
else
{
lean_dec(v_b_1219_);
v___y_1221_ = v___x_1228_;
goto v___jp_1220_;
}
}
else
{
return v_b_1219_;
}
v___jp_1220_:
{
size_t v___x_1222_; size_t v___x_1223_; 
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_add(v_i_1217_, v___x_1222_);
v_i_1217_ = v___x_1223_;
v_b_1219_ = v___y_1221_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(lean_object* v_as_1230_, size_t v_i_1231_, size_t v_stop_1232_, lean_object* v_b_1233_){
_start:
{
lean_object* v___y_1235_; lean_object* v___y_1240_; uint8_t v___x_1244_; 
v___x_1244_ = lean_usize_dec_eq(v_i_1231_, v_stop_1232_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1245_ = lean_array_uget_borrowed(v_as_1230_, v_i_1231_);
lean_inc(v___x_1245_);
v___x_1246_ = l_Lean_Doc_BlockView_of(v___x_1245_);
if (lean_obj_tag(v___x_1246_) == 1)
{
lean_object* v_val_1247_; 
v_val_1247_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_val_1247_);
lean_dec_ref_known(v___x_1246_, 1);
switch(lean_obj_tag(v_val_1247_))
{
case 6:
{
lean_object* v_view_1248_; lean_object* v_content_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v_view_1248_ = lean_ctor_get(v_val_1247_, 0);
lean_inc_ref(v_view_1248_);
lean_dec_ref_known(v_val_1247_, 1);
v_content_1249_ = lean_ctor_get(v_view_1248_, 4);
lean_inc_ref(v_content_1249_);
lean_dec_ref(v_view_1248_);
v___x_1250_ = lean_unsigned_to_nat(3u);
v___x_1251_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_content_1249_);
lean_dec_ref(v_content_1249_);
v___x_1252_ = lean_nat_dec_le(v___x_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_dec(v___x_1251_);
v___y_1240_ = v___x_1250_;
goto v___jp_1239_;
}
else
{
v___y_1240_ = v___x_1251_;
goto v___jp_1239_;
}
}
case 4:
{
lean_object* v_view_1253_; lean_object* v_content_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v_view_1253_ = lean_ctor_get(v_val_1247_, 0);
lean_inc_ref(v_view_1253_);
lean_dec_ref_known(v_val_1247_, 1);
v_content_1254_ = lean_ctor_get(v_view_1253_, 2);
lean_inc_ref(v_content_1254_);
lean_dec_ref(v_view_1253_);
v___x_1255_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_content_1254_);
lean_dec_ref(v_content_1254_);
v___x_1256_ = lean_nat_dec_le(v_b_1233_, v___x_1255_);
if (v___x_1256_ == 0)
{
lean_dec(v___x_1255_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
lean_dec(v_b_1233_);
v___y_1235_ = v___x_1255_;
goto v___jp_1234_;
}
}
case 1:
{
lean_object* v_view_1257_; lean_object* v_items_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v_view_1257_ = lean_ctor_get(v_val_1247_, 0);
lean_inc_ref(v_view_1257_);
lean_dec_ref_known(v_val_1247_, 1);
v_items_1258_ = lean_ctor_get(v_view_1257_, 1);
lean_inc_ref(v_items_1258_);
lean_dec_ref(v_view_1257_);
v___x_1259_ = lean_unsigned_to_nat(0u);
v___x_1260_ = lean_array_get_size(v_items_1258_);
v___x_1261_ = lean_nat_dec_lt(v___x_1259_, v___x_1260_);
if (v___x_1261_ == 0)
{
lean_dec_ref(v_items_1258_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
size_t v___x_1262_; size_t v___x_1263_; lean_object* v___x_1264_; 
v___x_1262_ = ((size_t)0ULL);
v___x_1263_ = lean_usize_of_nat(v___x_1260_);
v___x_1264_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(v_items_1258_, v___x_1262_, v___x_1263_, v_b_1233_);
lean_dec_ref(v_items_1258_);
v___y_1235_ = v___x_1264_;
goto v___jp_1234_;
}
}
case 2:
{
lean_object* v_view_1265_; lean_object* v_items_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; 
v_view_1265_ = lean_ctor_get(v_val_1247_, 0);
lean_inc_ref(v_view_1265_);
lean_dec_ref_known(v_val_1247_, 1);
v_items_1266_ = lean_ctor_get(v_view_1265_, 2);
lean_inc_ref(v_items_1266_);
lean_dec_ref(v_view_1265_);
v___x_1267_ = lean_unsigned_to_nat(0u);
v___x_1268_ = lean_array_get_size(v_items_1266_);
v___x_1269_ = lean_nat_dec_lt(v___x_1267_, v___x_1268_);
if (v___x_1269_ == 0)
{
lean_dec_ref(v_items_1266_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
size_t v___x_1270_; size_t v___x_1271_; lean_object* v___x_1272_; 
v___x_1270_ = ((size_t)0ULL);
v___x_1271_ = lean_usize_of_nat(v___x_1268_);
v___x_1272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(v_items_1266_, v___x_1270_, v___x_1271_, v_b_1233_);
lean_dec_ref(v_items_1266_);
v___y_1235_ = v___x_1272_;
goto v___jp_1234_;
}
}
case 3:
{
lean_object* v_view_1273_; lean_object* v_items_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v_view_1273_ = lean_ctor_get(v_val_1247_, 0);
lean_inc_ref(v_view_1273_);
lean_dec_ref_known(v_val_1247_, 1);
v_items_1274_ = lean_ctor_get(v_view_1273_, 1);
lean_inc_ref(v_items_1274_);
lean_dec_ref(v_view_1273_);
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = lean_array_get_size(v_items_1274_);
v___x_1277_ = lean_nat_dec_lt(v___x_1275_, v___x_1276_);
if (v___x_1277_ == 0)
{
lean_dec_ref(v_items_1274_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
size_t v___x_1278_; size_t v___x_1279_; lean_object* v___x_1280_; 
v___x_1278_ = ((size_t)0ULL);
v___x_1279_ = lean_usize_of_nat(v___x_1276_);
v___x_1280_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(v_items_1274_, v___x_1278_, v___x_1279_, v_b_1233_);
lean_dec_ref(v_items_1274_);
v___y_1235_ = v___x_1280_;
goto v___jp_1234_;
}
}
default: 
{
lean_dec(v_val_1247_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
}
}
else
{
lean_dec(v___x_1246_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
}
else
{
return v_b_1233_;
}
v___jp_1234_:
{
size_t v___x_1236_; size_t v___x_1237_; 
v___x_1236_ = ((size_t)1ULL);
v___x_1237_ = lean_usize_add(v_i_1231_, v___x_1236_);
v_i_1231_ = v___x_1237_;
v_b_1233_ = v___y_1235_;
goto _start;
}
v___jp_1239_:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; 
v___x_1241_ = lean_unsigned_to_nat(1u);
v___x_1242_ = lean_nat_add(v___y_1240_, v___x_1241_);
lean_dec(v___y_1240_);
v___x_1243_ = lean_nat_dec_le(v_b_1233_, v___x_1242_);
if (v___x_1243_ == 0)
{
lean_dec(v___x_1242_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
lean_dec(v_b_1233_);
v___y_1235_ = v___x_1242_;
goto v___jp_1234_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(lean_object* v_blks_1281_){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
v___x_1282_ = lean_unsigned_to_nat(0u);
v___x_1283_ = lean_array_get_size(v_blks_1281_);
v___x_1284_ = lean_nat_dec_lt(v___x_1282_, v___x_1283_);
if (v___x_1284_ == 0)
{
return v___x_1282_;
}
else
{
size_t v___x_1285_; size_t v___x_1286_; lean_object* v___x_1287_; 
v___x_1285_ = ((size_t)0ULL);
v___x_1286_ = lean_usize_of_nat(v___x_1283_);
v___x_1287_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(v_blks_1281_, v___x_1285_, v___x_1286_, v___x_1282_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest___boxed(lean_object* v_blks_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_blks_1288_);
lean_dec_ref(v_blks_1288_);
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0___boxed(lean_object* v_as_1290_, lean_object* v_i_1291_, lean_object* v_stop_1292_, lean_object* v_b_1293_){
_start:
{
size_t v_i_boxed_1294_; size_t v_stop_boxed_1295_; lean_object* v_res_1296_; 
v_i_boxed_1294_ = lean_unbox_usize(v_i_1291_);
lean_dec(v_i_1291_);
v_stop_boxed_1295_ = lean_unbox_usize(v_stop_1292_);
lean_dec(v_stop_1292_);
v_res_1296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__0(v_as_1290_, v_i_boxed_1294_, v_stop_boxed_1295_, v_b_1293_);
lean_dec_ref(v_as_1290_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1___boxed(lean_object* v_as_1297_, lean_object* v_i_1298_, lean_object* v_stop_1299_, lean_object* v_b_1300_){
_start:
{
size_t v_i_boxed_1301_; size_t v_stop_boxed_1302_; lean_object* v_res_1303_; 
v_i_boxed_1301_ = lean_unbox_usize(v_i_1298_);
lean_dec(v_i_1298_);
v_stop_boxed_1302_ = lean_unbox_usize(v_stop_1299_);
lean_dec(v_stop_1299_);
v_res_1303_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__1(v_as_1297_, v_i_boxed_1301_, v_stop_boxed_1302_, v_b_1300_);
lean_dec_ref(v_as_1297_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2___boxed(lean_object* v_as_1304_, lean_object* v_i_1305_, lean_object* v_stop_1306_, lean_object* v_b_1307_){
_start:
{
size_t v_i_boxed_1308_; size_t v_stop_boxed_1309_; lean_object* v_res_1310_; 
v_i_boxed_1308_ = lean_unbox_usize(v_i_1305_);
lean_dec(v_i_1305_);
v_stop_boxed_1309_ = lean_unbox_usize(v_stop_1306_);
lean_dec(v_stop_1306_);
v_res_1310_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__2(v_as_1304_, v_i_boxed_1308_, v_stop_boxed_1309_, v_b_1307_);
lean_dec_ref(v_as_1304_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3___boxed(lean_object* v_as_1311_, lean_object* v_i_1312_, lean_object* v_stop_1313_, lean_object* v_b_1314_){
_start:
{
size_t v_i_boxed_1315_; size_t v_stop_boxed_1316_; lean_object* v_res_1317_; 
v_i_boxed_1315_ = lean_unbox_usize(v_i_1312_);
lean_dec(v_i_1312_);
v_stop_boxed_1316_ = lean_unbox_usize(v_stop_1313_);
lean_dec(v_stop_1313_);
v_res_1317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest_spec__3(v_as_1311_, v_i_boxed_1315_, v_stop_boxed_1316_, v_b_1314_);
lean_dec_ref(v_as_1311_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(lean_object* v_blks_1318_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1319_ = lean_unsigned_to_nat(3u);
v___x_1320_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun_deepest(v_blks_1318_);
v___x_1321_ = lean_nat_dec_le(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_dec(v___x_1320_);
return v___x_1319_;
}
else
{
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun___boxed(lean_object* v_blks_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(v_blks_1322_);
lean_dec_ref(v_blks_1322_);
return v_res_1323_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(lean_object* v_inl_1324_){
_start:
{
lean_object* v___x_1325_; 
lean_inc(v_inl_1324_);
v___x_1325_ = l_Lean_Doc_LinebreakView_of(v_inl_1324_);
if (lean_obj_tag(v___x_1325_) == 1)
{
uint8_t v___x_1326_; 
lean_dec_ref_known(v___x_1325_, 1);
lean_dec(v_inl_1324_);
v___x_1326_ = 1;
return v___x_1326_;
}
else
{
lean_object* v___x_1327_; 
lean_dec(v___x_1325_);
v___x_1327_ = l_Lean_Doc_TextView_of(v_inl_1324_);
if (lean_obj_tag(v___x_1327_) == 1)
{
lean_object* v_val_1328_; uint8_t v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; uint8_t v_decide_1336_; 
v_val_1328_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_val_1328_);
lean_dec_ref_known(v___x_1327_, 1);
v___x_1329_ = 1;
v___x_1330_ = l_Lean_Doc_TextView_getVersoText(v_val_1328_);
lean_dec(v_val_1328_);
v___x_1331_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v___x_1329_, v___x_1330_);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = lean_string_utf8_byte_size(v___x_1331_);
v___x_1334_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1331_);
lean_ctor_set(v___x_1334_, 1, v___x_1332_);
lean_ctor_set(v___x_1334_, 2, v___x_1333_);
v___x_1335_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v___x_1334_, v___x_1332_);
lean_dec_ref_known(v___x_1334_, 3);
v_decide_1336_ = lean_nat_dec_eq(v___x_1335_, v___x_1333_);
lean_dec(v___x_1335_);
return v_decide_1336_;
}
else
{
uint8_t v___x_1337_; 
lean_dec(v___x_1327_);
v___x_1337_ = 0;
return v___x_1337_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank___boxed(lean_object* v_inl_1338_){
_start:
{
uint8_t v_res_1339_; lean_object* v_r_1340_; 
v_res_1339_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(v_inl_1338_);
v_r_1340_ = lean_box(v_res_1339_);
return v_r_1340_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(lean_object* v_stx_1341_){
_start:
{
lean_object* v___x_1342_; 
v___x_1342_ = l_Lean_Doc_BlockView_of(v_stx_1341_);
if (lean_obj_tag(v___x_1342_) == 1)
{
lean_object* v_val_1343_; 
v_val_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc(v_val_1343_);
lean_dec_ref_known(v___x_1342_, 1);
switch(lean_obj_tag(v_val_1343_))
{
case 8:
{
uint8_t v___x_1344_; 
lean_dec_ref_known(v_val_1343_, 1);
v___x_1344_ = 1;
return v___x_1344_;
}
case 9:
{
uint8_t v___x_1345_; 
lean_dec_ref_known(v_val_1343_, 1);
v___x_1345_ = 1;
return v___x_1345_;
}
case 10:
{
uint8_t v___x_1346_; 
lean_dec_ref_known(v_val_1343_, 1);
v___x_1346_ = 1;
return v___x_1346_;
}
case 11:
{
uint8_t v___x_1347_; 
lean_dec_ref_known(v_val_1343_, 1);
v___x_1347_ = 1;
return v___x_1347_;
}
default: 
{
uint8_t v___x_1348_; 
lean_dec(v_val_1343_);
v___x_1348_ = 0;
return v___x_1348_;
}
}
}
else
{
uint8_t v___x_1349_; 
lean_dec(v___x_1342_);
v___x_1349_ = 0;
return v___x_1349_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart___boxed(lean_object* v_stx_1350_){
_start:
{
uint8_t v_res_1351_; lean_object* v_r_1352_; 
v_res_1351_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(v_stx_1350_);
v_r_1352_ = lean_box(v_res_1351_);
return v_r_1352_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(lean_object* v_inl_1353_){
_start:
{
lean_object* v___x_1354_; 
lean_inc(v_inl_1353_);
v___x_1354_ = l_Lean_Doc_LinebreakView_of(v_inl_1353_);
if (lean_obj_tag(v___x_1354_) == 1)
{
uint8_t v___x_1355_; 
lean_dec_ref_known(v___x_1354_, 1);
lean_dec(v_inl_1353_);
v___x_1355_ = 1;
return v___x_1355_;
}
else
{
lean_object* v___x_1356_; 
lean_dec(v___x_1354_);
v___x_1356_ = l_Lean_Doc_TextView_of(v_inl_1353_);
if (lean_obj_tag(v___x_1356_) == 1)
{
lean_object* v_val_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; uint8_t v_decide_1363_; 
v_val_1357_ = lean_ctor_get(v___x_1356_, 0);
lean_inc(v_val_1357_);
lean_dec_ref_known(v___x_1356_, 1);
v___x_1358_ = l_Lean_Doc_TextView_getVersoTextSource(v_val_1357_);
lean_dec(v_val_1357_);
v___x_1359_ = lean_unsigned_to_nat(0u);
v___x_1360_ = lean_string_utf8_byte_size(v___x_1358_);
v___x_1361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1358_);
lean_ctor_set(v___x_1361_, 1, v___x_1359_);
lean_ctor_set(v___x_1361_, 2, v___x_1360_);
v___x_1362_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blank_spec__0(v___x_1361_, v___x_1359_);
lean_dec_ref_known(v___x_1361_, 3);
v_decide_1363_ = lean_nat_dec_eq(v___x_1362_, v___x_1360_);
lean_dec(v___x_1362_);
return v_decide_1363_;
}
else
{
uint8_t v___x_1364_; 
lean_dec(v___x_1356_);
v___x_1364_ = 0;
return v___x_1364_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline___boxed(lean_object* v_inl_1365_){
_start:
{
uint8_t v_res_1366_; lean_object* v_r_1367_; 
v_res_1366_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v_inl_1365_);
v_r_1367_ = lean_box(v_res_1366_);
return v_r_1367_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(lean_object* v_as_1368_, size_t v_i_1369_, size_t v_stop_1370_){
_start:
{
uint8_t v___x_1371_; 
v___x_1371_ = lean_usize_dec_eq(v_i_1369_, v_stop_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = lean_array_uget_borrowed(v_as_1368_, v_i_1369_);
lean_inc(v___x_1372_);
v___x_1373_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v___x_1372_);
if (v___x_1373_ == 0)
{
uint8_t v___x_1374_; 
v___x_1374_ = 1;
return v___x_1374_;
}
else
{
size_t v___x_1375_; size_t v___x_1376_; 
v___x_1375_ = ((size_t)1ULL);
v___x_1376_ = lean_usize_add(v_i_1369_, v___x_1375_);
v_i_1369_ = v___x_1376_;
goto _start;
}
}
else
{
uint8_t v___x_1378_; 
v___x_1378_ = 0;
return v___x_1378_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0___boxed(lean_object* v_as_1379_, lean_object* v_i_1380_, lean_object* v_stop_1381_){
_start:
{
size_t v_i_boxed_1382_; size_t v_stop_boxed_1383_; uint8_t v_res_1384_; lean_object* v_r_1385_; 
v_i_boxed_1382_ = lean_unbox_usize(v_i_1380_);
lean_dec(v_i_1380_);
v_stop_boxed_1383_ = lean_unbox_usize(v_stop_1381_);
lean_dec(v_stop_1381_);
v_res_1384_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(v_as_1379_, v_i_boxed_1382_, v_stop_boxed_1383_);
lean_dec_ref(v_as_1379_);
v_r_1385_ = lean_box(v_res_1384_);
return v_r_1385_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(lean_object* v_stx_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_Lean_Doc_ParaView_of(v_stx_1386_);
if (lean_obj_tag(v___x_1387_) == 1)
{
lean_object* v_val_1388_; lean_object* v_content_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v_val_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_val_1388_);
lean_dec_ref_known(v___x_1387_, 1);
v_content_1389_ = lean_ctor_get(v_val_1388_, 1);
lean_inc_ref(v_content_1389_);
lean_dec(v_val_1388_);
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1391_ = lean_array_get_size(v_content_1389_);
v___x_1392_ = lean_nat_dec_lt(v___x_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
uint8_t v___x_1393_; 
lean_dec_ref(v_content_1389_);
v___x_1393_ = 1;
return v___x_1393_;
}
else
{
if (v___x_1392_ == 0)
{
lean_dec_ref(v_content_1389_);
return v___x_1392_;
}
else
{
size_t v___x_1394_; size_t v___x_1395_; uint8_t v___x_1396_; 
v___x_1394_ = ((size_t)0ULL);
v___x_1395_ = lean_usize_of_nat(v___x_1391_);
v___x_1396_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph_spec__0(v_content_1389_, v___x_1394_, v___x_1395_);
lean_dec_ref(v_content_1389_);
if (v___x_1396_ == 0)
{
return v___x_1392_;
}
else
{
uint8_t v___x_1397_; 
v___x_1397_ = 0;
return v___x_1397_;
}
}
}
}
else
{
uint8_t v___x_1398_; 
lean_dec(v___x_1387_);
v___x_1398_ = 0;
return v___x_1398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph___boxed(lean_object* v_stx_1399_){
_start:
{
uint8_t v_res_1400_; lean_object* v_r_1401_; 
v_res_1400_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v_stx_1399_);
v_r_1401_ = lean_box(v_res_1400_);
return v_r_1401_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(lean_object* v_stx_1402_){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Lean_Doc_LinebreakView_of(v_stx_1402_);
if (lean_obj_tag(v___x_1403_) == 1)
{
uint8_t v___x_1404_; 
lean_dec_ref_known(v___x_1403_, 1);
v___x_1404_ = 1;
return v___x_1404_;
}
else
{
uint8_t v___x_1405_; 
lean_dec(v___x_1403_);
v___x_1405_ = 0;
return v___x_1405_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak___boxed(lean_object* v_stx_1406_){
_start:
{
uint8_t v_res_1407_; lean_object* v_r_1408_; 
v_res_1407_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(v_stx_1406_);
v_r_1408_ = lean_box(v_res_1407_);
return v_r_1408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(lean_object* v_inls_1409_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1410_ = lean_array_get_size(v_inls_1409_);
v___x_1411_ = lean_unsigned_to_nat(1u);
v___x_1412_ = lean_nat_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_box(0);
return v___x_1413_;
}
else
{
lean_object* v___x_1414_; lean_object* v_inl_1415_; lean_object* v___x_1416_; 
v___x_1414_ = lean_unsigned_to_nat(0u);
v_inl_1415_ = lean_array_fget_borrowed(v_inls_1409_, v___x_1414_);
lean_inc(v_inl_1415_);
v___x_1416_ = l_Lean_Doc_InlineView_of(v_inl_1415_);
if (lean_obj_tag(v___x_1416_) == 0)
{
lean_object* v___x_1417_; 
v___x_1417_ = lean_box(0);
return v___x_1417_;
}
else
{
lean_object* v_val_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1441_; 
v_val_1418_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1420_ = v___x_1416_;
v_isShared_1421_ = v_isSharedCheck_1441_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_val_1418_);
lean_dec(v___x_1416_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1441_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
switch(lean_obj_tag(v_val_1418_))
{
case 1:
{
lean_object* v___x_1423_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_inl_1415_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
case 2:
{
lean_object* v___x_1426_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1426_ = v___x_1420_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v_inl_1415_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
case 3:
{
lean_object* v___x_1429_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1429_ = v___x_1420_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_inl_1415_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
case 4:
{
lean_object* v___x_1432_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1432_ = v___x_1420_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_inl_1415_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
case 6:
{
lean_object* v___x_1435_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1435_ = v___x_1420_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_inl_1415_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
case 9:
{
lean_object* v___x_1438_; 
lean_dec_ref_known(v_val_1418_, 1);
lean_inc(v_inl_1415_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v_inl_1415_);
v___x_1438_ = v___x_1420_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v_inl_1415_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
default: 
{
lean_object* v___x_1440_; 
lean_del_object(v___x_1420_);
lean_dec(v_val_1418_);
v___x_1440_ = lean_box(0);
return v___x_1440_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f___boxed(lean_object* v_inls_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_inls_1442_);
lean_dec_ref(v_inls_1442_);
return v_res_1443_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = 41;
v___x_1445_ = lean_box_uint32(v___x_1444_);
return v___x_1445_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1446_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0___boxed__const__1;
v___x_1447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1446_);
return v___x_1447_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1448_; lean_object* v___x_1449_; 
v___x_1448_ = 93;
v___x_1449_ = lean_box_uint32(v___x_1448_);
return v___x_1449_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1(void){
_start:
{
lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1450_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1___boxed__const__1;
v___x_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(lean_object* v_a_1452_){
_start:
{
if (lean_obj_tag(v_a_1452_) == 0)
{
lean_object* v___x_1453_; 
v___x_1453_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__0);
return v___x_1453_;
}
else
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1454_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___boxed(lean_object* v_a_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_a_1455_);
lean_dec_ref(v_a_1455_);
return v_res_1456_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = 95;
v___x_1458_ = lean_box_uint32(v___x_1457_);
return v___x_1458_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0(void){
_start:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1459_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0___boxed__const__1;
v___x_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
return v___x_1460_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1461_; lean_object* v___x_1462_; 
v___x_1461_ = 42;
v___x_1462_ = lean_box_uint32(v___x_1461_);
return v___x_1462_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1(void){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1___boxed__const__1;
v___x_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
return v___x_1464_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_1465_; lean_object* v___x_1466_; 
v___x_1465_ = 96;
v___x_1466_ = lean_box_uint32(v___x_1465_);
return v___x_1466_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2(void){
_start:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1467_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2___boxed__const__1;
v___x_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(lean_object* v_inl_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_Doc_InlineView_of(v_inl_1469_);
if (lean_obj_tag(v___x_1470_) == 1)
{
lean_object* v_val_1471_; 
v_val_1471_ = lean_ctor_get(v___x_1470_, 0);
lean_inc(v_val_1471_);
lean_dec_ref_known(v___x_1470_, 1);
switch(lean_obj_tag(v_val_1471_))
{
case 1:
{
lean_object* v___x_1472_; 
lean_dec_ref_known(v_val_1471_, 1);
v___x_1472_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0);
return v___x_1472_;
}
case 2:
{
lean_object* v___x_1473_; 
lean_dec_ref_known(v_val_1471_, 1);
v___x_1473_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1);
return v___x_1473_;
}
case 3:
{
lean_object* v___x_1474_; 
lean_dec_ref_known(v_val_1471_, 1);
v___x_1474_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1474_;
}
case 4:
{
lean_object* v___x_1475_; 
lean_dec_ref_known(v_val_1471_, 1);
v___x_1475_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1475_;
}
case 5:
{
lean_object* v_view_1476_; lean_object* v_target_1477_; lean_object* v___x_1478_; 
v_view_1476_ = lean_ctor_get(v_val_1471_, 0);
lean_inc_ref(v_view_1476_);
lean_dec_ref_known(v_val_1471_, 1);
v_target_1477_ = lean_ctor_get(v_view_1476_, 4);
lean_inc_ref(v_target_1477_);
lean_dec_ref(v_view_1476_);
v___x_1478_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_target_1477_);
lean_dec_ref(v_target_1477_);
return v___x_1478_;
}
case 6:
{
lean_object* v_view_1479_; lean_object* v_target_1480_; lean_object* v___x_1481_; 
v_view_1479_ = lean_ctor_get(v_val_1471_, 0);
lean_inc_ref(v_view_1479_);
lean_dec_ref_known(v_val_1471_, 1);
v_target_1480_ = lean_ctor_get(v_view_1479_, 4);
lean_inc_ref(v_target_1480_);
lean_dec_ref(v_view_1479_);
v___x_1481_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser(v_target_1480_);
lean_dec_ref(v_target_1480_);
return v___x_1481_;
}
case 7:
{
lean_object* v___x_1482_; 
lean_dec_ref_known(v_val_1471_, 1);
v___x_1482_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1482_;
}
case 9:
{
lean_object* v_view_1483_; lean_object* v_content_1484_; lean_object* v___x_1485_; 
v_view_1483_ = lean_ctor_get(v_val_1471_, 0);
lean_inc_ref(v_view_1483_);
lean_dec_ref_known(v_val_1471_, 1);
v_content_1484_ = lean_ctor_get(v_view_1483_, 6);
lean_inc_ref(v_content_1484_);
lean_dec_ref(v_view_1483_);
v___x_1485_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_content_1484_);
lean_dec_ref(v_content_1484_);
if (lean_obj_tag(v___x_1485_) == 1)
{
lean_object* v_val_1486_; 
v_val_1486_ = lean_ctor_get(v___x_1485_, 0);
lean_inc(v_val_1486_);
lean_dec_ref_known(v___x_1485_, 1);
v_inl_1469_ = v_val_1486_;
goto _start;
}
else
{
lean_object* v___x_1488_; 
lean_dec(v___x_1485_);
v___x_1488_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar_targetCloser___closed__1);
return v___x_1488_;
}
}
default: 
{
lean_object* v___x_1489_; 
lean_dec(v_val_1471_);
v___x_1489_ = lean_box(0);
return v___x_1489_;
}
}
}
else
{
lean_object* v___x_1490_; 
lean_dec(v___x_1470_);
v___x_1490_ = lean_box(0);
return v___x_1490_;
}
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1491_; lean_object* v___x_1492_; 
v___x_1491_ = 36;
v___x_1492_ = lean_box_uint32(v___x_1491_);
return v___x_1492_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0(void){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1493_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0___boxed__const__1;
v___x_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(lean_object* v_stx_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_Doc_InlineView_of(v_stx_1495_);
if (lean_obj_tag(v___x_1496_) == 1)
{
lean_object* v_val_1497_; 
v_val_1497_ = lean_ctor_get(v___x_1496_, 0);
lean_inc(v_val_1497_);
lean_dec_ref_known(v___x_1496_, 1);
switch(lean_obj_tag(v_val_1497_))
{
case 1:
{
lean_object* v___x_1498_; 
lean_dec_ref_known(v_val_1497_, 1);
v___x_1498_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__0);
return v___x_1498_;
}
case 2:
{
lean_object* v___x_1499_; 
lean_dec_ref_known(v_val_1497_, 1);
v___x_1499_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__1);
return v___x_1499_;
}
case 3:
{
lean_object* v___x_1500_; 
lean_dec_ref_known(v_val_1497_, 1);
v___x_1500_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar___closed__2);
return v___x_1500_;
}
case 4:
{
lean_object* v___x_1501_; 
lean_dec_ref_known(v_val_1497_, 1);
v___x_1501_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar___closed__0);
return v___x_1501_;
}
default: 
{
lean_object* v___x_1502_; 
lean_dec(v_val_1497_);
v___x_1502_ = lean_box(0);
return v___x_1502_;
}
}
}
else
{
lean_object* v___x_1503_; 
lean_dec(v___x_1496_);
v___x_1503_ = lean_box(0);
return v___x_1503_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(lean_object* v_inl_1504_, lean_object* v_next_x3f_1505_){
_start:
{
lean_object* v___x_1506_; 
v___x_1506_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(v_inl_1504_);
if (lean_obj_tag(v___x_1506_) == 1)
{
if (lean_obj_tag(v_next_x3f_1505_) == 0)
{
uint8_t v___x_1507_; 
lean_dec_ref_known(v___x_1506_, 1);
v___x_1507_ = 0;
return v___x_1507_;
}
else
{
lean_object* v_val_1508_; lean_object* v_val_1509_; lean_object* v___x_1510_; 
v_val_1508_ = lean_ctor_get(v___x_1506_, 0);
lean_inc(v_val_1508_);
lean_dec_ref_known(v___x_1506_, 1);
v_val_1509_ = lean_ctor_get(v_next_x3f_1505_, 0);
lean_inc(v_val_1509_);
lean_dec_ref_known(v_next_x3f_1505_, 1);
v___x_1510_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v_val_1509_);
if (lean_obj_tag(v___x_1510_) == 1)
{
lean_object* v_val_1511_; uint32_t v___x_1512_; uint32_t v___x_1513_; uint8_t v___x_1514_; 
v_val_1511_ = lean_ctor_get(v___x_1510_, 0);
lean_inc(v_val_1511_);
lean_dec_ref_known(v___x_1510_, 1);
v___x_1512_ = lean_unbox_uint32(v_val_1508_);
lean_dec(v_val_1508_);
v___x_1513_ = lean_unbox_uint32(v_val_1511_);
lean_dec(v_val_1511_);
v___x_1514_ = lean_uint32_dec_eq(v___x_1512_, v___x_1513_);
return v___x_1514_;
}
else
{
uint8_t v___x_1515_; 
lean_dec(v___x_1510_);
lean_dec(v_val_1508_);
v___x_1515_ = 0;
return v___x_1515_;
}
}
}
else
{
uint8_t v___x_1516_; 
lean_dec(v___x_1506_);
lean_dec(v_next_x3f_1505_);
v___x_1516_ = 0;
return v___x_1516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto___boxed(lean_object* v_inl_1517_, lean_object* v_next_x3f_1518_){
_start:
{
uint8_t v_res_1519_; lean_object* v_r_1520_; 
v_res_1519_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(v_inl_1517_, v_next_x3f_1518_);
v_r_1520_ = lean_box(v_res_1519_);
return v_r_1520_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(lean_object* v_inl_1521_, lean_object* v_next_x3f_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_closerChar(v_inl_1521_);
if (lean_obj_tag(v___x_1523_) == 1)
{
lean_object* v_val_1524_; uint32_t v___x_1525_; uint32_t v___x_1526_; uint8_t v___x_1527_; 
v_val_1524_ = lean_ctor_get(v___x_1523_, 0);
lean_inc(v_val_1524_);
lean_dec_ref_known(v___x_1523_, 1);
v___x_1525_ = 96;
v___x_1526_ = lean_unbox_uint32(v_val_1524_);
lean_dec(v_val_1524_);
v___x_1527_ = lean_uint32_dec_eq(v___x_1526_, v___x_1525_);
if (v___x_1527_ == 0)
{
lean_dec(v_next_x3f_1522_);
return v___x_1527_;
}
else
{
if (lean_obj_tag(v_next_x3f_1522_) == 0)
{
uint8_t v___x_1528_; 
v___x_1528_ = 0;
return v___x_1528_;
}
else
{
lean_object* v_val_1529_; lean_object* v___x_1530_; 
v_val_1529_ = lean_ctor_get(v_next_x3f_1522_, 0);
lean_inc(v_val_1529_);
lean_dec_ref_known(v_next_x3f_1522_, 1);
v___x_1530_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v_val_1529_);
if (lean_obj_tag(v___x_1530_) == 1)
{
lean_object* v_val_1531_; uint32_t v___x_1532_; uint8_t v___x_1533_; 
v_val_1531_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_val_1531_);
lean_dec_ref_known(v___x_1530_, 1);
v___x_1532_ = lean_unbox_uint32(v_val_1531_);
lean_dec(v_val_1531_);
v___x_1533_ = lean_uint32_dec_eq(v___x_1532_, v___x_1525_);
return v___x_1533_;
}
else
{
uint8_t v___x_1534_; 
lean_dec(v___x_1530_);
v___x_1534_ = 0;
return v___x_1534_;
}
}
}
}
else
{
uint8_t v___x_1535_; 
lean_dec(v___x_1523_);
lean_dec(v_next_x3f_1522_);
v___x_1535_ = 0;
return v___x_1535_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto___boxed(lean_object* v_inl_1536_, lean_object* v_next_x3f_1537_){
_start:
{
uint8_t v_res_1538_; lean_object* v_r_1539_; 
v_res_1538_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(v_inl_1536_, v_next_x3f_1537_);
v_r_1539_ = lean_box(v_res_1538_);
return v_r_1539_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(lean_object* v_inls_1540_){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; 
v___x_1541_ = lean_unsigned_to_nat(0u);
v___x_1542_ = lean_array_get_size(v_inls_1540_);
v___x_1543_ = lean_nat_dec_lt(v___x_1541_, v___x_1542_);
if (v___x_1543_ == 0)
{
return v___x_1543_;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = lean_array_fget_borrowed(v_inls_1540_, v___x_1541_);
lean_inc(v___x_1544_);
v___x_1545_ = l_Lean_Doc_TextView_of(v___x_1544_);
if (lean_obj_tag(v___x_1545_) == 1)
{
lean_object* v_val_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v_val_1546_ = lean_ctor_get(v___x_1545_, 0);
lean_inc(v_val_1546_);
lean_dec_ref_known(v___x_1545_, 1);
v___x_1547_ = l_Lean_Doc_TextView_getVersoText(v_val_1546_);
lean_dec(v_val_1546_);
v___x_1548_ = lean_string_utf8_byte_size(v___x_1547_);
v___x_1549_ = lean_unsigned_to_nat(1u);
v___x_1550_ = lean_nat_dec_le(v___x_1549_, v___x_1548_);
if (v___x_1550_ == 0)
{
lean_dec_ref(v___x_1547_);
return v___x_1550_;
}
else
{
lean_object* v___x_1551_; uint8_t v___x_1552_; 
v___x_1551_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_1552_ = lean_string_memcmp(v___x_1547_, v___x_1551_, v___x_1541_, v___x_1541_, v___x_1549_);
lean_dec_ref(v___x_1547_);
return v___x_1552_;
}
}
else
{
uint8_t v___x_1553_; 
lean_dec(v___x_1545_);
v___x_1553_ = 0;
return v___x_1553_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace___boxed(lean_object* v_inls_1554_){
_start:
{
uint8_t v_res_1555_; lean_object* v_r_1556_; 
v_res_1555_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_inls_1554_);
lean_dec_ref(v_inls_1554_);
v_r_1556_ = lean_box(v_res_1555_);
return v_r_1556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(lean_object* v_x_1560_, lean_object* v_a_1561_){
_start:
{
if (lean_obj_tag(v_x_1560_) == 0)
{
lean_object* v_url_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v_snd_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v_snd_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; 
v_url_1562_ = lean_ctor_get(v_x_1560_, 2);
v___x_1563_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0));
v___x_1564_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1563_, v_a_1561_);
v_snd_1565_ = lean_ctor_get(v___x_1564_, 1);
lean_inc(v_snd_1565_);
lean_dec_ref(v___x_1564_);
v___x_1566_ = l_Lean_TSyntax_getVersoLinkUrl(v_url_1562_);
v___x_1567_ = l_Lean_Doc_escapeVersoLinkUrl(v___x_1566_);
lean_dec_ref(v___x_1566_);
v___x_1568_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1567_, v_snd_1565_);
lean_dec_ref(v___x_1567_);
v_snd_1569_ = lean_ctor_get(v___x_1568_, 1);
lean_inc(v_snd_1569_);
lean_dec_ref(v___x_1568_);
v___x_1570_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_1571_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1570_, v_snd_1569_);
return v___x_1571_;
}
else
{
lean_object* v_name_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v_snd_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v_snd_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v_name_1572_ = lean_ctor_get(v_x_1560_, 2);
v___x_1573_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_1574_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1573_, v_a_1561_);
v_snd_1575_ = lean_ctor_get(v___x_1574_, 1);
lean_inc(v_snd_1575_);
lean_dec_ref(v___x_1574_);
v___x_1576_ = l_Lean_TSyntax_getVersoRefName(v_name_1572_);
v___x_1577_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1576_, v_snd_1575_);
lean_dec_ref(v___x_1576_);
v_snd_1578_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_snd_1578_);
lean_dec_ref(v___x_1577_);
v___x_1579_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_1580_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1579_, v_snd_1578_);
return v___x_1580_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___boxed(lean_object* v_x_1581_, lean_object* v_a_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_x_1581_, v_a_1582_);
lean_dec_ref(v_x_1581_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString(lean_object* v_x_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_x_1584_, v_a_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___boxed(lean_object* v_x_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString(v_x_1588_, v_a_1589_, v_a_1590_);
lean_dec(v_a_1589_);
lean_dec_ref(v_x_1588_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(lean_object* v_s_1592_, lean_object* v_pos_1593_){
_start:
{
lean_object* v_str_1594_; lean_object* v_startInclusive_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v_decide_1599_; 
v_str_1594_ = lean_ctor_get(v_s_1592_, 0);
v_startInclusive_1595_ = lean_ctor_get(v_s_1592_, 1);
v___x_1596_ = lean_nat_add(v_startInclusive_1595_, v_pos_1593_);
v___x_1597_ = lean_nat_sub(v___x_1596_, v_startInclusive_1595_);
v___x_1598_ = lean_unsigned_to_nat(0u);
v_decide_1599_ = lean_nat_dec_eq(v___x_1597_, v___x_1598_);
if (v_decide_1599_ == 0)
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; uint32_t v___x_1605_; uint32_t v___x_1606_; uint8_t v___x_1607_; 
lean_inc(v_startInclusive_1595_);
lean_inc_ref(v_str_1594_);
v___x_1600_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1600_, 0, v_str_1594_);
lean_ctor_set(v___x_1600_, 1, v_startInclusive_1595_);
lean_ctor_set(v___x_1600_, 2, v___x_1596_);
v___x_1601_ = lean_unsigned_to_nat(1u);
v___x_1602_ = lean_nat_sub(v___x_1597_, v___x_1601_);
lean_dec(v___x_1597_);
v___x_1603_ = l_String_Slice_posLE(v___x_1600_, v___x_1602_);
lean_dec_ref_known(v___x_1600_, 3);
v___x_1604_ = lean_nat_add(v_startInclusive_1595_, v___x_1603_);
v___x_1605_ = lean_string_utf8_get_fast(v_str_1594_, v___x_1604_);
lean_dec(v___x_1604_);
v___x_1606_ = 32;
v___x_1607_ = lean_uint32_dec_eq(v___x_1605_, v___x_1606_);
if (v___x_1607_ == 0)
{
lean_dec(v___x_1603_);
return v_pos_1593_;
}
else
{
lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1608_ = lean_nat_add(v___x_1603_, v___x_1601_);
v___x_1609_ = lean_nat_dec_le(v___x_1608_, v_pos_1593_);
lean_dec(v___x_1608_);
if (v___x_1609_ == 0)
{
lean_dec(v___x_1603_);
return v_pos_1593_;
}
else
{
lean_dec(v_pos_1593_);
v_pos_1593_ = v___x_1603_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1597_);
lean_dec(v___x_1596_);
return v_pos_1593_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0___boxed(lean_object* v_s_1611_, lean_object* v_pos_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(v_s_1611_, v_pos_1612_);
lean_dec_ref(v_s_1611_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(lean_object* v_marker_1614_, lean_object* v_contents_1615_, lean_object* v_a_1616_){
_start:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v_alone_1621_; lean_object* v___x_1622_; uint8_t v___x_1623_; 
v___x_1617_ = lean_unsigned_to_nat(0u);
v___x_1618_ = lean_string_utf8_byte_size(v_marker_1614_);
lean_inc_ref(v_marker_1614_);
v___x_1619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1619_, 0, v_marker_1614_);
lean_ctor_set(v___x_1619_, 1, v___x_1617_);
lean_ctor_set(v___x_1619_, 2, v___x_1618_);
v___x_1620_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart_spec__0(v___x_1619_, v___x_1618_);
lean_dec_ref_known(v___x_1619_, 3);
v_alone_1621_ = lean_string_utf8_extract_fast(v_marker_1614_, v___x_1617_, v___x_1620_);
lean_dec(v___x_1620_);
v___x_1622_ = lean_array_get_size(v_contents_1615_);
v___x_1623_ = lean_nat_dec_lt(v___x_1617_, v___x_1622_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1624_; 
lean_dec_ref(v_marker_1614_);
v___x_1624_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_alone_1621_, v_a_1616_);
lean_dec_ref(v_alone_1621_);
return v___x_1624_;
}
else
{
lean_object* v___x_1625_; uint8_t v___x_1626_; 
v___x_1625_ = lean_array_fget_borrowed(v_contents_1615_, v___x_1617_);
lean_inc(v___x_1625_);
v___x_1626_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_needsLineStart(v___x_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; 
lean_dec_ref(v_alone_1621_);
v___x_1627_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_marker_1614_, v_a_1616_);
lean_dec_ref(v_marker_1614_);
return v___x_1627_;
}
else
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_dec_ref(v_marker_1614_);
v___x_1628_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_1629_ = lean_string_append(v_alone_1621_, v___x_1628_);
v___x_1630_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1629_, v_a_1616_);
lean_dec_ref(v___x_1629_);
return v___x_1630_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg___boxed(lean_object* v_marker_1631_, lean_object* v_contents_1632_, lean_object* v_a_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v_marker_1631_, v_contents_1632_, v_a_1633_);
lean_dec_ref(v_contents_1632_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart(lean_object* v_marker_1635_, lean_object* v_contents_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v_marker_1635_, v_contents_1636_, v_a_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___boxed(lean_object* v_marker_1640_, lean_object* v_contents_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart(v_marker_1640_, v_contents_1641_, v_a_1642_, v_a_1643_);
lean_dec(v_a_1642_);
lean_dec_ref(v_contents_1641_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(lean_object* v_as_1645_, size_t v_i_1646_, size_t v_stop_1647_, lean_object* v_b_1648_){
_start:
{
lean_object* v___y_1650_; uint8_t v___x_1654_; 
v___x_1654_ = lean_usize_dec_eq(v_i_1646_, v_stop_1647_);
if (v___x_1654_ == 0)
{
lean_object* v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = lean_array_uget_borrowed(v_as_1645_, v_i_1646_);
lean_inc(v___x_1655_);
v___x_1656_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v___x_1655_);
if (v___x_1656_ == 0)
{
lean_object* v___x_1657_; 
lean_inc(v___x_1655_);
v___x_1657_ = lean_array_push(v_b_1648_, v___x_1655_);
v___y_1650_ = v___x_1657_;
goto v___jp_1649_;
}
else
{
v___y_1650_ = v_b_1648_;
goto v___jp_1649_;
}
}
else
{
return v_b_1648_;
}
v___jp_1649_:
{
size_t v___x_1651_; size_t v___x_1652_; 
v___x_1651_ = ((size_t)1ULL);
v___x_1652_ = lean_usize_add(v_i_1646_, v___x_1651_);
v_i_1646_ = v___x_1652_;
v_b_1648_ = v___y_1650_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1___boxed(lean_object* v_as_1658_, lean_object* v_i_1659_, lean_object* v_stop_1660_, lean_object* v_b_1661_){
_start:
{
size_t v_i_boxed_1662_; size_t v_stop_boxed_1663_; lean_object* v_res_1664_; 
v_i_boxed_1662_ = lean_unbox_usize(v_i_1659_);
lean_dec(v_i_1659_);
v_stop_boxed_1663_ = lean_unbox_usize(v_stop_1660_);
lean_dec(v_stop_1660_);
v_res_1664_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(v_as_1658_, v_i_boxed_1662_, v_stop_boxed_1663_, v_b_1661_);
lean_dec_ref(v_as_1658_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__13(lean_object* v_x_1665_, lean_object* v_x_1666_){
_start:
{
lean_object* v_zero_1667_; uint8_t v_isZero_1668_; 
v_zero_1667_ = lean_unsigned_to_nat(0u);
v_isZero_1668_ = lean_nat_dec_eq(v_x_1665_, v_zero_1667_);
if (v_isZero_1668_ == 1)
{
lean_dec(v_x_1665_);
return v_x_1666_;
}
else
{
uint32_t v___x_1669_; lean_object* v_one_1670_; lean_object* v_n_1671_; lean_object* v___x_1672_; 
v___x_1669_ = 35;
v_one_1670_ = lean_unsigned_to_nat(1u);
v_n_1671_ = lean_nat_sub(v_x_1665_, v_one_1670_);
lean_dec(v_x_1665_);
v___x_1672_ = lean_string_push(v_x_1666_, v___x_1669_);
v_x_1665_ = v_n_1671_;
v_x_1666_ = v___x_1672_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(size_t v_sz_1674_, size_t v_i_1675_, lean_object* v_bs_1676_){
_start:
{
uint8_t v___x_1677_; 
v___x_1677_ = lean_usize_dec_lt(v_i_1675_, v_sz_1674_);
if (v___x_1677_ == 0)
{
return v_bs_1676_;
}
else
{
lean_object* v_v_1678_; lean_object* v___x_1679_; lean_object* v_bs_x27_1680_; size_t v___x_1681_; size_t v___x_1682_; lean_object* v___x_1683_; 
v_v_1678_ = lean_array_uget(v_bs_1676_, v_i_1675_);
v___x_1679_ = lean_unsigned_to_nat(0u);
v_bs_x27_1680_ = lean_array_uset(v_bs_1676_, v_i_1675_, v___x_1679_);
v___x_1681_ = ((size_t)1ULL);
v___x_1682_ = lean_usize_add(v_i_1675_, v___x_1681_);
v___x_1683_ = lean_array_uset(v_bs_x27_1680_, v_i_1675_, v_v_1678_);
v_i_1675_ = v___x_1682_;
v_bs_1676_ = v___x_1683_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3___boxed(lean_object* v_sz_1685_, lean_object* v_i_1686_, lean_object* v_bs_1687_){
_start:
{
size_t v_sz_boxed_1688_; size_t v_i_boxed_1689_; lean_object* v_res_1690_; 
v_sz_boxed_1688_ = lean_unbox_usize(v_sz_1685_);
lean_dec(v_sz_1685_);
v_i_boxed_1689_ = lean_unbox_usize(v_i_1686_);
lean_dec(v_i_1686_);
v_res_1690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_boxed_1688_, v_i_boxed_1689_, v_bs_1687_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(uint32_t v_char_1691_, lean_object* v_x_1692_, lean_object* v_x_1693_){
_start:
{
lean_object* v_zero_1694_; uint8_t v_isZero_1695_; 
v_zero_1694_ = lean_unsigned_to_nat(0u);
v_isZero_1695_ = lean_nat_dec_eq(v_x_1692_, v_zero_1694_);
if (v_isZero_1695_ == 1)
{
lean_dec(v_x_1692_);
return v_x_1693_;
}
else
{
lean_object* v_one_1696_; lean_object* v_n_1697_; lean_object* v___x_1698_; 
v_one_1696_ = lean_unsigned_to_nat(1u);
v_n_1697_ = lean_nat_sub(v_x_1692_, v_one_1696_);
lean_dec(v_x_1692_);
v___x_1698_ = lean_string_push(v_x_1693_, v_char_1691_);
v_x_1692_ = v_n_1697_;
v_x_1693_ = v___x_1698_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15___boxed(lean_object* v_char_1700_, lean_object* v_x_1701_, lean_object* v_x_1702_){
_start:
{
uint32_t v_char_boxed_1703_; lean_object* v_res_1704_; 
v_char_boxed_1703_ = lean_unbox_uint32(v_char_1700_);
lean_dec(v_char_1700_);
v_res_1704_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(v_char_boxed_1703_, v_x_1701_, v_x_1702_);
return v_res_1704_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(lean_object* v_x_1705_, lean_object* v_x_1706_){
_start:
{
if (lean_obj_tag(v_x_1705_) == 0)
{
if (lean_obj_tag(v_x_1706_) == 0)
{
uint8_t v___x_1707_; 
v___x_1707_ = 1;
return v___x_1707_;
}
else
{
uint8_t v___x_1708_; 
v___x_1708_ = 0;
return v___x_1708_;
}
}
else
{
if (lean_obj_tag(v_x_1706_) == 0)
{
uint8_t v___x_1709_; 
v___x_1709_ = 0;
return v___x_1709_;
}
else
{
lean_object* v_val_1710_; lean_object* v_val_1711_; uint32_t v___x_1712_; uint32_t v___x_1713_; uint8_t v___x_1714_; 
v_val_1710_ = lean_ctor_get(v_x_1705_, 0);
v_val_1711_ = lean_ctor_get(v_x_1706_, 0);
v___x_1712_ = lean_unbox_uint32(v_val_1710_);
v___x_1713_ = lean_unbox_uint32(v_val_1711_);
v___x_1714_ = lean_uint32_dec_eq(v___x_1712_, v___x_1713_);
return v___x_1714_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16___boxed(lean_object* v_x_1715_, lean_object* v_x_1716_){
_start:
{
uint8_t v_res_1717_; lean_object* v_r_1718_; 
v_res_1717_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(v_x_1715_, v_x_1716_);
lean_dec(v_x_1716_);
lean_dec(v_x_1715_);
v_r_1718_ = lean_box(v_res_1717_);
return v_r_1718_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg(){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___closed__0));
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg___boxed(lean_object* v___dummy_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg();
return v_res_1724_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(uint8_t v___x_1725_, lean_object* v_as_1726_, size_t v_i_1727_, size_t v_stop_1728_){
_start:
{
uint8_t v___x_1729_; 
v___x_1729_ = lean_usize_dec_eq(v_i_1727_, v_stop_1728_);
if (v___x_1729_ == 0)
{
uint8_t v___x_1730_; lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1730_ = 1;
v___x_1731_ = lean_array_uget_borrowed(v_as_1726_, v_i_1727_);
lean_inc(v___x_1731_);
v___x_1732_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankInline(v___x_1731_);
if (v___x_1732_ == 0)
{
return v___x_1730_;
}
else
{
if (v___x_1725_ == 0)
{
size_t v___x_1733_; size_t v___x_1734_; 
v___x_1733_ = ((size_t)1ULL);
v___x_1734_ = lean_usize_add(v_i_1727_, v___x_1733_);
v_i_1727_ = v___x_1734_;
goto _start;
}
else
{
return v___x_1730_;
}
}
}
else
{
uint8_t v___x_1736_; 
v___x_1736_ = 0;
return v___x_1736_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5___boxed(lean_object* v___x_1737_, lean_object* v_as_1738_, lean_object* v_i_1739_, lean_object* v_stop_1740_){
_start:
{
uint8_t v___x_61886__boxed_1741_; size_t v_i_boxed_1742_; size_t v_stop_boxed_1743_; uint8_t v_res_1744_; lean_object* v_r_1745_; 
v___x_61886__boxed_1741_ = lean_unbox(v___x_1737_);
v_i_boxed_1742_ = lean_unbox_usize(v_i_1739_);
lean_dec(v_i_1739_);
v_stop_boxed_1743_ = lean_unbox_usize(v_stop_1740_);
lean_dec(v_stop_1740_);
v_res_1744_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(v___x_61886__boxed_1741_, v_as_1738_, v_i_boxed_1742_, v_stop_boxed_1743_);
lean_dec_ref(v_as_1738_);
v_r_1745_ = lean_box(v_res_1744_);
return v_r_1745_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(uint8_t v___x_1746_, uint8_t v___x_1747_, lean_object* v_as_1748_, size_t v_i_1749_, size_t v_stop_1750_){
_start:
{
uint8_t v___x_1751_; 
v___x_1751_ = lean_usize_dec_eq(v_i_1749_, v_stop_1750_);
if (v___x_1751_ == 0)
{
uint8_t v___x_1752_; uint8_t v___y_1754_; lean_object* v___x_1758_; uint8_t v___x_1759_; 
v___x_1752_ = 1;
v___x_1758_ = lean_array_uget_borrowed(v_as_1748_, v_i_1749_);
lean_inc(v___x_1758_);
v___x_1759_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_printsBlank(v___x_1758_);
if (v___x_1759_ == 0)
{
v___y_1754_ = v___x_1746_;
goto v___jp_1753_;
}
else
{
v___y_1754_ = v___x_1747_;
goto v___jp_1753_;
}
v___jp_1753_:
{
if (v___y_1754_ == 0)
{
size_t v___x_1755_; size_t v___x_1756_; 
v___x_1755_ = ((size_t)1ULL);
v___x_1756_ = lean_usize_add(v_i_1749_, v___x_1755_);
v_i_1749_ = v___x_1756_;
goto _start;
}
else
{
return v___x_1752_;
}
}
}
else
{
uint8_t v___x_1760_; 
v___x_1760_ = 0;
return v___x_1760_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6___boxed(lean_object* v___x_1761_, lean_object* v___x_1762_, lean_object* v_as_1763_, lean_object* v_i_1764_, lean_object* v_stop_1765_){
_start:
{
uint8_t v___x_61905__boxed_1766_; uint8_t v___x_61906__boxed_1767_; size_t v_i_boxed_1768_; size_t v_stop_boxed_1769_; uint8_t v_res_1770_; lean_object* v_r_1771_; 
v___x_61905__boxed_1766_ = lean_unbox(v___x_1761_);
v___x_61906__boxed_1767_ = lean_unbox(v___x_1762_);
v_i_boxed_1768_ = lean_unbox_usize(v_i_1764_);
lean_dec(v_i_1764_);
v_stop_boxed_1769_ = lean_unbox_usize(v_stop_1765_);
lean_dec(v_stop_1765_);
v_res_1770_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(v___x_61905__boxed_1766_, v___x_61906__boxed_1767_, v_as_1763_, v_i_boxed_1768_, v_stop_boxed_1769_);
lean_dec_ref(v_as_1763_);
v_r_1771_ = lean_box(v_res_1770_);
return v_r_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__12(lean_object* v_x_1772_, lean_object* v_x_1773_){
_start:
{
lean_object* v_zero_1774_; uint8_t v_isZero_1775_; 
v_zero_1774_ = lean_unsigned_to_nat(0u);
v_isZero_1775_ = lean_nat_dec_eq(v_x_1772_, v_zero_1774_);
if (v_isZero_1775_ == 1)
{
lean_dec(v_x_1772_);
return v_x_1773_;
}
else
{
uint32_t v___x_1776_; lean_object* v_one_1777_; lean_object* v_n_1778_; lean_object* v___x_1779_; 
v___x_1776_ = 58;
v_one_1777_ = lean_unsigned_to_nat(1u);
v_n_1778_ = lean_nat_sub(v_x_1772_, v_one_1777_);
lean_dec(v_x_1772_);
v___x_1779_ = lean_string_push(v_x_1773_, v___x_1776_);
v_x_1772_ = v_n_1778_;
v_x_1773_ = v___x_1779_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___x_1783_, lean_object* v___x_1784_, lean_object* v_a_1785_, lean_object* v_b_1786_){
_start:
{
if (lean_obj_tag(v_a_1785_) == 0)
{
lean_object* v_currPos_1787_; lean_object* v_searcher_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1821_; 
v_currPos_1787_ = lean_ctor_get(v_a_1785_, 0);
v_searcher_1788_ = lean_ctor_get(v_a_1785_, 1);
v_isSharedCheck_1821_ = !lean_is_exclusive(v_a_1785_);
if (v_isSharedCheck_1821_ == 0)
{
v___x_1790_ = v_a_1785_;
v_isShared_1791_ = v_isSharedCheck_1821_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_searcher_1788_);
lean_inc(v_currPos_1787_);
lean_dec(v_a_1785_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1821_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v_it_1794_; lean_object* v_startInclusive_1795_; lean_object* v_endExclusive_1796_; uint8_t v_decide_1802_; 
v___x_1792_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v_decide_1802_ = lean_nat_dec_eq(v_searcher_1788_, v___x_1784_);
if (v_decide_1802_ == 0)
{
uint32_t v___x_1803_; uint32_t v___x_1804_; uint8_t v___x_1805_; 
v___x_1803_ = 10;
v___x_1804_ = lean_string_utf8_get_fast(v___y_1782_, v_searcher_1788_);
v___x_1805_ = lean_uint32_dec_eq(v___x_1804_, v___x_1803_);
if (v___x_1805_ == 0)
{
lean_object* v___x_1806_; lean_object* v___x_1808_; 
v___x_1806_ = lean_string_utf8_next_fast(v___y_1782_, v_searcher_1788_);
lean_dec(v_searcher_1788_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 1, v___x_1806_);
v___x_1808_ = v___x_1790_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_currPos_1787_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
v_a_1785_ = v___x_1808_;
goto _start;
}
}
else
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v_slice_1814_; lean_object* v_nextIt_1816_; 
v___x_1811_ = lean_string_utf8_next_fast(v___y_1782_, v_searcher_1788_);
v___x_1812_ = lean_nat_sub(v___x_1811_, v_searcher_1788_);
v___x_1813_ = lean_nat_add(v_searcher_1788_, v___x_1812_);
lean_dec(v___x_1812_);
v_slice_1814_ = l_String_Slice_subslice_x21(v___x_1783_, v_currPos_1787_, v_searcher_1788_);
lean_inc(v___x_1813_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 1, v___x_1813_);
lean_ctor_set(v___x_1790_, 0, v___x_1813_);
v_nextIt_1816_ = v___x_1790_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1819_, 1, v___x_1813_);
v_nextIt_1816_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v_startInclusive_1817_; lean_object* v_endExclusive_1818_; 
v_startInclusive_1817_ = lean_ctor_get(v_slice_1814_, 0);
lean_inc(v_startInclusive_1817_);
v_endExclusive_1818_ = lean_ctor_get(v_slice_1814_, 1);
lean_inc(v_endExclusive_1818_);
lean_dec_ref(v_slice_1814_);
v_it_1794_ = v_nextIt_1816_;
v_startInclusive_1795_ = v_startInclusive_1817_;
v_endExclusive_1796_ = v_endExclusive_1818_;
goto v___jp_1793_;
}
}
}
else
{
lean_object* v___x_1820_; 
lean_del_object(v___x_1790_);
lean_dec(v_searcher_1788_);
v___x_1820_ = lean_box(1);
lean_inc(v___x_1784_);
v_it_1794_ = v___x_1820_;
v_startInclusive_1795_ = v_currPos_1787_;
v_endExclusive_1796_ = v___x_1784_;
goto v___jp_1793_;
}
v___jp_1793_:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
lean_inc(v___y_1781_);
v___x_1797_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v___y_1781_, v___x_1792_);
v___x_1798_ = lean_string_utf8_extract_fast(v___y_1782_, v_startInclusive_1795_, v_endExclusive_1796_);
lean_dec(v_endExclusive_1796_);
lean_dec(v_startInclusive_1795_);
v___x_1799_ = lean_string_append(v___x_1797_, v___x_1798_);
lean_dec_ref(v___x_1798_);
v___x_1800_ = lean_array_push(v_b_1786_, v___x_1799_);
v_a_1785_ = v_it_1794_;
v_b_1786_ = v___x_1800_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1784_);
return v_b_1786_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg___boxed(lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___x_1824_, lean_object* v___x_1825_, lean_object* v_a_1826_, lean_object* v_b_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_1822_, v___y_1823_, v___x_1824_, v___x_1825_, v_a_1826_, v_b_1827_);
lean_dec_ref(v___x_1824_);
lean_dec_ref(v___y_1823_);
lean_dec(v___y_1822_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(lean_object* v___x_1829_, lean_object* v___x_1830_, lean_object* v_____r_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
uint8_t v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1834_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_isLinebreak(v___x_1829_);
v___x_1835_ = lean_box(v___x_1834_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
lean_ctor_set(v___x_1836_, 1, v___x_1830_);
v___x_1837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1837_, 0, v___x_1836_);
v___x_1838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1837_);
lean_ctor_set(v___x_1838_, 1, v___y_1833_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0___boxed(lean_object* v___x_1839_, lean_object* v___x_1840_, lean_object* v_____r_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1839_, v___x_1840_, v_____r_1841_, v___y_1842_, v___y_1843_);
lean_dec(v___y_1842_);
return v_res_1844_;
}
}
static lean_object* _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0(void){
_start:
{
lean_object* v___x_1845_; 
v___x_1845_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___redArg();
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(lean_object* v_upperBound_1852_, lean_object* v___y_1853_, lean_object* v_a_1854_, lean_object* v_b_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
lean_object* v___y_1859_; uint8_t v___x_1876_; 
v___x_1876_ = lean_nat_dec_lt(v_a_1854_, v_upperBound_1852_);
if (v___x_1876_ == 0)
{
lean_object* v___x_1877_; 
lean_dec(v_a_1854_);
v___x_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1877_, 0, v_b_1855_);
lean_ctor_set(v___x_1877_, 1, v___y_1857_);
return v___x_1877_;
}
else
{
lean_object* v_fst_1878_; lean_object* v_snd_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___y_1883_; lean_object* v___y_1887_; uint8_t v___y_1888_; lean_object* v___y_1903_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v_fst_1878_ = lean_ctor_get(v_b_1855_, 0);
lean_inc(v_fst_1878_);
v_snd_1879_ = lean_ctor_get(v_b_1855_, 1);
lean_inc(v_snd_1879_);
lean_dec_ref(v_b_1855_);
v___x_1880_ = lean_array_fget_borrowed(v___y_1853_, v_a_1854_);
lean_inc(v___x_1880_);
v___x_1881_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(v_snd_1879_, v___x_1880_);
lean_dec(v_snd_1879_);
v___x_1907_ = lean_unsigned_to_nat(1u);
v___x_1908_ = lean_nat_add(v_a_1854_, v___x_1907_);
v___x_1909_ = lean_array_get_size(v___y_1853_);
v___x_1910_ = lean_nat_dec_lt(v___x_1908_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; 
lean_dec(v___x_1908_);
v___x_1911_ = lean_box(0);
v___y_1903_ = v___x_1911_;
goto v___jp_1902_;
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = lean_array_fget_borrowed(v___y_1853_, v___x_1908_);
lean_dec(v___x_1908_);
lean_inc(v___x_1912_);
v___x_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
v___y_1903_ = v___x_1913_;
goto v___jp_1902_;
}
v___jp_1882_:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; 
v___x_1884_ = lean_box(0);
lean_inc(v___x_1880_);
v___x_1885_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1880_, v___x_1881_, v___x_1884_, v___y_1856_, v___y_1883_);
v___y_1859_ = v___x_1885_;
goto v___jp_1858_;
}
v___jp_1886_:
{
uint8_t v___x_1889_; lean_object* v___x_1890_; 
v___x_1889_ = lean_unbox(v_fst_1878_);
lean_dec(v_fst_1878_);
lean_inc(v___y_1887_);
lean_inc(v___x_1880_);
v___x_1890_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v___x_1880_, v___y_1887_, v___x_1889_, v___y_1888_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___y_1887_) == 1)
{
lean_object* v_snd_1891_; lean_object* v___x_1892_; 
v_snd_1891_ = lean_ctor_get(v___x_1890_, 1);
lean_inc(v_snd_1891_);
lean_dec_ref(v___x_1890_);
lean_inc(v___x_1880_);
v___x_1892_ = l_Lean_Doc_RoleView_of(v___x_1880_);
if (lean_obj_tag(v___x_1892_) == 1)
{
lean_dec_ref_known(v___x_1892_, 1);
lean_dec_ref_known(v___y_1887_, 1);
v___y_1883_ = v_snd_1891_;
goto v___jp_1882_;
}
else
{
uint8_t v___x_1893_; 
lean_dec(v___x_1892_);
lean_inc(v___x_1880_);
v___x_1893_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_mergesInto(v___x_1880_, v___y_1887_);
if (v___x_1893_ == 0)
{
v___y_1883_ = v_snd_1891_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v_fst_1896_; lean_object* v_snd_1897_; lean_object* v___x_1898_; 
v___x_1894_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0));
v___x_1895_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1894_, v_snd_1891_);
v_fst_1896_ = lean_ctor_get(v___x_1895_, 0);
lean_inc(v_fst_1896_);
v_snd_1897_ = lean_ctor_get(v___x_1895_, 1);
lean_inc(v_snd_1897_);
lean_dec_ref(v___x_1895_);
lean_inc(v___x_1880_);
v___x_1898_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1880_, v___x_1881_, v_fst_1896_, v___y_1856_, v_snd_1897_);
v___y_1859_ = v___x_1898_;
goto v___jp_1858_;
}
}
}
else
{
lean_object* v_snd_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
lean_dec(v___y_1887_);
v_snd_1899_ = lean_ctor_get(v___x_1890_, 1);
lean_inc(v_snd_1899_);
lean_dec_ref(v___x_1890_);
v___x_1900_ = lean_box(0);
lean_inc(v___x_1880_);
v___x_1901_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___lam__0(v___x_1880_, v___x_1881_, v___x_1900_, v___y_1856_, v_snd_1899_);
v___y_1859_ = v___x_1901_;
goto v___jp_1858_;
}
}
v___jp_1902_:
{
if (lean_obj_tag(v___x_1881_) == 0)
{
uint8_t v___x_1904_; 
v___x_1904_ = 0;
v___y_1887_ = v___y_1903_;
v___y_1888_ = v___x_1904_;
goto v___jp_1886_;
}
else
{
lean_object* v_val_1905_; uint8_t v_alternate_1906_; 
v_val_1905_ = lean_ctor_get(v___x_1881_, 0);
v_alternate_1906_ = lean_ctor_get_uint8(v_val_1905_, 1);
v___y_1887_ = v___y_1903_;
v___y_1888_ = v_alternate_1906_;
goto v___jp_1886_;
}
}
}
v___jp_1858_:
{
lean_object* v_fst_1860_; 
v_fst_1860_ = lean_ctor_get(v___y_1859_, 0);
lean_inc(v_fst_1860_);
if (lean_obj_tag(v_fst_1860_) == 0)
{
lean_object* v_snd_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1869_; 
lean_dec(v_a_1854_);
v_snd_1861_ = lean_ctor_get(v___y_1859_, 1);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___y_1859_);
if (v_isSharedCheck_1869_ == 0)
{
lean_object* v_unused_1870_; 
v_unused_1870_ = lean_ctor_get(v___y_1859_, 0);
lean_dec(v_unused_1870_);
v___x_1863_ = v___y_1859_;
v_isShared_1864_ = v_isSharedCheck_1869_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_snd_1861_);
lean_dec(v___y_1859_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1869_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v_a_1865_; lean_object* v___x_1867_; 
v_a_1865_ = lean_ctor_get(v_fst_1860_, 0);
lean_inc(v_a_1865_);
lean_dec_ref_known(v_fst_1860_, 1);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v_a_1865_);
v___x_1867_ = v___x_1863_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_a_1865_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_snd_1861_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
else
{
lean_object* v_snd_1871_; lean_object* v_a_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v_snd_1871_ = lean_ctor_get(v___y_1859_, 1);
lean_inc(v_snd_1871_);
lean_dec_ref(v___y_1859_);
v_a_1872_ = lean_ctor_get(v_fst_1860_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v_fst_1860_, 1);
v___x_1873_ = lean_unsigned_to_nat(1u);
v___x_1874_ = lean_nat_add(v_a_1854_, v___x_1873_);
lean_dec(v_a_1854_);
v_a_1854_ = v___x_1874_;
v_b_1855_ = v_a_1872_;
v___y_1857_ = v_snd_1871_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(lean_object* v_stxs_1916_, uint8_t v_lineStart_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v___x_1920_; lean_object* v___y_1922_; lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1920_ = lean_unsigned_to_nat(0u);
v___x_1938_ = lean_array_get_size(v_stxs_1916_);
v___x_1939_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___closed__0));
v___x_1940_ = lean_nat_dec_lt(v___x_1920_, v___x_1938_);
if (v___x_1940_ == 0)
{
v___y_1922_ = v___x_1939_;
goto v___jp_1921_;
}
else
{
size_t v___x_1941_; size_t v___x_1942_; lean_object* v___x_1943_; 
v___x_1941_ = ((size_t)0ULL);
v___x_1942_ = lean_usize_of_nat(v___x_1938_);
v___x_1943_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__1(v_stxs_1916_, v___x_1941_, v___x_1942_, v___x_1939_);
v___y_1922_ = v___x_1943_;
goto v___jp_1921_;
}
v___jp_1921_:
{
lean_object* v___x_1923_; lean_object* v_prev_x3f_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v_snd_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1936_; 
v___x_1923_ = lean_array_get_size(v___y_1922_);
v_prev_x3f_1924_ = lean_box(0);
v___x_1925_ = lean_box(v_lineStart_1917_);
v___x_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set(v___x_1926_, 1, v_prev_x3f_1924_);
v___x_1927_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v___x_1923_, v___y_1922_, v___x_1920_, v___x_1926_, v_a_1918_, v_a_1919_);
lean_dec_ref(v___y_1922_);
v_snd_1928_ = lean_ctor_get(v___x_1927_, 1);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; 
v_unused_1937_ = lean_ctor_get(v___x_1927_, 0);
lean_dec(v_unused_1937_);
v___x_1930_ = v___x_1927_;
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_snd_1928_);
lean_dec(v___x_1927_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1932_ = lean_box(0);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v___x_1932_);
v___x_1934_ = v___x_1930_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1932_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_snd_1928_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(uint32_t v_char_1944_, lean_object* v_inls_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v_delim_1950_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___x_1961_; lean_object* v_snd_1962_; lean_object* v___y_1964_; lean_object* v___x_1971_; lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1948_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_1949_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_emphRun(v_char_1944_, v_inls_1945_);
v_delim_1950_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__15(v_char_1944_, v___x_1949_, v___x_1948_);
v___x_1961_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_delim_1950_, v_a_1947_);
v_snd_1962_ = lean_ctor_get(v___x_1961_, 1);
lean_inc(v_snd_1962_);
lean_dec_ref(v___x_1961_);
v___x_1971_ = lean_unsigned_to_nat(0u);
v___x_1972_ = lean_array_get_size(v_inls_1945_);
v___x_1973_ = lean_nat_dec_lt(v___x_1971_, v___x_1972_);
if (v___x_1973_ == 0)
{
lean_object* v___x_1974_; 
v___x_1974_ = lean_box(0);
v___y_1964_ = v___x_1974_;
goto v___jp_1963_;
}
else
{
lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1975_ = lean_array_fget_borrowed(v_inls_1945_, v___x_1971_);
lean_inc(v___x_1975_);
v___x_1976_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_openerChar(v___x_1975_);
v___y_1964_ = v___x_1976_;
goto v___jp_1963_;
}
v___jp_1951_:
{
size_t v_sz_1954_; size_t v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; lean_object* v___x_1958_; lean_object* v_snd_1959_; lean_object* v___x_1960_; 
v_sz_1954_ = lean_array_size(v_inls_1945_);
v___x_1955_ = ((size_t)0ULL);
v___x_1956_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_1954_, v___x_1955_, v_inls_1945_);
v___x_1957_ = 0;
v___x_1958_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_1956_, v___x_1957_, v___y_1952_, v___y_1953_);
lean_dec_ref(v___x_1956_);
v_snd_1959_ = lean_ctor_get(v___x_1958_, 1);
lean_inc(v_snd_1959_);
lean_dec_ref(v___x_1958_);
v___x_1960_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v_delim_1950_, v_snd_1959_);
lean_dec_ref(v_delim_1950_);
return v___x_1960_;
}
v___jp_1963_:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1965_ = lean_box_uint32(v_char_1944_);
v___x_1966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
v___x_1967_ = l_instBEqOption_beq___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike_spec__16(v___y_1964_, v___x_1966_);
lean_dec_ref_known(v___x_1966_, 1);
lean_dec(v___y_1964_);
if (v___x_1967_ == 0)
{
v___y_1952_ = v_a_1946_;
v___y_1953_ = v_snd_1962_;
goto v___jp_1951_;
}
else
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v_snd_1970_; 
v___x_1968_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_zwsp___closed__0));
v___x_1969_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_1968_, v_snd_1962_);
v_snd_1970_ = lean_ctor_get(v___x_1969_, 1);
lean_inc(v_snd_1970_);
lean_dec_ref(v___x_1969_);
v___y_1952_ = v_a_1946_;
v___y_1953_ = v_snd_1970_;
goto v___jp_1951_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(lean_object* v___y_1983_, uint8_t v___x_1984_, lean_object* v_as_1985_, size_t v_sz_1986_, size_t v_i_1987_, lean_object* v_b_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
uint8_t v___x_1991_; 
v___x_1991_ = lean_usize_dec_lt(v_i_1987_, v_sz_1986_);
if (v___x_1991_ == 0)
{
lean_object* v___x_1992_; 
lean_dec_ref(v___y_1983_);
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v_b_1988_);
lean_ctor_set(v___x_1992_, 1, v___y_1990_);
return v___x_1992_;
}
else
{
lean_object* v___x_1993_; lean_object* v_snd_1994_; lean_object* v_a_1995_; lean_object* v_contents_1996_; lean_object* v___x_1997_; lean_object* v_snd_1998_; size_t v_sz_1999_; size_t v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v_snd_2005_; lean_object* v___x_2006_; lean_object* v_snd_2007_; lean_object* v___x_2008_; size_t v___x_2009_; size_t v___x_2010_; 
v___x_1993_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_1989_, v___y_1990_);
v_snd_1994_ = lean_ctor_get(v___x_1993_, 1);
lean_inc(v_snd_1994_);
lean_dec_ref(v___x_1993_);
v_a_1995_ = lean_array_uget_borrowed(v_as_1985_, v_i_1987_);
v_contents_1996_ = lean_ctor_get(v_a_1995_, 2);
lean_inc_ref(v___y_1983_);
v___x_1997_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v___y_1983_, v_contents_1996_, v_snd_1994_);
v_snd_1998_ = lean_ctor_get(v___x_1997_, 1);
lean_inc(v_snd_1998_);
lean_dec_ref(v___x_1997_);
v_sz_1999_ = lean_array_size(v_contents_1996_);
v___x_2000_ = ((size_t)0ULL);
lean_inc_ref(v_contents_1996_);
v___x_2001_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_1999_, v___x_2000_, v_contents_1996_);
v___x_2002_ = lean_string_length(v___y_1983_);
v___x_2003_ = lean_nat_add(v___y_1989_, v___x_2002_);
v___x_2004_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2001_, v___x_1984_, v___x_2003_, v_snd_1998_);
lean_dec(v___x_2003_);
lean_dec_ref(v___x_2001_);
v_snd_2005_ = lean_ctor_get(v___x_2004_, 1);
lean_inc(v_snd_2005_);
lean_dec_ref(v___x_2004_);
v___x_2006_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2005_);
v_snd_2007_ = lean_ctor_get(v___x_2006_, 1);
lean_inc(v_snd_2007_);
lean_dec_ref(v___x_2006_);
v___x_2008_ = lean_box(0);
v___x_2009_ = ((size_t)1ULL);
v___x_2010_ = lean_usize_add(v_i_1987_, v___x_2009_);
v_i_1987_ = v___x_2010_;
v_b_1988_ = v___x_2008_;
v___y_1990_ = v_snd_2007_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(uint8_t v___x_2015_, uint8_t v_alternate_2016_, lean_object* v_as_2017_, size_t v_sz_2018_, size_t v_i_2019_, lean_object* v_b_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
uint8_t v___x_2023_; 
v___x_2023_ = lean_usize_dec_lt(v_i_2019_, v_sz_2018_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; 
v___x_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2024_, 0, v_b_2020_);
lean_ctor_set(v___x_2024_, 1, v___y_2022_);
return v___x_2024_;
}
else
{
lean_object* v___x_2025_; lean_object* v_snd_2026_; lean_object* v_a_2027_; lean_object* v___y_2029_; 
v___x_2025_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_2021_, v___y_2022_);
v_snd_2026_ = lean_ctor_get(v___x_2025_, 1);
lean_inc(v_snd_2026_);
lean_dec_ref(v___x_2025_);
v_a_2027_ = lean_array_uget_borrowed(v_as_2017_, v_i_2019_);
if (v_alternate_2016_ == 0)
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2047_ = l_Nat_reprFast(v_b_2020_);
v___x_2048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__0));
v___x_2049_ = lean_string_append(v___x_2047_, v___x_2048_);
v___y_2029_ = v___x_2049_;
goto v___jp_2028_;
}
else
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2050_ = l_Nat_reprFast(v_b_2020_);
v___x_2051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___closed__1));
v___x_2052_ = lean_string_append(v___x_2050_, v___x_2051_);
v___y_2029_ = v___x_2052_;
goto v___jp_2028_;
}
v___jp_2028_:
{
lean_object* v_contents_2030_; lean_object* v___x_2031_; lean_object* v_snd_2032_; size_t v_sz_2033_; size_t v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v_snd_2039_; lean_object* v___x_2040_; lean_object* v_snd_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; size_t v___x_2044_; size_t v___x_2045_; 
v_contents_2030_ = lean_ctor_get(v_a_2027_, 2);
lean_inc_ref(v___y_2029_);
v___x_2031_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_itemStart___redArg(v___y_2029_, v_contents_2030_, v_snd_2026_);
v_snd_2032_ = lean_ctor_get(v___x_2031_, 1);
lean_inc(v_snd_2032_);
lean_dec_ref(v___x_2031_);
v_sz_2033_ = lean_array_size(v_contents_2030_);
v___x_2034_ = ((size_t)0ULL);
lean_inc_ref(v_contents_2030_);
v___x_2035_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2033_, v___x_2034_, v_contents_2030_);
v___x_2036_ = lean_string_length(v___y_2029_);
lean_dec_ref(v___y_2029_);
v___x_2037_ = lean_nat_add(v___y_2021_, v___x_2036_);
v___x_2038_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2035_, v___x_2015_, v___x_2037_, v_snd_2032_);
lean_dec(v___x_2037_);
lean_dec_ref(v___x_2035_);
v_snd_2039_ = lean_ctor_get(v___x_2038_, 1);
lean_inc(v_snd_2039_);
lean_dec_ref(v___x_2038_);
v___x_2040_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2039_);
v_snd_2041_ = lean_ctor_get(v___x_2040_, 1);
lean_inc(v_snd_2041_);
lean_dec_ref(v___x_2040_);
v___x_2042_ = lean_unsigned_to_nat(1u);
v___x_2043_ = lean_nat_add(v_b_2020_, v___x_2042_);
lean_dec(v_b_2020_);
v___x_2044_ = ((size_t)1ULL);
v___x_2045_ = lean_usize_add(v_i_2019_, v___x_2044_);
v_i_2019_ = v___x_2045_;
v_b_2020_ = v___x_2043_;
v___y_2022_ = v_snd_2041_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(uint8_t v___x_2053_, lean_object* v_as_2054_, size_t v_sz_2055_, size_t v_i_2056_, lean_object* v_b_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
uint8_t v___x_2060_; 
v___x_2060_ = lean_usize_dec_lt(v_i_2056_, v_sz_2055_);
if (v___x_2060_ == 0)
{
lean_object* v___x_2061_; 
v___x_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2061_, 0, v_b_2057_);
lean_ctor_set(v___x_2061_, 1, v___y_2059_);
return v___x_2061_;
}
else
{
lean_object* v___x_2062_; lean_object* v_snd_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v_snd_2066_; lean_object* v_a_2067_; lean_object* v_term_2068_; lean_object* v_desc_2069_; lean_object* v___x_2070_; lean_object* v___y_2072_; lean_object* v___y_2073_; uint8_t v___x_2092_; 
v___x_2062_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v___y_2058_, v___y_2059_);
v_snd_2063_ = lean_ctor_get(v___x_2062_, 1);
lean_inc(v_snd_2063_);
lean_dec_ref(v___x_2062_);
v___x_2064_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__4));
v___x_2065_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2064_, v_snd_2063_);
v_snd_2066_ = lean_ctor_get(v___x_2065_, 1);
lean_inc(v_snd_2066_);
lean_dec_ref(v___x_2065_);
v_a_2067_ = lean_array_uget_borrowed(v_as_2054_, v_i_2056_);
v_term_2068_ = lean_ctor_get(v_a_2067_, 2);
v_desc_2069_ = lean_ctor_get(v_a_2067_, 3);
v___x_2070_ = lean_box(0);
v___x_2092_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_term_2068_);
if (v___x_2092_ == 0)
{
v___y_2072_ = v___y_2058_;
v___y_2073_ = v_snd_2066_;
goto v___jp_2071_;
}
else
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v_snd_2095_; 
v___x_2093_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2094_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2093_, v_snd_2066_);
v_snd_2095_ = lean_ctor_get(v___x_2094_, 1);
lean_inc(v_snd_2095_);
lean_dec_ref(v___x_2094_);
v___y_2072_ = v___y_2058_;
v___y_2073_ = v_snd_2095_;
goto v___jp_2071_;
}
v___jp_2071_:
{
size_t v_sz_2074_; size_t v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v_snd_2078_; lean_object* v___x_2079_; lean_object* v_snd_2080_; size_t v_sz_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v_snd_2086_; lean_object* v___x_2087_; lean_object* v_snd_2088_; size_t v___x_2089_; size_t v___x_2090_; 
v_sz_2074_ = lean_array_size(v_term_2068_);
v___x_2075_ = ((size_t)0ULL);
lean_inc_ref(v_term_2068_);
v___x_2076_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2074_, v___x_2075_, v_term_2068_);
v___x_2077_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2076_, v___x_2053_, v___y_2072_, v___y_2073_);
lean_dec_ref(v___x_2076_);
v_snd_2078_ = lean_ctor_get(v___x_2077_, 1);
lean_inc(v_snd_2078_);
lean_dec_ref(v___x_2077_);
v___x_2079_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2078_);
v_snd_2080_ = lean_ctor_get(v___x_2079_, 1);
lean_inc(v_snd_2080_);
lean_dec_ref(v___x_2079_);
v_sz_2081_ = lean_array_size(v_desc_2069_);
lean_inc_ref(v_desc_2069_);
v___x_2082_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2081_, v___x_2075_, v_desc_2069_);
v___x_2083_ = lean_unsigned_to_nat(2u);
v___x_2084_ = lean_nat_add(v___y_2072_, v___x_2083_);
v___x_2085_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2082_, v___x_2053_, v___x_2084_, v_snd_2080_);
lean_dec(v___x_2084_);
lean_dec_ref(v___x_2082_);
v_snd_2086_ = lean_ctor_get(v___x_2085_, 1);
lean_inc(v_snd_2086_);
lean_dec_ref(v___x_2085_);
v___x_2087_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2086_);
v_snd_2088_ = lean_ctor_get(v___x_2087_, 1);
lean_inc(v_snd_2088_);
lean_dec_ref(v___x_2087_);
v___x_2089_ = ((size_t)1ULL);
v___x_2090_ = lean_usize_add(v_i_2056_, v___x_2089_);
v_i_2056_ = v___x_2090_;
v_b_2057_ = v___x_2070_;
v___y_2059_ = v_snd_2088_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(lean_object* v_stx_2099_, lean_object* v_next_x3f_2100_, uint8_t v_atLineStart_2101_, uint8_t v_alternate_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_){
_start:
{
lean_object* v___y_2106_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___x_2136_; lean_object* v___x_2137_; uint8_t v___x_2138_; 
lean_inc(v_stx_2099_);
v___x_2136_ = l_Lean_Syntax_getKind(v_stx_2099_);
v___x_2137_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__3));
v___x_2138_ = lean_name_eq(v___x_2136_, v___x_2137_);
lean_dec(v___x_2136_);
if (v___x_2138_ == 0)
{
lean_object* v___x_2139_; 
lean_inc(v_stx_2099_);
v___x_2139_ = l_Lean_Doc_ArgValView_of(v_stx_2099_);
if (lean_obj_tag(v___x_2139_) == 1)
{
lean_object* v_val_2140_; 
lean_dec(v_next_x3f_2100_);
lean_dec(v_stx_2099_);
v_val_2140_ = lean_ctor_get(v___x_2139_, 0);
lean_inc(v_val_2140_);
lean_dec_ref_known(v___x_2139_, 1);
if (lean_obj_tag(v_val_2140_) == 1)
{
lean_object* v_x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v_x_2141_ = lean_ctor_get(v_val_2140_, 0);
lean_inc(v_x_2141_);
lean_dec_ref_known(v_val_2140_, 1);
v___x_2142_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_x_2141_);
v___x_2143_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2142_, v_a_2104_);
lean_dec_ref(v___x_2142_);
return v___x_2143_;
}
else
{
lean_object* v_lit_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v_lit_2144_ = lean_ctor_get(v_val_2140_, 0);
lean_inc(v_lit_2144_);
lean_dec(v_val_2140_);
v___x_2145_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_atomString(v_lit_2144_);
v___x_2146_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2145_, v_a_2104_);
lean_dec_ref(v___x_2145_);
return v___x_2146_;
}
}
else
{
lean_object* v___x_2147_; 
lean_dec(v___x_2139_);
lean_inc(v_stx_2099_);
v___x_2147_ = l_Lean_Doc_ArgView_of(v_stx_2099_);
if (lean_obj_tag(v___x_2147_) == 1)
{
lean_object* v_val_2148_; 
lean_dec(v_next_x3f_2100_);
lean_dec(v_stx_2099_);
v_val_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc(v_val_2148_);
lean_dec_ref_known(v___x_2147_, 1);
switch(lean_obj_tag(v_val_2148_))
{
case 0:
{
lean_object* v_val_2149_; lean_object* v___x_2150_; 
v_val_2149_ = lean_ctor_get(v_val_2148_, 1);
lean_inc(v_val_2149_);
lean_dec_ref_known(v_val_2148_, 2);
v___x_2150_ = lean_box(0);
v_stx_2099_ = v_val_2149_;
v_next_x3f_2100_ = v___x_2150_;
v_atLineStart_2101_ = v___x_2138_;
v_alternate_2102_ = v___x_2138_;
goto _start;
}
case 1:
{
lean_object* v_name_2152_; lean_object* v_val_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v_snd_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v_snd_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v_snd_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v_snd_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v_name_2152_ = lean_ctor_get(v_val_2148_, 2);
lean_inc(v_name_2152_);
v_val_2153_ = lean_ctor_get(v_val_2148_, 4);
lean_inc(v_val_2153_);
lean_dec_ref_known(v_val_2148_, 5);
v___x_2154_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__0));
v___x_2155_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2154_, v_a_2104_);
v_snd_2156_ = lean_ctor_get(v___x_2155_, 1);
lean_inc(v_snd_2156_);
lean_dec_ref(v___x_2155_);
v___x_2157_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2152_);
v___x_2158_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2157_, v_snd_2156_);
lean_dec_ref(v___x_2157_);
v_snd_2159_ = lean_ctor_get(v___x_2158_, 1);
lean_inc(v_snd_2159_);
lean_dec_ref(v___x_2158_);
v___x_2160_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__4));
v___x_2161_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2160_, v_snd_2159_);
v_snd_2162_ = lean_ctor_get(v___x_2161_, 1);
lean_inc(v_snd_2162_);
lean_dec_ref(v___x_2161_);
v___x_2163_ = lean_box(0);
v___x_2164_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_val_2153_, v___x_2163_, v___x_2138_, v___x_2138_, v_a_2103_, v_snd_2162_);
v_snd_2165_ = lean_ctor_get(v___x_2164_, 1);
lean_inc(v_snd_2165_);
lean_dec_ref(v___x_2164_);
v___x_2166_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__0));
v___x_2167_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2166_, v_snd_2165_);
return v___x_2167_;
}
default: 
{
lean_object* v_name_2168_; uint8_t v_isOn_2169_; lean_object* v___y_2171_; 
v_name_2168_ = lean_ctor_get(v_val_2148_, 2);
lean_inc(v_name_2168_);
v_isOn_2169_ = lean_ctor_get_uint8(v_val_2148_, sizeof(void*)*3);
lean_dec_ref_known(v_val_2148_, 3);
if (v_isOn_2169_ == 0)
{
lean_object* v___x_2176_; 
v___x_2176_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__7));
v___y_2171_ = v___x_2176_;
goto v___jp_2170_;
}
else
{
lean_object* v___x_2177_; 
v___x_2177_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__5));
v___y_2171_ = v___x_2177_;
goto v___jp_2170_;
}
v___jp_2170_:
{
lean_object* v___x_2172_; lean_object* v_snd_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2172_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2171_, v_a_2104_);
v_snd_2173_ = lean_ctor_get(v___x_2172_, 1);
lean_inc(v_snd_2173_);
lean_dec_ref(v___x_2172_);
v___x_2174_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2168_);
v___x_2175_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2174_, v_snd_2173_);
lean_dec_ref(v___x_2174_);
return v___x_2175_;
}
}
}
}
else
{
lean_object* v___x_2178_; 
lean_dec(v___x_2147_);
lean_inc(v_stx_2099_);
v___x_2178_ = l_Lean_Doc_LinkTargetView_of(v_stx_2099_);
if (lean_obj_tag(v___x_2178_) == 1)
{
lean_object* v_val_2179_; lean_object* v___x_2180_; 
lean_dec(v_next_x3f_2100_);
lean_dec(v_stx_2099_);
v_val_2179_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_val_2179_);
lean_dec_ref_known(v___x_2178_, 1);
v___x_2180_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_val_2179_, v_a_2104_);
lean_dec(v_val_2179_);
return v___x_2180_;
}
else
{
lean_object* v___x_2181_; 
lean_dec(v___x_2178_);
lean_inc(v_stx_2099_);
v___x_2181_ = l_Lean_Doc_InlineView_of(v_stx_2099_);
if (lean_obj_tag(v___x_2181_) == 1)
{
lean_object* v_val_2182_; 
lean_dec(v_stx_2099_);
v_val_2182_ = lean_ctor_get(v___x_2181_, 0);
lean_inc(v_val_2182_);
lean_dec_ref_known(v___x_2181_, 1);
switch(lean_obj_tag(v_val_2182_))
{
case 0:
{
lean_object* v_view_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_dec(v_next_x3f_2100_);
v_view_2183_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2183_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2184_ = l_Lean_Doc_TextView_getVersoText(v_view_2183_);
lean_dec_ref(v_view_2183_);
v___x_2185_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString(v_atLineStart_2101_, v___x_2184_);
v___x_2186_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2185_, v_a_2104_);
lean_dec_ref(v___x_2185_);
return v___x_2186_;
}
case 1:
{
lean_object* v_view_2187_; lean_object* v_content_2188_; uint32_t v___x_2189_; lean_object* v___x_2190_; 
lean_dec(v_next_x3f_2100_);
v_view_2187_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2187_);
lean_dec_ref_known(v_val_2182_, 1);
v_content_2188_ = lean_ctor_get(v_view_2187_, 2);
lean_inc_ref(v_content_2188_);
lean_dec_ref(v_view_2187_);
v___x_2189_ = 95;
v___x_2190_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v___x_2189_, v_content_2188_, v_a_2103_, v_a_2104_);
return v___x_2190_;
}
case 2:
{
lean_object* v_view_2191_; lean_object* v_content_2192_; uint32_t v___x_2193_; lean_object* v___x_2194_; 
lean_dec(v_next_x3f_2100_);
v_view_2191_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2191_);
lean_dec_ref_known(v_val_2182_, 1);
v_content_2192_ = lean_ctor_get(v_view_2191_, 2);
lean_inc_ref(v_content_2192_);
lean_dec_ref(v_view_2191_);
v___x_2193_ = 42;
v___x_2194_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v___x_2193_, v_content_2192_, v_a_2103_, v_a_2104_);
return v___x_2194_;
}
case 3:
{
lean_object* v_view_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
lean_dec(v_next_x3f_2100_);
v_view_2195_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2195_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2196_ = l_Lean_Doc_CodeView_getVersoCode(v_view_2195_);
lean_dec_ref(v_view_2195_);
v___x_2197_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(v___x_2196_);
v___x_2198_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2197_, v_a_2104_);
lean_dec_ref(v___x_2197_);
return v___x_2198_;
}
case 4:
{
lean_object* v_view_2199_; lean_object* v___y_2201_; uint8_t v_mode_2207_; 
lean_dec(v_next_x3f_2100_);
v_view_2199_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2199_);
lean_dec_ref_known(v_val_2182_, 1);
v_mode_2207_ = lean_ctor_get_uint8(v_view_2199_, sizeof(void*)*3);
if (v_mode_2207_ == 0)
{
lean_object* v___x_2208_; 
v___x_2208_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__5));
v___y_2201_ = v___x_2208_;
goto v___jp_2200_;
}
else
{
lean_object* v___x_2209_; 
v___x_2209_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__6));
v___y_2201_ = v___x_2209_;
goto v___jp_2200_;
}
v___jp_2200_:
{
lean_object* v___x_2202_; lean_object* v_snd_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2202_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2201_, v_a_2104_);
v_snd_2203_ = lean_ctor_get(v___x_2202_, 1);
lean_inc(v_snd_2203_);
lean_dec_ref(v___x_2202_);
v___x_2204_ = l_Lean_Doc_MathView_getVersoCode(v_view_2199_);
lean_dec_ref(v_view_2199_);
v___x_2205_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString(v___x_2204_);
v___x_2206_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2205_, v_snd_2203_);
lean_dec_ref(v___x_2205_);
return v___x_2206_;
}
}
case 5:
{
lean_object* v_view_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v_snd_2213_; lean_object* v_content_2214_; lean_object* v_target_2215_; size_t v_sz_2216_; size_t v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v_snd_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v_snd_2223_; lean_object* v___x_2224_; 
lean_dec(v_next_x3f_2100_);
v_view_2210_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2210_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2211_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2212_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2211_, v_a_2104_);
v_snd_2213_ = lean_ctor_get(v___x_2212_, 1);
lean_inc(v_snd_2213_);
lean_dec_ref(v___x_2212_);
v_content_2214_ = lean_ctor_get(v_view_2210_, 2);
lean_inc_ref(v_content_2214_);
v_target_2215_ = lean_ctor_get(v_view_2210_, 4);
lean_inc_ref(v_target_2215_);
lean_dec_ref(v_view_2210_);
v_sz_2216_ = lean_array_size(v_content_2214_);
v___x_2217_ = ((size_t)0ULL);
v___x_2218_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2216_, v___x_2217_, v_content_2214_);
v___x_2219_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2218_, v___x_2138_, v_a_2103_, v_snd_2213_);
lean_dec_ref(v___x_2218_);
v_snd_2220_ = lean_ctor_get(v___x_2219_, 1);
lean_inc(v_snd_2220_);
lean_dec_ref(v___x_2219_);
v___x_2221_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2222_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2221_, v_snd_2220_);
v_snd_2223_ = lean_ctor_get(v___x_2222_, 1);
lean_inc(v_snd_2223_);
lean_dec_ref(v___x_2222_);
v___x_2224_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_target_2215_, v_snd_2223_);
lean_dec_ref(v_target_2215_);
return v___x_2224_;
}
case 6:
{
lean_object* v_view_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v_snd_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v_snd_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v_snd_2235_; lean_object* v_target_2236_; lean_object* v___x_2237_; 
lean_dec(v_next_x3f_2100_);
v_view_2225_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2225_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2226_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__7));
v___x_2227_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2226_, v_a_2104_);
v_snd_2228_ = lean_ctor_get(v___x_2227_, 1);
lean_inc(v_snd_2228_);
lean_dec_ref(v___x_2227_);
v___x_2229_ = l_Lean_Doc_ImageView_getAlt(v_view_2225_);
v___x_2230_ = l_Lean_Doc_escapeVersoImageAlt(v___x_2229_);
lean_dec_ref(v___x_2229_);
v___x_2231_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2230_, v_snd_2228_);
lean_dec_ref(v___x_2230_);
v_snd_2232_ = lean_ctor_get(v___x_2231_, 1);
lean_inc(v_snd_2232_);
lean_dec_ref(v___x_2231_);
v___x_2233_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2234_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2233_, v_snd_2232_);
v_snd_2235_ = lean_ctor_get(v___x_2234_, 1);
lean_inc(v_snd_2235_);
lean_dec_ref(v___x_2234_);
v_target_2236_ = lean_ctor_get(v_view_2225_, 4);
lean_inc_ref(v_target_2236_);
lean_dec_ref(v_view_2225_);
v___x_2237_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg(v_target_2236_, v_snd_2235_);
lean_dec_ref(v_target_2236_);
return v___x_2237_;
}
case 7:
{
lean_object* v_view_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v_snd_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v_snd_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
lean_dec(v_next_x3f_2100_);
v_view_2238_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2238_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2239_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8));
v___x_2240_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2239_, v_a_2104_);
v_snd_2241_ = lean_ctor_get(v___x_2240_, 1);
lean_inc(v_snd_2241_);
lean_dec_ref(v___x_2240_);
v___x_2242_ = l_Lean_Doc_FootnoteView_getName(v_view_2238_);
lean_dec_ref(v_view_2238_);
v___x_2243_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2242_, v_snd_2241_);
lean_dec_ref(v___x_2242_);
v_snd_2244_ = lean_ctor_get(v___x_2243_, 1);
lean_inc(v_snd_2244_);
lean_dec_ref(v___x_2243_);
v___x_2245_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2246_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2245_, v_snd_2244_);
return v___x_2246_;
}
case 8:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; 
lean_dec_ref_known(v_val_2182_, 1);
lean_dec(v_next_x3f_2100_);
v___x_2247_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2248_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2247_, v_a_2104_);
return v___x_2248_;
}
default: 
{
lean_object* v_view_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v_snd_2252_; lean_object* v_name_2253_; lean_object* v_args_2254_; lean_object* v_content_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v_snd_2258_; lean_object* v___x_2259_; size_t v_sz_2260_; size_t v___x_2261_; lean_object* v___x_2262_; lean_object* v_snd_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v_snd_2266_; lean_object* v___x_2277_; 
v_view_2249_ = lean_ctor_get(v_val_2182_, 0);
lean_inc_ref(v_view_2249_);
lean_dec_ref_known(v_val_2182_, 1);
v___x_2250_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9));
v___x_2251_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2250_, v_a_2104_);
v_snd_2252_ = lean_ctor_get(v___x_2251_, 1);
lean_inc(v_snd_2252_);
lean_dec_ref(v___x_2251_);
v_name_2253_ = lean_ctor_get(v_view_2249_, 2);
lean_inc(v_name_2253_);
v_args_2254_ = lean_ctor_get(v_view_2249_, 3);
lean_inc_ref(v_args_2254_);
v_content_2255_ = lean_ctor_get(v_view_2249_, 6);
lean_inc_ref(v_content_2255_);
lean_dec_ref(v_view_2249_);
v___x_2256_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2253_);
v___x_2257_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2256_, v_snd_2252_);
lean_dec_ref(v___x_2256_);
v_snd_2258_ = lean_ctor_get(v___x_2257_, 1);
lean_inc(v_snd_2258_);
lean_dec_ref(v___x_2257_);
v___x_2259_ = lean_box(0);
v_sz_2260_ = lean_array_size(v_args_2254_);
v___x_2261_ = ((size_t)0ULL);
v___x_2262_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2138_, v_args_2254_, v_sz_2260_, v___x_2261_, v___x_2259_, v_a_2103_, v_snd_2258_);
lean_dec_ref(v_args_2254_);
v_snd_2263_ = lean_ctor_get(v___x_2262_, 1);
lean_inc(v_snd_2263_);
lean_dec_ref(v___x_2262_);
v___x_2264_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10));
v___x_2265_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2264_, v_snd_2263_);
v_snd_2266_ = lean_ctor_get(v___x_2265_, 1);
lean_inc(v_snd_2266_);
lean_dec_ref(v___x_2265_);
v___x_2277_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_selfDelimiting_x3f(v_content_2255_);
if (lean_obj_tag(v___x_2277_) == 1)
{
lean_object* v_val_2278_; uint8_t v___x_2279_; 
v_val_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_val_2278_);
lean_dec_ref_known(v___x_2277_, 1);
v___x_2279_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_runsInto(v_val_2278_, v_next_x3f_2100_);
if (v___x_2279_ == 0)
{
size_t v_sz_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_sz_2280_ = lean_array_size(v_content_2255_);
v___x_2281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2280_, v___x_2261_, v_content_2255_);
v___x_2282_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2281_, v___x_2279_, v_a_2103_, v_snd_2266_);
lean_dec_ref(v___x_2281_);
return v___x_2282_;
}
else
{
goto v___jp_2267_;
}
}
else
{
lean_dec(v___x_2277_);
lean_dec(v_next_x3f_2100_);
goto v___jp_2267_;
}
v___jp_2267_:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v_snd_2270_; size_t v_sz_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v_snd_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2268_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2269_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2268_, v_snd_2266_);
v_snd_2270_ = lean_ctor_get(v___x_2269_, 1);
lean_inc(v_snd_2270_);
lean_dec_ref(v___x_2269_);
v_sz_2271_ = lean_array_size(v_content_2255_);
v___x_2272_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2271_, v___x_2261_, v_content_2255_);
v___x_2273_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2272_, v___x_2138_, v_a_2103_, v_snd_2270_);
lean_dec_ref(v___x_2272_);
v_snd_2274_ = lean_ctor_get(v___x_2273_, 1);
lean_inc(v_snd_2274_);
lean_dec_ref(v___x_2273_);
v___x_2275_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__2));
v___x_2276_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2275_, v_snd_2274_);
return v___x_2276_;
}
}
}
}
else
{
lean_object* v___x_2283_; 
lean_dec(v___x_2181_);
lean_dec(v_next_x3f_2100_);
lean_inc(v_stx_2099_);
v___x_2283_ = l_Lean_Doc_BlockView_of(v_stx_2099_);
if (lean_obj_tag(v___x_2283_) == 1)
{
lean_object* v_val_2284_; 
v_val_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc(v_val_2284_);
lean_dec_ref_known(v___x_2283_, 1);
switch(lean_obj_tag(v_val_2284_))
{
case 0:
{
lean_object* v_view_2285_; lean_object* v_content_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; 
lean_dec(v_stx_2099_);
v_view_2285_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2285_);
lean_dec_ref_known(v_val_2284_, 1);
v_content_2286_ = lean_ctor_get(v_view_2285_, 1);
lean_inc_ref(v_content_2286_);
lean_dec_ref(v_view_2285_);
v___x_2287_ = lean_unsigned_to_nat(0u);
v___x_2288_ = lean_array_get_size(v_content_2286_);
v___x_2289_ = lean_nat_dec_lt(v___x_2287_, v___x_2288_);
if (v___x_2289_ == 0)
{
lean_dec_ref(v_content_2286_);
goto v___jp_2133_;
}
else
{
if (v___x_2289_ == 0)
{
lean_dec_ref(v_content_2286_);
goto v___jp_2133_;
}
else
{
size_t v___x_2290_; size_t v___x_2291_; uint8_t v___x_2292_; lean_object* v___y_2294_; lean_object* v___y_2295_; 
v___x_2290_ = ((size_t)0ULL);
v___x_2291_ = lean_usize_of_nat(v___x_2288_);
v___x_2292_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__5(v___x_2138_, v_content_2286_, v___x_2290_, v___x_2291_);
if (v___x_2292_ == 0)
{
lean_dec_ref(v_content_2286_);
goto v___jp_2133_;
}
else
{
lean_object* v___x_2301_; lean_object* v_snd_2302_; 
v___x_2301_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2302_ = lean_ctor_get(v___x_2301_, 1);
lean_inc(v_snd_2302_);
lean_dec_ref(v___x_2301_);
if (v___x_2289_ == 0)
{
goto v___jp_2303_;
}
else
{
if (v___x_2289_ == 0)
{
goto v___jp_2303_;
}
else
{
uint8_t v___x_2307_; 
v___x_2307_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__6(v___x_2292_, v___x_2138_, v_content_2286_, v___x_2290_, v___x_2291_);
if (v___x_2307_ == 0)
{
goto v___jp_2303_;
}
else
{
v___y_2294_ = v_a_2103_;
v___y_2295_ = v_snd_2302_;
goto v___jp_2293_;
}
}
}
v___jp_2303_:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v_snd_2306_; 
v___x_2304_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2305_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2304_, v_snd_2302_);
v_snd_2306_ = lean_ctor_get(v___x_2305_, 1);
lean_inc(v_snd_2306_);
lean_dec_ref(v___x_2305_);
v___y_2294_ = v_a_2103_;
v___y_2295_ = v_snd_2306_;
goto v___jp_2293_;
}
}
v___jp_2293_:
{
size_t v_sz_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v_snd_2299_; lean_object* v___x_2300_; 
v_sz_2296_ = lean_array_size(v_content_2286_);
v___x_2297_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2296_, v___x_2290_, v_content_2286_);
v___x_2298_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2297_, v___x_2292_, v___y_2294_, v___y_2295_);
lean_dec_ref(v___x_2297_);
v_snd_2299_ = lean_ctor_get(v___x_2298_, 1);
lean_inc(v_snd_2299_);
lean_dec_ref(v___x_2298_);
v___x_2300_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2299_);
return v___x_2300_;
}
}
}
}
case 1:
{
lean_object* v_view_2308_; lean_object* v___y_2310_; 
lean_dec(v_stx_2099_);
v_view_2308_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2308_);
lean_dec_ref_known(v_val_2284_, 1);
if (v_alternate_2102_ == 0)
{
lean_object* v___x_2318_; 
v___x_2318_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__11));
v___y_2310_ = v___x_2318_;
goto v___jp_2309_;
}
else
{
lean_object* v___x_2319_; 
v___x_2319_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__8));
v___y_2310_ = v___x_2319_;
goto v___jp_2309_;
}
v___jp_2309_:
{
lean_object* v_items_2311_; lean_object* v___x_2312_; size_t v_sz_2313_; size_t v___x_2314_; lean_object* v___x_2315_; lean_object* v_snd_2316_; lean_object* v___x_2317_; 
v_items_2311_ = lean_ctor_get(v_view_2308_, 1);
lean_inc_ref(v_items_2311_);
lean_dec_ref(v_view_2308_);
v___x_2312_ = lean_box(0);
v_sz_2313_ = lean_array_size(v_items_2311_);
v___x_2314_ = ((size_t)0ULL);
lean_inc_ref(v___y_2310_);
v___x_2315_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(v___y_2310_, v___x_2138_, v_items_2311_, v_sz_2313_, v___x_2314_, v___x_2312_, v_a_2103_, v_a_2104_);
lean_dec_ref(v_items_2311_);
v_snd_2316_ = lean_ctor_get(v___x_2315_, 1);
lean_inc(v_snd_2316_);
lean_dec_ref(v___x_2315_);
v___x_2317_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2316_);
return v___x_2317_;
}
}
case 2:
{
lean_object* v_view_2320_; lean_object* v_start_2321_; lean_object* v_items_2322_; size_t v_sz_2323_; size_t v___x_2324_; lean_object* v___x_2325_; lean_object* v_snd_2326_; lean_object* v___x_2327_; 
lean_dec(v_stx_2099_);
v_view_2320_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2320_);
lean_dec_ref_known(v_val_2284_, 1);
v_start_2321_ = lean_ctor_get(v_view_2320_, 1);
lean_inc(v_start_2321_);
v_items_2322_ = lean_ctor_get(v_view_2320_, 2);
lean_inc_ref(v_items_2322_);
lean_dec_ref(v_view_2320_);
v_sz_2323_ = lean_array_size(v_items_2322_);
v___x_2324_ = ((size_t)0ULL);
v___x_2325_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(v___x_2138_, v_alternate_2102_, v_items_2322_, v_sz_2323_, v___x_2324_, v_start_2321_, v_a_2103_, v_a_2104_);
lean_dec_ref(v_items_2322_);
v_snd_2326_ = lean_ctor_get(v___x_2325_, 1);
lean_inc(v_snd_2326_);
lean_dec_ref(v___x_2325_);
v___x_2327_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2326_);
return v___x_2327_;
}
case 3:
{
lean_object* v_view_2328_; lean_object* v_items_2329_; lean_object* v___x_2330_; size_t v_sz_2331_; size_t v___x_2332_; lean_object* v___x_2333_; lean_object* v_snd_2334_; lean_object* v___x_2335_; 
lean_dec(v_stx_2099_);
v_view_2328_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2328_);
lean_dec_ref_known(v_val_2284_, 1);
v_items_2329_ = lean_ctor_get(v_view_2328_, 1);
lean_inc_ref(v_items_2329_);
lean_dec_ref(v_view_2328_);
v___x_2330_ = lean_box(0);
v_sz_2331_ = lean_array_size(v_items_2329_);
v___x_2332_ = ((size_t)0ULL);
v___x_2333_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(v___x_2138_, v_items_2329_, v_sz_2331_, v___x_2332_, v___x_2330_, v_a_2103_, v_a_2104_);
lean_dec_ref(v_items_2329_);
v_snd_2334_ = lean_ctor_get(v___x_2333_, 1);
lean_inc(v_snd_2334_);
lean_dec_ref(v___x_2333_);
v___x_2335_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2334_);
return v___x_2335_;
}
case 4:
{
lean_object* v_view_2336_; lean_object* v___x_2337_; lean_object* v_snd_2338_; lean_object* v_content_2339_; lean_object* v___y_2341_; lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; 
lean_dec(v_stx_2099_);
v_view_2336_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2336_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2337_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2338_ = lean_ctor_get(v___x_2337_, 1);
lean_inc(v_snd_2338_);
lean_dec_ref(v___x_2337_);
v_content_2339_ = lean_ctor_get(v_view_2336_, 2);
lean_inc_ref(v_content_2339_);
lean_dec_ref(v_view_2336_);
v___x_2352_ = lean_array_get_size(v_content_2339_);
v___x_2353_ = lean_unsigned_to_nat(0u);
v___x_2354_ = lean_nat_dec_eq(v___x_2352_, v___x_2353_);
if (v___x_2354_ == 0)
{
lean_object* v___x_2355_; 
v___x_2355_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__12));
v___y_2341_ = v___x_2355_;
goto v___jp_2340_;
}
else
{
lean_object* v___x_2356_; 
v___x_2356_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__9));
v___y_2341_ = v___x_2356_;
goto v___jp_2340_;
}
v___jp_2340_:
{
lean_object* v___x_2342_; lean_object* v_snd_2343_; size_t v_sz_2344_; size_t v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v_snd_2350_; lean_object* v___x_2351_; 
v___x_2342_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2341_, v_snd_2338_);
v_snd_2343_ = lean_ctor_get(v___x_2342_, 1);
lean_inc(v_snd_2343_);
lean_dec_ref(v___x_2342_);
v_sz_2344_ = lean_array_size(v_content_2339_);
v___x_2345_ = ((size_t)0ULL);
v___x_2346_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2344_, v___x_2345_, v_content_2339_);
v___x_2347_ = lean_unsigned_to_nat(2u);
v___x_2348_ = lean_nat_add(v_a_2103_, v___x_2347_);
v___x_2349_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2346_, v___x_2138_, v___x_2348_, v_snd_2343_);
lean_dec(v___x_2348_);
lean_dec_ref(v___x_2346_);
v_snd_2350_ = lean_ctor_get(v___x_2349_, 1);
lean_inc(v_snd_2350_);
lean_dec_ref(v___x_2349_);
v___x_2351_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2350_);
return v___x_2351_;
}
}
case 5:
{
lean_object* v_view_2357_; lean_object* v___x_2358_; lean_object* v_snd_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2384_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; 
lean_dec(v_stx_2099_);
v_view_2357_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2357_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2358_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2359_ = lean_ctor_get(v___x_2358_, 1);
lean_inc(v_snd_2359_);
lean_dec_ref(v___x_2358_);
v___x_2360_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2361_ = lean_unsigned_to_nat(3u);
v___x_2362_ = l_Lean_Doc_CodeBlockView_getVersoCodeBlock(v_view_2357_);
v___x_2400_ = l_Lean_Doc_longestBacktickRun(v___x_2362_);
v___x_2401_ = lean_unsigned_to_nat(1u);
v___x_2402_ = lean_nat_add(v___x_2400_, v___x_2401_);
lean_dec(v___x_2400_);
v___x_2403_ = lean_nat_dec_le(v___x_2361_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_dec(v___x_2402_);
v___y_2384_ = v___x_2361_;
goto v___jp_2383_;
}
else
{
v___y_2384_ = v___x_2402_;
goto v___jp_2383_;
}
v___jp_2363_:
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_string_append(v___x_2362_, v___y_2364_);
v___y_2115_ = v___y_2364_;
v___y_2116_ = v___y_2365_;
v___y_2117_ = v___y_2366_;
v___y_2118_ = v___y_2367_;
v___y_2119_ = v___x_2368_;
goto v___jp_2114_;
}
v___jp_2369_:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v_snd_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; 
v___x_2373_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2374_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2373_, v___y_2372_);
v_snd_2375_ = lean_ctor_get(v___x_2374_, 1);
lean_inc(v_snd_2375_);
lean_dec_ref(v___x_2374_);
v___x_2376_ = lean_string_utf8_byte_size(v___x_2362_);
v___x_2377_ = lean_unsigned_to_nat(0u);
v___x_2378_ = lean_nat_dec_eq(v___x_2376_, v___x_2377_);
if (v___x_2378_ == 0)
{
lean_object* v___x_2379_; uint8_t v___x_2380_; 
v___x_2379_ = lean_unsigned_to_nat(1u);
v___x_2380_ = lean_nat_dec_le(v___x_2379_, v___x_2376_);
if (v___x_2380_ == 0)
{
v___y_2364_ = v___x_2373_;
v___y_2365_ = v___y_2370_;
v___y_2366_ = v_snd_2375_;
v___y_2367_ = v___y_2371_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2381_; uint8_t v___x_2382_; 
v___x_2381_ = lean_nat_sub(v___x_2376_, v___x_2379_);
v___x_2382_ = lean_string_memcmp(v___x_2362_, v___x_2373_, v___x_2381_, v___x_2377_, v___x_2379_);
lean_dec(v___x_2381_);
if (v___x_2382_ == 0)
{
v___y_2364_ = v___x_2373_;
v___y_2365_ = v___y_2370_;
v___y_2366_ = v_snd_2375_;
v___y_2367_ = v___y_2371_;
goto v___jp_2363_;
}
else
{
v___y_2115_ = v___x_2373_;
v___y_2116_ = v___y_2370_;
v___y_2117_ = v_snd_2375_;
v___y_2118_ = v___y_2371_;
v___y_2119_ = v___x_2362_;
goto v___jp_2114_;
}
}
}
else
{
v___y_2115_ = v___x_2373_;
v___y_2116_ = v___y_2370_;
v___y_2117_ = v_snd_2375_;
v___y_2118_ = v___y_2371_;
v___y_2119_ = v___x_2362_;
goto v___jp_2114_;
}
}
v___jp_2383_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v_name_x3f_2387_; 
v___x_2385_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_codeString_spec__0(v___y_2384_, v___x_2360_);
v___x_2386_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2385_, v_snd_2359_);
v_name_x3f_2387_ = lean_ctor_get(v_view_2357_, 2);
lean_inc(v_name_x3f_2387_);
if (lean_obj_tag(v_name_x3f_2387_) == 1)
{
lean_object* v_snd_2388_; lean_object* v_args_2389_; lean_object* v_val_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v_snd_2393_; lean_object* v___x_2394_; size_t v_sz_2395_; size_t v___x_2396_; lean_object* v___x_2397_; lean_object* v_snd_2398_; 
v_snd_2388_ = lean_ctor_get(v___x_2386_, 1);
lean_inc(v_snd_2388_);
lean_dec_ref(v___x_2386_);
v_args_2389_ = lean_ctor_get(v_view_2357_, 3);
lean_inc_ref(v_args_2389_);
lean_dec_ref(v_view_2357_);
v_val_2390_ = lean_ctor_get(v_name_x3f_2387_, 0);
lean_inc(v_val_2390_);
lean_dec_ref_known(v_name_x3f_2387_, 1);
v___x_2391_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_val_2390_);
v___x_2392_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2391_, v_snd_2388_);
lean_dec_ref(v___x_2391_);
v_snd_2393_ = lean_ctor_get(v___x_2392_, 1);
lean_inc(v_snd_2393_);
lean_dec_ref(v___x_2392_);
v___x_2394_ = lean_box(0);
v_sz_2395_ = lean_array_size(v_args_2389_);
v___x_2396_ = ((size_t)0ULL);
v___x_2397_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2138_, v_args_2389_, v_sz_2395_, v___x_2396_, v___x_2394_, v_a_2103_, v_snd_2393_);
lean_dec_ref(v_args_2389_);
v_snd_2398_ = lean_ctor_get(v___x_2397_, 1);
lean_inc(v_snd_2398_);
lean_dec_ref(v___x_2397_);
v___y_2370_ = v___x_2385_;
v___y_2371_ = v_a_2103_;
v___y_2372_ = v_snd_2398_;
goto v___jp_2369_;
}
else
{
lean_object* v_snd_2399_; 
lean_dec(v_name_x3f_2387_);
lean_dec_ref(v_view_2357_);
v_snd_2399_ = lean_ctor_get(v___x_2386_, 1);
lean_inc(v_snd_2399_);
lean_dec_ref(v___x_2386_);
v___y_2370_ = v___x_2385_;
v___y_2371_ = v_a_2103_;
v___y_2372_ = v_snd_2399_;
goto v___jp_2369_;
}
}
}
case 6:
{
lean_object* v_view_2404_; lean_object* v___x_2405_; lean_object* v_snd_2406_; lean_object* v_name_2407_; lean_object* v_args_2408_; lean_object* v_content_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v_snd_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v_snd_2417_; lean_object* v___x_2418_; size_t v_sz_2419_; size_t v___x_2420_; lean_object* v___x_2421_; lean_object* v_snd_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v_snd_2425_; size_t v_sz_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v_snd_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v_snd_2432_; lean_object* v___x_2433_; lean_object* v_snd_2434_; lean_object* v___x_2435_; 
lean_dec(v_stx_2099_);
v_view_2404_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2404_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2405_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2406_ = lean_ctor_get(v___x_2405_, 1);
lean_inc(v_snd_2406_);
lean_dec_ref(v___x_2405_);
v_name_2407_ = lean_ctor_get(v_view_2404_, 2);
lean_inc(v_name_2407_);
v_args_2408_ = lean_ctor_get(v_view_2404_, 3);
lean_inc_ref(v_args_2408_);
v_content_2409_ = lean_ctor_get(v_view_2404_, 4);
lean_inc_ref(v_content_2409_);
lean_dec_ref(v_view_2404_);
v___x_2410_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2411_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_directiveRun(v_content_2409_);
v___x_2412_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__12(v___x_2411_, v___x_2410_);
v___x_2413_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2412_, v_snd_2406_);
v_snd_2414_ = lean_ctor_get(v___x_2413_, 1);
lean_inc(v_snd_2414_);
lean_dec_ref(v___x_2413_);
v___x_2415_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2407_);
v___x_2416_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2415_, v_snd_2414_);
lean_dec_ref(v___x_2415_);
v_snd_2417_ = lean_ctor_get(v___x_2416_, 1);
lean_inc(v_snd_2417_);
lean_dec_ref(v___x_2416_);
v___x_2418_ = lean_box(0);
v_sz_2419_ = lean_array_size(v_args_2408_);
v___x_2420_ = ((size_t)0ULL);
v___x_2421_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2138_, v_args_2408_, v_sz_2419_, v___x_2420_, v___x_2418_, v_a_2103_, v_snd_2417_);
lean_dec_ref(v_args_2408_);
v_snd_2422_ = lean_ctor_get(v___x_2421_, 1);
lean_inc(v_snd_2422_);
lean_dec_ref(v___x_2421_);
v___x_2423_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2424_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2423_, v_snd_2422_);
v_snd_2425_ = lean_ctor_get(v___x_2424_, 1);
lean_inc(v_snd_2425_);
lean_dec_ref(v___x_2424_);
v_sz_2426_ = lean_array_size(v_content_2409_);
v___x_2427_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2426_, v___x_2420_, v_content_2409_);
v___x_2428_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2427_, v___x_2138_, v_a_2103_, v_snd_2425_);
lean_dec_ref(v___x_2427_);
v_snd_2429_ = lean_ctor_get(v___x_2428_, 1);
lean_inc(v_snd_2429_);
lean_dec_ref(v___x_2428_);
lean_inc(v_a_2103_);
v___x_2430_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_a_2103_, v___x_2410_);
v___x_2431_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2430_, v_snd_2429_);
lean_dec_ref(v___x_2430_);
v_snd_2432_ = lean_ctor_get(v___x_2431_, 1);
lean_inc(v_snd_2432_);
lean_dec_ref(v___x_2431_);
v___x_2433_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2412_, v_snd_2432_);
lean_dec_ref(v___x_2412_);
v_snd_2434_ = lean_ctor_get(v___x_2433_, 1);
lean_inc(v_snd_2434_);
lean_dec_ref(v___x_2433_);
v___x_2435_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2434_);
return v___x_2435_;
}
case 7:
{
lean_object* v_view_2436_; lean_object* v___x_2437_; lean_object* v_snd_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v_snd_2441_; lean_object* v_name_2442_; lean_object* v_args_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v_snd_2446_; lean_object* v___x_2447_; size_t v_sz_2448_; size_t v___x_2449_; lean_object* v___x_2450_; lean_object* v_snd_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v_snd_2454_; lean_object* v___x_2455_; 
lean_dec(v_stx_2099_);
v_view_2436_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2436_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2437_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2438_ = lean_ctor_get(v___x_2437_, 1);
lean_inc(v_snd_2438_);
lean_dec_ref(v___x_2437_);
v___x_2439_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__9));
v___x_2440_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2439_, v_snd_2438_);
v_snd_2441_ = lean_ctor_get(v___x_2440_, 1);
lean_inc(v_snd_2441_);
lean_dec_ref(v___x_2440_);
v_name_2442_ = lean_ctor_get(v_view_2436_, 2);
lean_inc(v_name_2442_);
v_args_2443_ = lean_ctor_get(v_view_2436_, 3);
lean_inc_ref(v_args_2443_);
lean_dec_ref(v_view_2436_);
v___x_2444_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_identString(v_name_2442_);
v___x_2445_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2444_, v_snd_2441_);
lean_dec_ref(v___x_2444_);
v_snd_2446_ = lean_ctor_get(v___x_2445_, 1);
lean_inc(v_snd_2446_);
lean_dec_ref(v___x_2445_);
v___x_2447_ = lean_box(0);
v_sz_2448_ = lean_array_size(v_args_2443_);
v___x_2449_ = ((size_t)0ULL);
v___x_2450_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_2138_, v_args_2443_, v_sz_2448_, v___x_2449_, v___x_2447_, v_a_2103_, v_snd_2446_);
lean_dec_ref(v_args_2443_);
v_snd_2451_ = lean_ctor_get(v___x_2450_, 1);
lean_inc(v_snd_2451_);
lean_dec_ref(v___x_2450_);
v___x_2452_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__10));
v___x_2453_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2452_, v_snd_2451_);
v_snd_2454_ = lean_ctor_get(v___x_2453_, 1);
lean_inc(v_snd_2454_);
lean_dec_ref(v___x_2453_);
v___x_2455_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2454_);
return v___x_2455_;
}
case 8:
{
lean_object* v_view_2456_; lean_object* v___x_2457_; lean_object* v_snd_2458_; lean_object* v_level_2459_; lean_object* v_content_2460_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v_snd_2475_; uint8_t v___x_2476_; 
lean_dec(v_stx_2099_);
v_view_2456_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2456_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2457_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2458_ = lean_ctor_get(v___x_2457_, 1);
lean_inc(v_snd_2458_);
lean_dec_ref(v___x_2457_);
v_level_2459_ = lean_ctor_get(v_view_2456_, 2);
lean_inc(v_level_2459_);
v_content_2460_ = lean_ctor_get(v_view_2456_, 3);
lean_inc_ref(v_content_2460_);
lean_dec_ref(v_view_2456_);
v___x_2470_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__10));
v___x_2471_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__13(v_level_2459_, v___x_2470_);
v___x_2472_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2473_ = lean_string_append(v___x_2471_, v___x_2472_);
v___x_2474_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2473_, v_snd_2458_);
lean_dec_ref(v___x_2473_);
v_snd_2475_ = lean_ctor_get(v___x_2474_, 1);
lean_inc(v_snd_2475_);
lean_dec_ref(v___x_2474_);
v___x_2476_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_content_2460_);
if (v___x_2476_ == 0)
{
v___y_2462_ = v_a_2103_;
v___y_2463_ = v_snd_2475_;
goto v___jp_2461_;
}
else
{
lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v_snd_2479_; 
v___x_2477_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2478_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2477_, v_snd_2475_);
v_snd_2479_ = lean_ctor_get(v___x_2478_, 1);
lean_inc(v_snd_2479_);
lean_dec_ref(v___x_2478_);
v___y_2462_ = v_a_2103_;
v___y_2463_ = v_snd_2479_;
goto v___jp_2461_;
}
v___jp_2461_:
{
size_t v_sz_2464_; size_t v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v_snd_2468_; lean_object* v___x_2469_; 
v_sz_2464_ = lean_array_size(v_content_2460_);
v___x_2465_ = ((size_t)0ULL);
v___x_2466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2464_, v___x_2465_, v_content_2460_);
v___x_2467_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2466_, v___x_2138_, v___y_2462_, v___y_2463_);
lean_dec_ref(v___x_2466_);
v_snd_2468_ = lean_ctor_get(v___x_2467_, 1);
lean_inc(v_snd_2468_);
lean_dec_ref(v___x_2467_);
v___x_2469_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2468_);
return v___x_2469_;
}
}
case 9:
{
lean_object* v_view_2480_; lean_object* v___x_2481_; lean_object* v_snd_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v_snd_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v_snd_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v_snd_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v_snd_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v_snd_2497_; lean_object* v___x_2498_; 
lean_dec(v_stx_2099_);
v_view_2480_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2480_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2481_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2482_ = lean_ctor_get(v___x_2481_, 1);
lean_inc(v_snd_2482_);
lean_dec_ref(v___x_2481_);
v___x_2483_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_linkTargetToString___redArg___closed__1));
v___x_2484_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2483_, v_snd_2482_);
v_snd_2485_ = lean_ctor_get(v___x_2484_, 1);
lean_inc(v_snd_2485_);
lean_dec_ref(v___x_2484_);
v___x_2486_ = l_Lean_Doc_LinkRefView_getName(v_view_2480_);
v___x_2487_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2486_, v_snd_2485_);
lean_dec_ref(v___x_2486_);
v_snd_2488_ = lean_ctor_get(v___x_2487_, 1);
lean_inc(v_snd_2488_);
lean_dec_ref(v___x_2487_);
v___x_2489_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13));
v___x_2490_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2489_, v_snd_2488_);
v_snd_2491_ = lean_ctor_get(v___x_2490_, 1);
lean_inc(v_snd_2491_);
lean_dec_ref(v___x_2490_);
v___x_2492_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2493_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2492_, v_snd_2491_);
v_snd_2494_ = lean_ctor_get(v___x_2493_, 1);
lean_inc(v_snd_2494_);
lean_dec_ref(v___x_2493_);
v___x_2495_ = l_Lean_Doc_LinkRefView_getUrl(v_view_2480_);
lean_dec_ref(v_view_2480_);
v___x_2496_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2495_, v_snd_2494_);
lean_dec_ref(v___x_2495_);
v_snd_2497_ = lean_ctor_get(v___x_2496_, 1);
lean_inc(v_snd_2497_);
lean_dec_ref(v___x_2496_);
v___x_2498_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2497_);
return v___x_2498_;
}
case 10:
{
lean_object* v_view_2499_; lean_object* v___x_2500_; lean_object* v_snd_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v_snd_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v_snd_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v_snd_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v_snd_2513_; lean_object* v_content_2514_; lean_object* v___y_2516_; lean_object* v___y_2517_; uint8_t v___x_2524_; 
lean_dec(v_stx_2099_);
v_view_2499_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2499_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2500_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2501_ = lean_ctor_get(v___x_2500_, 1);
lean_inc(v_snd_2501_);
lean_dec_ref(v___x_2500_);
v___x_2502_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__8));
v___x_2503_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2502_, v_snd_2501_);
v_snd_2504_ = lean_ctor_get(v___x_2503_, 1);
lean_inc(v_snd_2504_);
lean_dec_ref(v___x_2503_);
v___x_2505_ = l_Lean_Doc_FootnoteRefView_getName(v_view_2499_);
v___x_2506_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2505_, v_snd_2504_);
lean_dec_ref(v___x_2505_);
v_snd_2507_ = lean_ctor_get(v___x_2506_, 1);
lean_inc(v_snd_2507_);
lean_dec_ref(v___x_2506_);
v___x_2508_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__13));
v___x_2509_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2508_, v_snd_2507_);
v_snd_2510_ = lean_ctor_get(v___x_2509_, 1);
lean_inc(v_snd_2510_);
lean_dec_ref(v___x_2509_);
v___x_2511_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2512_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2511_, v_snd_2510_);
v_snd_2513_ = lean_ctor_get(v___x_2512_, 1);
lean_inc(v_snd_2513_);
lean_dec_ref(v___x_2512_);
v_content_2514_ = lean_ctor_get(v_view_2499_, 4);
lean_inc_ref(v_content_2514_);
lean_dec_ref(v_view_2499_);
v___x_2524_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_leadingSpace(v_content_2514_);
if (v___x_2524_ == 0)
{
v___y_2516_ = v_a_2103_;
v___y_2517_ = v_snd_2513_;
goto v___jp_2515_;
}
else
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v_snd_2527_; 
v___x_2525_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString___closed__0));
v___x_2526_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2525_, v_snd_2513_);
v_snd_2527_ = lean_ctor_get(v___x_2526_, 1);
lean_inc(v_snd_2527_);
lean_dec_ref(v___x_2526_);
v___y_2516_ = v_a_2103_;
v___y_2517_ = v_snd_2527_;
goto v___jp_2515_;
}
v___jp_2515_:
{
size_t v_sz_2518_; size_t v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v_snd_2522_; lean_object* v___x_2523_; 
v_sz_2518_ = lean_array_size(v_content_2514_);
v___x_2519_ = ((size_t)0ULL);
v___x_2520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__3(v_sz_2518_, v___x_2519_, v_content_2514_);
v___x_2521_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2520_, v___x_2138_, v___y_2516_, v___y_2517_);
lean_dec_ref(v___x_2520_);
v_snd_2522_ = lean_ctor_get(v___x_2521_, 1);
lean_inc(v_snd_2522_);
lean_dec_ref(v___x_2521_);
v___x_2523_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2522_);
return v___x_2523_;
}
}
default: 
{
lean_object* v_view_2528_; lean_object* v___x_2529_; lean_object* v_snd_2530_; lean_object* v___y_2532_; lean_object* v___x_2545_; 
v_view_2528_ = lean_ctor_get(v_val_2284_, 0);
lean_inc_ref(v_view_2528_);
lean_dec_ref_known(v_val_2284_, 1);
v___x_2529_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock(v_a_2103_, v_a_2104_);
v_snd_2530_ = lean_ctor_get(v___x_2529_, 1);
lean_inc(v_snd_2530_);
lean_dec_ref(v___x_2529_);
v___x_2545_ = l_Lean_Syntax_getSubstring_x3f(v_stx_2099_, v___x_2138_, v___x_2138_);
lean_dec(v_stx_2099_);
if (lean_obj_tag(v___x_2545_) == 0)
{
lean_object* v_contents_2546_; lean_object* v___x_2547_; 
v_contents_2546_ = lean_ctor_get(v_view_2528_, 2);
lean_inc(v_contents_2546_);
lean_dec_ref(v_view_2528_);
v___x_2547_ = l_Lean_Syntax_reprint(v_contents_2546_);
if (lean_obj_tag(v___x_2547_) == 0)
{
lean_object* v___x_2548_; 
v___x_2548_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___y_2532_ = v___x_2548_;
goto v___jp_2531_;
}
else
{
lean_object* v_val_2549_; 
v_val_2549_ = lean_ctor_get(v___x_2547_, 0);
lean_inc(v_val_2549_);
lean_dec_ref_known(v___x_2547_, 1);
v___y_2532_ = v_val_2549_;
goto v___jp_2531_;
}
}
else
{
lean_object* v_val_2550_; lean_object* v_str_2551_; lean_object* v_startPos_2552_; lean_object* v_stopPos_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v_snd_2557_; lean_object* v___x_2558_; 
lean_dec_ref(v_view_2528_);
v_val_2550_ = lean_ctor_get(v___x_2545_, 0);
lean_inc(v_val_2550_);
lean_dec_ref_known(v___x_2545_, 1);
v_str_2551_ = lean_ctor_get(v_val_2550_, 0);
lean_inc_ref(v_str_2551_);
v_startPos_2552_ = lean_ctor_get(v_val_2550_, 1);
lean_inc(v_startPos_2552_);
v_stopPos_2553_ = lean_ctor_get(v_val_2550_, 2);
lean_inc(v_stopPos_2553_);
lean_dec(v_val_2550_);
v___x_2554_ = lean_string_utf8_extract(v_str_2551_, v_startPos_2552_, v_stopPos_2553_);
lean_dec(v_stopPos_2553_);
lean_dec(v_startPos_2552_);
lean_dec_ref(v_str_2551_);
lean_inc(v_a_2103_);
v___x_2555_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(v_a_2103_, v___x_2554_);
v___x_2556_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2555_, v_snd_2530_);
lean_dec_ref(v___x_2555_);
v_snd_2557_ = lean_ctor_get(v___x_2556_, 1);
lean_inc(v_snd_2557_);
lean_dec_ref(v___x_2556_);
v___x_2558_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2557_);
return v___x_2558_;
}
v___jp_2531_:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v_snd_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v___x_2533_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__14));
v___x_2534_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2533_, v_snd_2530_);
v_snd_2535_ = lean_ctor_get(v___x_2534_, 1);
lean_inc(v_snd_2535_);
lean_dec_ref(v___x_2534_);
lean_inc(v_a_2103_);
v___x_2536_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_reindented(v_a_2103_, v___y_2532_);
v___x_2537_ = lean_string_utf8_byte_size(v___x_2536_);
v___x_2538_ = lean_unsigned_to_nat(0u);
v___x_2539_ = lean_nat_dec_eq(v___x_2537_, v___x_2538_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v_snd_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v_snd_2544_; 
v___x_2540_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2536_, v_snd_2535_);
lean_dec_ref(v___x_2536_);
v_snd_2541_ = lean_ctor_get(v___x_2540_, 1);
lean_inc(v_snd_2541_);
lean_dec_ref(v___x_2540_);
v___x_2542_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2543_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2542_, v_snd_2541_);
v_snd_2544_ = lean_ctor_get(v___x_2543_, 1);
lean_inc(v_snd_2544_);
lean_dec_ref(v___x_2543_);
v___y_2106_ = v_snd_2544_;
goto v___jp_2105_;
}
else
{
lean_dec_ref(v___x_2536_);
v___y_2106_ = v_snd_2535_;
goto v___jp_2105_;
}
}
}
}
}
else
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
lean_dec(v___x_2283_);
v___x_2559_ = lean_box(0);
v___x_2560_ = l_Lean_Syntax_formatStx(v_stx_2099_, v___x_2559_, v___x_2138_);
v___x_2561_ = l_Std_Format_defWidth;
v___x_2562_ = lean_unsigned_to_nat(0u);
v___x_2563_ = l_Std_Format_pretty(v___x_2560_, v___x_2561_, v___x_2562_, v___x_2562_);
v___x_2564_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2563_, v_a_2104_);
lean_dec_ref(v___x_2563_);
return v___x_2564_;
}
}
}
}
}
}
else
{
lean_object* v___x_2565_; uint8_t v___x_2566_; lean_object* v___x_2567_; 
lean_dec(v_next_x3f_2100_);
v___x_2565_ = l_Lean_Syntax_getArgs(v_stx_2099_);
lean_dec(v_stx_2099_);
v___x_2566_ = 0;
v___x_2567_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v___x_2565_, v___x_2566_, v_a_2103_, v_a_2104_);
lean_dec_ref(v___x_2565_);
return v___x_2567_;
}
v___jp_2105_:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v_snd_2112_; lean_object* v___x_2113_; 
v___x_2107_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
lean_inc(v_a_2103_);
v___x_2108_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock_spec__0(v_a_2103_, v___x_2107_);
v___x_2109_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__2));
v___x_2110_ = lean_string_append(v___x_2108_, v___x_2109_);
v___x_2111_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2110_, v___y_2106_);
lean_dec_ref(v___x_2110_);
v_snd_2112_ = lean_ctor_get(v___x_2111_, 1);
lean_inc(v_snd_2112_);
lean_dec_ref(v___x_2111_);
v___x_2113_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2112_);
return v___x_2113_;
}
v___jp_2114_:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v_snd_2129_; lean_object* v___x_2130_; lean_object* v_snd_2131_; lean_object* v___x_2132_; 
v___x_2120_ = lean_unsigned_to_nat(0u);
v___x_2121_ = lean_string_utf8_byte_size(v___y_2119_);
lean_inc_ref(v___y_2119_);
v___x_2122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2122_, 0, v___y_2119_);
lean_ctor_set(v___x_2122_, 1, v___x_2120_);
lean_ctor_set(v___x_2122_, 2, v___x_2121_);
v___x_2123_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0);
v___x_2124_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1));
v___x_2125_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_2118_, v___y_2119_, v___x_2122_, v___x_2121_, v___x_2123_, v___x_2124_);
lean_dec_ref_known(v___x_2122_, 3);
lean_dec_ref(v___y_2119_);
v___x_2126_ = lean_array_to_list(v___x_2125_);
v___x_2127_ = l_String_intercalate(v___y_2115_, v___x_2126_);
v___x_2128_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2127_, v___y_2117_);
lean_dec_ref(v___x_2127_);
v_snd_2129_ = lean_ctor_get(v___x_2128_, 1);
lean_inc(v_snd_2129_);
lean_dec_ref(v___x_2128_);
v___x_2130_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___y_2116_, v_snd_2129_);
lean_dec_ref(v___y_2116_);
v_snd_2131_ = lean_ctor_get(v___x_2130_, 1);
lean_inc(v_snd_2131_);
lean_dec_ref(v___x_2130_);
v___x_2132_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_endBlock___redArg(v_snd_2131_);
return v___x_2132_;
}
v___jp_2133_:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = lean_box(0);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2134_);
lean_ctor_set(v___x_2135_, 1, v_a_2104_);
return v___x_2135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(uint8_t v___x_2568_, lean_object* v_as_2569_, size_t v_sz_2570_, size_t v_i_2571_, lean_object* v_b_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_){
_start:
{
uint8_t v___x_2575_; 
v___x_2575_ = lean_usize_dec_lt(v_i_2571_, v_sz_2570_);
if (v___x_2575_ == 0)
{
lean_object* v___x_2576_; 
v___x_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2576_, 0, v_b_2572_);
lean_ctor_set(v___x_2576_, 1, v___y_2574_);
return v___x_2576_;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v_snd_2579_; lean_object* v_a_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v_snd_2583_; lean_object* v___x_2584_; size_t v___x_2585_; size_t v___x_2586_; 
v___x_2577_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_textString_needsEscape___closed__12));
v___x_2578_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_out___redArg(v___x_2577_, v___y_2574_);
v_snd_2579_ = lean_ctor_get(v___x_2578_, 1);
lean_inc(v_snd_2579_);
lean_dec_ref(v___x_2578_);
v_a_2580_ = lean_array_uget_borrowed(v_as_2569_, v_i_2571_);
v___x_2581_ = lean_box(0);
lean_inc(v_a_2580_);
v___x_2582_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_a_2580_, v___x_2581_, v___x_2568_, v___x_2568_, v___y_2573_, v_snd_2579_);
v_snd_2583_ = lean_ctor_get(v___x_2582_, 1);
lean_inc(v_snd_2583_);
lean_dec_ref(v___x_2582_);
v___x_2584_ = lean_box(0);
v___x_2585_ = ((size_t)1ULL);
v___x_2586_ = lean_usize_add(v_i_2571_, v___x_2585_);
v_i_2571_ = v___x_2586_;
v_b_2572_ = v___x_2584_;
v___y_2574_ = v_snd_2583_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4___boxed(lean_object* v___x_2588_, lean_object* v_as_2589_, lean_object* v_sz_2590_, lean_object* v_i_2591_, lean_object* v_b_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_){
_start:
{
uint8_t v___x_62099__boxed_2595_; size_t v_sz_boxed_2596_; size_t v_i_boxed_2597_; lean_object* v_res_2598_; 
v___x_62099__boxed_2595_ = lean_unbox(v___x_2588_);
v_sz_boxed_2596_ = lean_unbox_usize(v_sz_2590_);
lean_dec(v_sz_2590_);
v_i_boxed_2597_ = lean_unbox_usize(v_i_2591_);
lean_dec(v_i_2591_);
v_res_2598_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__4(v___x_62099__boxed_2595_, v_as_2589_, v_sz_boxed_2596_, v_i_boxed_2597_, v_b_2592_, v___y_2593_, v___y_2594_);
lean_dec(v___y_2593_);
lean_dec_ref(v_as_2589_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq___boxed(lean_object* v_stxs_2599_, lean_object* v_lineStart_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_){
_start:
{
uint8_t v_lineStart_boxed_2603_; lean_object* v_res_2604_; 
v_lineStart_boxed_2603_ = lean_unbox(v_lineStart_2600_);
v_res_2604_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq(v_stxs_2599_, v_lineStart_boxed_2603_, v_a_2601_, v_a_2602_);
lean_dec(v_a_2601_);
lean_dec_ref(v_stxs_2599_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7___boxed(lean_object* v___y_2605_, lean_object* v___x_2606_, lean_object* v_as_2607_, lean_object* v_sz_2608_, lean_object* v_i_2609_, lean_object* v_b_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_){
_start:
{
uint8_t v___x_62136__boxed_2613_; size_t v_sz_boxed_2614_; size_t v_i_boxed_2615_; lean_object* v_res_2616_; 
v___x_62136__boxed_2613_ = lean_unbox(v___x_2606_);
v_sz_boxed_2614_ = lean_unbox_usize(v_sz_2608_);
lean_dec(v_sz_2608_);
v_i_boxed_2615_ = lean_unbox_usize(v_i_2609_);
lean_dec(v_i_2609_);
v_res_2616_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__7(v___y_2605_, v___x_62136__boxed_2613_, v_as_2607_, v_sz_boxed_2614_, v_i_boxed_2615_, v_b_2610_, v___y_2611_, v___y_2612_);
lean_dec(v___y_2611_);
lean_dec_ref(v_as_2607_);
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike___boxed(lean_object* v_char_2617_, lean_object* v_inls_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_){
_start:
{
uint32_t v_char_boxed_2621_; lean_object* v_res_2622_; 
v_char_boxed_2621_ = lean_unbox_uint32(v_char_2617_);
lean_dec(v_char_2617_);
v_res_2622_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_emphLike(v_char_boxed_2621_, v_inls_2618_, v_a_2619_, v_a_2620_);
lean_dec(v_a_2619_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8___boxed(lean_object* v___x_2623_, lean_object* v_alternate_2624_, lean_object* v_as_2625_, lean_object* v_sz_2626_, lean_object* v_i_2627_, lean_object* v_b_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
uint8_t v___x_62193__boxed_2631_; uint8_t v_alternate_boxed_2632_; size_t v_sz_boxed_2633_; size_t v_i_boxed_2634_; lean_object* v_res_2635_; 
v___x_62193__boxed_2631_ = lean_unbox(v___x_2623_);
v_alternate_boxed_2632_ = lean_unbox(v_alternate_2624_);
v_sz_boxed_2633_ = lean_unbox_usize(v_sz_2626_);
lean_dec(v_sz_2626_);
v_i_boxed_2634_ = lean_unbox_usize(v_i_2627_);
lean_dec(v_i_2627_);
v_res_2635_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__8(v___x_62193__boxed_2631_, v_alternate_boxed_2632_, v_as_2625_, v_sz_boxed_2633_, v_i_boxed_2634_, v_b_2628_, v___y_2629_, v___y_2630_);
lean_dec(v___y_2629_);
lean_dec_ref(v_as_2625_);
return v_res_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9___boxed(lean_object* v___x_2636_, lean_object* v_as_2637_, lean_object* v_sz_2638_, lean_object* v_i_2639_, lean_object* v_b_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
uint8_t v___x_62227__boxed_2643_; size_t v_sz_boxed_2644_; size_t v_i_boxed_2645_; lean_object* v_res_2646_; 
v___x_62227__boxed_2643_ = lean_unbox(v___x_2636_);
v_sz_boxed_2644_ = lean_unbox_usize(v_sz_2638_);
lean_dec(v_sz_2638_);
v_i_boxed_2645_ = lean_unbox_usize(v_i_2639_);
lean_dec(v_i_2639_);
v_res_2646_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__9(v___x_62227__boxed_2643_, v_as_2637_, v_sz_boxed_2644_, v_i_boxed_2645_, v_b_2640_, v___y_2641_, v___y_2642_);
lean_dec(v___y_2641_);
lean_dec_ref(v_as_2637_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg___boxed(lean_object* v_upperBound_2647_, lean_object* v___y_2648_, lean_object* v_a_2649_, lean_object* v_b_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_){
_start:
{
lean_object* v_res_2653_; 
v_res_2653_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v_upperBound_2647_, v___y_2648_, v_a_2649_, v_b_2650_, v___y_2651_, v___y_2652_);
lean_dec(v___y_2651_);
lean_dec_ref(v___y_2648_);
lean_dec(v_upperBound_2647_);
return v_res_2653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___boxed(lean_object* v_stx_2654_, lean_object* v_next_x3f_2655_, lean_object* v_atLineStart_2656_, lean_object* v_alternate_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
uint8_t v_atLineStart_boxed_2660_; uint8_t v_alternate_boxed_2661_; lean_object* v_res_2662_; 
v_atLineStart_boxed_2660_ = lean_unbox(v_atLineStart_2656_);
v_alternate_boxed_2661_ = lean_unbox(v_alternate_2657_);
v_res_2662_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_stx_2654_, v_next_x3f_2655_, v_atLineStart_boxed_2660_, v_alternate_boxed_2661_, v_a_2658_, v_a_2659_);
lean_dec(v_a_2658_);
return v_res_2662_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10(lean_object* v_s_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_obj_once(&l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0, &l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0_once, _init_l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__0);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10___boxed(lean_object* v_s_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = l_String_Slice_splitToSubslice___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__10(v_s_2665_);
lean_dec_ref(v_s_2665_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0(lean_object* v_upperBound_2667_, lean_object* v___y_2668_, lean_object* v_inst_2669_, lean_object* v_R_2670_, lean_object* v_a_2671_, lean_object* v_b_2672_, lean_object* v_c_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
lean_object* v___x_2676_; 
v___x_2676_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___redArg(v_upperBound_2667_, v___y_2668_, v_a_2671_, v_b_2672_, v___y_2674_, v___y_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0___boxed(lean_object* v_upperBound_2677_, lean_object* v___y_2678_, lean_object* v_inst_2679_, lean_object* v_R_2680_, lean_object* v_a_2681_, lean_object* v_b_2682_, lean_object* v_c_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_seq_spec__0(v_upperBound_2677_, v___y_2678_, v_inst_2679_, v_R_2680_, v_a_2681_, v_b_2682_, v_c_2683_, v___y_2684_, v___y_2685_);
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2678_);
lean_dec(v_upperBound_2677_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11(lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___x_2689_, lean_object* v___x_2690_, lean_object* v_inst_2691_, lean_object* v_R_2692_, lean_object* v_a_2693_, lean_object* v_b_2694_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___redArg(v___y_2687_, v___y_2688_, v___x_2689_, v___x_2690_, v_a_2693_, v_b_2694_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11___boxed(lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___x_2698_, lean_object* v___x_2699_, lean_object* v_inst_2700_, lean_object* v_R_2701_, lean_object* v_a_2702_, lean_object* v_b_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27_spec__11(v___y_2696_, v___y_2697_, v___x_2698_, v___x_2699_, v_inst_2700_, v_R_2701_, v_a_2702_, v_b_2703_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(lean_object* v_s_2705_, lean_object* v_pos_2706_){
_start:
{
lean_object* v_str_2707_; lean_object* v_startInclusive_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v_decide_2712_; 
v_str_2707_ = lean_ctor_get(v_s_2705_, 0);
v_startInclusive_2708_ = lean_ctor_get(v_s_2705_, 1);
v___x_2709_ = lean_nat_add(v_startInclusive_2708_, v_pos_2706_);
v___x_2710_ = lean_nat_sub(v___x_2709_, v_startInclusive_2708_);
v___x_2711_ = lean_unsigned_to_nat(0u);
v_decide_2712_ = lean_nat_dec_eq(v___x_2710_, v___x_2711_);
if (v_decide_2712_ == 0)
{
uint32_t v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; uint32_t v___x_2719_; uint8_t v___x_2720_; 
v___x_2713_ = 10;
lean_inc(v_startInclusive_2708_);
lean_inc_ref(v_str_2707_);
v___x_2714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2714_, 0, v_str_2707_);
lean_ctor_set(v___x_2714_, 1, v_startInclusive_2708_);
lean_ctor_set(v___x_2714_, 2, v___x_2709_);
v___x_2715_ = lean_unsigned_to_nat(1u);
v___x_2716_ = lean_nat_sub(v___x_2710_, v___x_2715_);
lean_dec(v___x_2710_);
v___x_2717_ = l_String_Slice_posLE(v___x_2714_, v___x_2716_);
lean_dec_ref_known(v___x_2714_, 3);
v___x_2718_ = lean_nat_add(v_startInclusive_2708_, v___x_2717_);
v___x_2719_ = lean_string_utf8_get_fast(v_str_2707_, v___x_2718_);
lean_dec(v___x_2718_);
v___x_2720_ = lean_uint32_dec_eq(v___x_2719_, v___x_2713_);
if (v___x_2720_ == 0)
{
lean_dec(v___x_2717_);
return v_pos_2706_;
}
else
{
lean_object* v___x_2721_; uint8_t v___x_2722_; 
v___x_2721_ = lean_nat_add(v___x_2717_, v___x_2715_);
v___x_2722_ = lean_nat_dec_le(v___x_2721_, v_pos_2706_);
lean_dec(v___x_2721_);
if (v___x_2722_ == 0)
{
lean_dec(v___x_2717_);
return v_pos_2706_;
}
else
{
lean_dec(v_pos_2706_);
v_pos_2706_ = v___x_2717_;
goto _start;
}
}
}
else
{
lean_dec(v___x_2710_);
lean_dec(v___x_2709_);
return v_pos_2706_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0___boxed(lean_object* v_s_2724_, lean_object* v_pos_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(v_s_2724_, v_pos_2725_);
lean_dec_ref(v_s_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(lean_object* v_s_2727_){
_start:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; uint8_t v___x_2730_; 
v___x_2728_ = lean_string_utf8_byte_size(v_s_2727_);
v___x_2729_ = lean_unsigned_to_nat(1u);
v___x_2730_ = lean_nat_dec_le(v___x_2729_, v___x_2728_);
if (v___x_2730_ == 0)
{
return v_s_2727_;
}
else
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; uint8_t v___x_2734_; 
v___x_2731_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__0));
v___x_2732_ = lean_unsigned_to_nat(0u);
v___x_2733_ = lean_nat_sub(v___x_2728_, v___x_2729_);
v___x_2734_ = lean_string_memcmp(v_s_2727_, v___x_2731_, v___x_2733_, v___x_2732_, v___x_2729_);
lean_dec(v___x_2733_);
if (v___x_2734_ == 0)
{
return v_s_2727_;
}
else
{
uint32_t v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2735_ = 10;
lean_inc_ref(v_s_2727_);
v___x_2736_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2736_, 0, v_s_2727_);
lean_ctor_set(v___x_2736_, 1, v___x_2732_);
lean_ctor_set(v___x_2736_, 2, v___x_2728_);
v___x_2737_ = l_String_Slice_Pos_revSkipWhile___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline_spec__0(v___x_2736_, v___x_2728_);
lean_dec_ref_known(v___x_2736_, 3);
v___x_2738_ = lean_string_utf8_extract_fast(v_s_2727_, v___x_2732_, v___x_2737_);
lean_dec(v___x_2737_);
lean_dec_ref(v_s_2727_);
v___x_2739_ = lean_string_push(v___x_2738_, v___x_2735_);
return v___x_2739_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(lean_object* v_stx_2740_, uint8_t v_alternate_2741_){
_start:
{
lean_object* v___x_2742_; uint8_t v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v_snd_2747_; 
v___x_2742_ = lean_box(0);
v___x_2743_ = 0;
v___x_2744_ = lean_unsigned_to_nat(0u);
v___x_2745_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2746_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27(v_stx_2740_, v___x_2742_, v___x_2743_, v_alternate_2741_, v___x_2744_, v___x_2745_);
v_snd_2747_ = lean_ctor_get(v___x_2746_, 1);
lean_inc(v_snd_2747_);
lean_dec_ref(v___x_2746_);
return v_snd_2747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString___boxed(lean_object* v_stx_2748_, lean_object* v_alternate_2749_){
_start:
{
uint8_t v_alternate_boxed_2750_; lean_object* v_res_2751_; 
v_alternate_boxed_2750_ = lean_unbox(v_alternate_2749_);
v_res_2751_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_stx_2748_, v_alternate_boxed_2750_);
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString(lean_object* v_stx_2752_, uint8_t v_alternate_2753_){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_stx_2752_, v_alternate_2753_);
v___x_2755_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoSyntaxToString___boxed(lean_object* v_stx_2756_, lean_object* v_alternate_2757_){
_start:
{
uint8_t v_alternate_boxed_2758_; lean_object* v_res_2759_; 
v_alternate_boxed_2758_ = lean_unbox(v_alternate_2757_);
v_res_2759_ = l_Lean_Doc_Parser_versoSyntaxToString(v_stx_2756_, v_alternate_boxed_2758_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___lam__0(lean_object* v_b_2760_, lean_object* v___y_2761_){
_start:
{
uint8_t v___x_2762_; 
lean_inc(v_b_2760_);
v___x_2762_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_blankParagraph(v_b_2760_);
if (v___x_2762_ == 0)
{
lean_object* v___x_2763_; uint8_t v___y_2765_; 
lean_inc(v_b_2760_);
v___x_2763_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_markerFor(v___y_2761_, v_b_2760_);
lean_dec(v___y_2761_);
if (lean_obj_tag(v___x_2763_) == 0)
{
v___y_2765_ = v___x_2762_;
goto v___jp_2764_;
}
else
{
lean_object* v_val_2768_; uint8_t v_alternate_2769_; 
v_val_2768_ = lean_ctor_get(v___x_2763_, 0);
v_alternate_2769_ = lean_ctor_get_uint8(v_val_2768_, 1);
v___y_2765_ = v_alternate_2769_;
goto v___jp_2764_;
}
v___jp_2764_:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2766_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_separatedToString(v_b_2760_, v___y_2765_);
v___x_2767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
lean_ctor_set(v___x_2767_, 1, v___x_2763_);
return v___x_2767_;
}
}
else
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
lean_dec(v_b_2760_);
v___x_2770_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
lean_ctor_set(v___x_2771_, 1, v___y_2761_);
return v___x_2771_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(lean_object* v_n_2772_, lean_object* v_f_2773_, lean_object* v_xs_2774_, lean_object* v_k_2775_, lean_object* v_acc_2776_, lean_object* v___y_2777_){
_start:
{
uint8_t v___x_2778_; 
v___x_2778_ = lean_nat_dec_lt(v_k_2775_, v_n_2772_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2779_; 
lean_dec(v_k_2775_);
lean_dec_ref(v_f_2773_);
v___x_2779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2779_, 0, v_acc_2776_);
lean_ctor_set(v___x_2779_, 1, v___y_2777_);
return v___x_2779_;
}
else
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v_fst_2782_; lean_object* v_snd_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v___x_2780_ = lean_array_fget_borrowed(v_xs_2774_, v_k_2775_);
lean_inc_ref(v_f_2773_);
lean_inc(v___x_2780_);
v___x_2781_ = lean_apply_2(v_f_2773_, v___x_2780_, v___y_2777_);
v_fst_2782_ = lean_ctor_get(v___x_2781_, 0);
lean_inc(v_fst_2782_);
v_snd_2783_ = lean_ctor_get(v___x_2781_, 1);
lean_inc(v_snd_2783_);
lean_dec_ref(v___x_2781_);
v___x_2784_ = lean_unsigned_to_nat(1u);
v___x_2785_ = lean_nat_add(v_k_2775_, v___x_2784_);
lean_dec(v_k_2775_);
v___x_2786_ = lean_array_push(v_acc_2776_, v_fst_2782_);
v_k_2775_ = v___x_2785_;
v_acc_2776_ = v___x_2786_;
v___y_2777_ = v_snd_2783_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg___boxed(lean_object* v_n_2788_, lean_object* v_f_2789_, lean_object* v_xs_2790_, lean_object* v_k_2791_, lean_object* v_acc_2792_, lean_object* v___y_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v_n_2788_, v_f_2789_, v_xs_2790_, v_k_2791_, v_acc_2792_, v___y_2793_);
lean_dec_ref(v_xs_2790_);
lean_dec(v_n_2788_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(lean_object* v_blocks_2796_){
_start:
{
lean_object* v___f_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v_fst_2803_; 
v___f_2797_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___closed__0));
v___x_2798_ = lean_array_get_size(v_blocks_2796_);
v___x_2799_ = lean_unsigned_to_nat(0u);
v___x_2800_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoSyntaxToString_x27___closed__1));
v___x_2801_ = lean_box(0);
v___x_2802_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v___x_2798_, v___f_2797_, v_blocks_2796_, v___x_2799_, v___x_2800_, v___x_2801_);
v_fst_2803_ = lean_ctor_get(v___x_2802_, 0);
lean_inc(v_fst_2803_);
lean_dec_ref(v___x_2802_);
return v_fst_2803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString___boxed(lean_object* v_blocks_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2804_);
lean_dec_ref(v_blocks_2804_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0(lean_object* v_00_u03b1_2806_, lean_object* v_00_u03b2_2807_, lean_object* v_n_2808_, lean_object* v_f_2809_, lean_object* v_xs_2810_, lean_object* v_k_2811_, lean_object* v_h_2812_, lean_object* v_acc_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v___x_2815_; 
v___x_2815_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___redArg(v_n_2808_, v_f_2809_, v_xs_2810_, v_k_2811_, v_acc_2813_, v___y_2814_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0___boxed(lean_object* v_00_u03b1_2816_, lean_object* v_00_u03b2_2817_, lean_object* v_n_2818_, lean_object* v_f_2819_, lean_object* v_xs_2820_, lean_object* v_k_2821_, lean_object* v_h_2822_, lean_object* v_acc_2823_, lean_object* v___y_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString_spec__0(v_00_u03b1_2816_, v_00_u03b2_2817_, v_n_2818_, v_f_2819_, v_xs_2820_, v_k_2821_, v_h_2822_, v_acc_2823_, v___y_2824_);
lean_dec_ref(v_xs_2820_);
lean_dec(v_n_2818_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(lean_object* v_as_2826_, size_t v_i_2827_, size_t v_stop_2828_, lean_object* v_b_2829_){
_start:
{
uint8_t v___x_2830_; 
v___x_2830_ = lean_usize_dec_eq(v_i_2827_, v_stop_2828_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v___x_2832_; size_t v___x_2833_; size_t v___x_2834_; 
v___x_2831_ = lean_array_uget_borrowed(v_as_2826_, v_i_2827_);
v___x_2832_ = lean_string_append(v_b_2829_, v___x_2831_);
v___x_2833_ = ((size_t)1ULL);
v___x_2834_ = lean_usize_add(v_i_2827_, v___x_2833_);
v_i_2827_ = v___x_2834_;
v_b_2829_ = v___x_2832_;
goto _start;
}
else
{
return v_b_2829_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0___boxed(lean_object* v_as_2836_, lean_object* v_i_2837_, lean_object* v_stop_2838_, lean_object* v_b_2839_){
_start:
{
size_t v_i_boxed_2840_; size_t v_stop_boxed_2841_; lean_object* v_res_2842_; 
v_i_boxed_2840_ = lean_unbox_usize(v_i_2837_);
lean_dec(v_i_2837_);
v_stop_boxed_2841_ = lean_unbox_usize(v_stop_2838_);
lean_dec(v_stop_2838_);
v_res_2842_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(v_as_2836_, v_i_boxed_2840_, v_stop_boxed_2841_, v_b_2839_);
lean_dec_ref(v_as_2836_);
return v_res_2842_;
}
}
static lean_object* _init_l_Lean_Doc_Parser_versoDocumentToString___closed__0(void){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2844_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2843_);
return v___x_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString(lean_object* v_blocks_2845_){
_start:
{
lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; uint8_t v___x_2850_; 
v___x_2846_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_startBlock___closed__1));
v___x_2847_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2845_);
v___x_2848_ = lean_unsigned_to_nat(0u);
v___x_2849_ = lean_array_get_size(v___x_2847_);
v___x_2850_ = lean_nat_dec_lt(v___x_2848_, v___x_2849_);
if (v___x_2850_ == 0)
{
lean_object* v___x_2851_; 
lean_dec_ref(v___x_2847_);
v___x_2851_ = lean_obj_once(&l_Lean_Doc_Parser_versoDocumentToString___closed__0, &l_Lean_Doc_Parser_versoDocumentToString___closed__0_once, _init_l_Lean_Doc_Parser_versoDocumentToString___closed__0);
return v___x_2851_;
}
else
{
size_t v___x_2852_; size_t v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; 
v___x_2852_ = ((size_t)0ULL);
v___x_2853_ = lean_usize_of_nat(v___x_2849_);
v___x_2854_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Doc_Parser_versoDocumentToString_spec__0(v___x_2847_, v___x_2852_, v___x_2853_, v___x_2846_);
lean_dec_ref(v___x_2847_);
v___x_2855_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2854_);
return v___x_2855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_versoDocumentToString___boxed(lean_object* v_blocks_2856_){
_start:
{
lean_object* v_res_2857_; 
v_res_2857_ = l_Lean_Doc_Parser_versoDocumentToString(v_blocks_2856_);
lean_dec_ref(v_blocks_2856_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(lean_object* v___y_2858_){
_start:
{
lean_object* v___x_2860_; lean_object* v_stxTrav_2861_; lean_object* v_cur_2862_; lean_object* v___x_2863_; 
v___x_2860_ = lean_st_ref_get(v___y_2858_);
v_stxTrav_2861_ = lean_ctor_get(v___x_2860_, 0);
lean_inc_ref(v_stxTrav_2861_);
lean_dec(v___x_2860_);
v_cur_2862_ = lean_ctor_get(v_stxTrav_2861_, 0);
lean_inc(v_cur_2862_);
lean_dec_ref(v_stxTrav_2861_);
v___x_2863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2863_, 0, v_cur_2862_);
return v___x_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg___boxed(lean_object* v___y_2864_, lean_object* v___y_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2864_);
lean_dec(v___y_2864_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_){
_start:
{
lean_object* v___x_2872_; 
v___x_2872_ = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2868_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___boxed(lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v_res_2878_; 
v_res_2878_ = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0(v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(lean_object* v___y_2879_){
_start:
{
lean_object* v___x_2881_; lean_object* v_stxTrav_2882_; lean_object* v_leadWord_2883_; uint8_t v_leadWordIdent_2884_; uint8_t v_isUngrouped_2885_; uint8_t v_mustBeGrouped_2886_; lean_object* v_stack_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2898_; 
v___x_2881_ = lean_st_ref_take(v___y_2879_);
v_stxTrav_2882_ = lean_ctor_get(v___x_2881_, 0);
v_leadWord_2883_ = lean_ctor_get(v___x_2881_, 1);
v_leadWordIdent_2884_ = lean_ctor_get_uint8(v___x_2881_, sizeof(void*)*3);
v_isUngrouped_2885_ = lean_ctor_get_uint8(v___x_2881_, sizeof(void*)*3 + 1);
v_mustBeGrouped_2886_ = lean_ctor_get_uint8(v___x_2881_, sizeof(void*)*3 + 2);
v_stack_2887_ = lean_ctor_get(v___x_2881_, 2);
v_isSharedCheck_2898_ = !lean_is_exclusive(v___x_2881_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2889_ = v___x_2881_;
v_isShared_2890_ = v_isSharedCheck_2898_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_stack_2887_);
lean_inc(v_leadWord_2883_);
lean_inc(v_stxTrav_2882_);
lean_dec(v___x_2881_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2898_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2894_; 
v___x_2891_ = lean_box(0);
v___x_2892_ = l_Lean_Syntax_Traverser_left(v_stxTrav_2882_);
if (v_isShared_2890_ == 0)
{
lean_ctor_set(v___x_2889_, 0, v___x_2892_);
v___x_2894_ = v___x_2889_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___x_2892_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v_leadWord_2883_);
lean_ctor_set(v_reuseFailAlloc_2897_, 2, v_stack_2887_);
lean_ctor_set_uint8(v_reuseFailAlloc_2897_, sizeof(void*)*3, v_leadWordIdent_2884_);
lean_ctor_set_uint8(v_reuseFailAlloc_2897_, sizeof(void*)*3 + 1, v_isUngrouped_2885_);
lean_ctor_set_uint8(v_reuseFailAlloc_2897_, sizeof(void*)*3 + 2, v_mustBeGrouped_2886_);
v___x_2894_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
v___x_2895_ = lean_st_ref_put(v___y_2879_, v___x_2894_);
v___x_2896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2896_, 0, v___x_2891_);
return v___x_2896_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg___boxed(lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2899_);
lean_dec(v___y_2899_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2903_);
return v___x_2907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___boxed(lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v_res_2913_; 
v_res_2913_ = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1(v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(lean_object* v_upperBound_2914_, lean_object* v___x_2915_, lean_object* v_rendered_2916_, lean_object* v_a_2917_, lean_object* v_b_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
uint8_t v___x_2924_; 
v___x_2924_ = lean_nat_dec_lt(v_a_2917_, v_upperBound_2914_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; 
lean_dec(v_a_2917_);
v___x_2925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2925_, 0, v_b_2918_);
return v___x_2925_;
}
else
{
lean_object* v___x_2926_; lean_object* v___y_2928_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; uint8_t v___x_2939_; 
v___x_2926_ = lean_box(0);
v___x_2934_ = lean_unsigned_to_nat(0u);
v___x_2935_ = lean_unsigned_to_nat(1u);
v___x_2936_ = lean_nat_sub(v___x_2915_, v___x_2935_);
v___x_2937_ = lean_nat_sub(v___x_2936_, v_a_2917_);
lean_dec(v___x_2936_);
v___x_2938_ = lean_array_fget_borrowed(v_rendered_2916_, v___x_2937_);
lean_dec(v___x_2937_);
v___x_2939_ = lean_nat_dec_eq(v_a_2917_, v___x_2934_);
if (v___x_2939_ == 0)
{
lean_object* v___x_2940_; 
lean_inc(v___x_2938_);
v___x_2940_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2938_);
v___y_2928_ = v___x_2940_;
goto v___jp_2927_;
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
lean_inc(v___x_2938_);
v___x_2941_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_oneTrailingNewline(v___x_2938_);
v___x_2942_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
v___y_2928_ = v___x_2942_;
goto v___jp_2927_;
}
v___jp_2927_:
{
lean_object* v___x_2929_; 
v___x_2929_ = l_Lean_PrettyPrinter_Formatter_push___redArg(v___y_2928_, v___y_2920_);
if (lean_obj_tag(v___x_2929_) == 0)
{
lean_object* v___x_2930_; 
lean_dec_ref_known(v___x_2929_, 1);
v___x_2930_ = l_Lean_Syntax_MonadTraverser_goLeft___at___00Lean_Doc_Parser_document_formatter_spec__1___redArg(v___y_2920_);
if (lean_obj_tag(v___x_2930_) == 0)
{
lean_object* v___x_2931_; lean_object* v___x_2932_; 
lean_dec_ref_known(v___x_2930_, 1);
v___x_2931_ = lean_unsigned_to_nat(1u);
v___x_2932_ = lean_nat_add(v_a_2917_, v___x_2931_);
lean_dec(v_a_2917_);
v_a_2917_ = v___x_2932_;
v_b_2918_ = v___x_2926_;
goto _start;
}
else
{
lean_dec(v_a_2917_);
return v___x_2930_;
}
}
else
{
lean_dec(v_a_2917_);
return v___x_2929_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg___boxed(lean_object* v_upperBound_2943_, lean_object* v___x_2944_, lean_object* v_rendered_2945_, lean_object* v_a_2946_, lean_object* v_b_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v_res_2953_; 
v_res_2953_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v_upperBound_2943_, v___x_2944_, v_rendered_2945_, v_a_2946_, v_b_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_);
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec_ref(v_rendered_2945_);
lean_dec(v___x_2944_);
lean_dec(v_upperBound_2943_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0(lean_object* v___x_2954_, lean_object* v_rendered_2955_, lean_object* v___x_2956_, lean_object* v___x_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_){
_start:
{
lean_object* v___x_2963_; 
v___x_2963_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v___x_2954_, v___x_2954_, v_rendered_2955_, v___x_2956_, v___x_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_);
if (lean_obj_tag(v___x_2963_) == 0)
{
lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2970_; 
v_isSharedCheck_2970_ = !lean_is_exclusive(v___x_2963_);
if (v_isSharedCheck_2970_ == 0)
{
lean_object* v_unused_2971_; 
v_unused_2971_ = lean_ctor_get(v___x_2963_, 0);
lean_dec(v_unused_2971_);
v___x_2965_ = v___x_2963_;
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
else
{
lean_dec(v___x_2963_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2968_; 
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 0, v___x_2957_);
v___x_2968_ = v___x_2965_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2957_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
else
{
return v___x_2963_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__0___boxed(lean_object* v___x_2972_, lean_object* v_rendered_2973_, lean_object* v___x_2974_, lean_object* v___x_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_){
_start:
{
lean_object* v_res_2981_; 
v_res_2981_ = l_Lean_Doc_Parser_document_formatter___lam__0(v___x_2972_, v_rendered_2973_, v___x_2974_, v___x_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_);
lean_dec(v___y_2979_);
lean_dec_ref(v___y_2978_);
lean_dec(v___y_2977_);
lean_dec_ref(v___y_2976_);
lean_dec_ref(v_rendered_2973_);
lean_dec(v___x_2972_);
return v_res_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1(lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
lean_object* v___x_2987_; lean_object* v_a_2988_; lean_object* v_blocks_2989_; lean_object* v_rendered_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___f_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; 
v___x_2987_ = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Doc_Parser_document_formatter_spec__0___redArg(v___y_2983_);
v_a_2988_ = lean_ctor_get(v___x_2987_, 0);
lean_inc(v_a_2988_);
lean_dec_ref(v___x_2987_);
v_blocks_2989_ = l_Lean_TSyntax_getVersoBlocks(v_a_2988_);
lean_dec(v_a_2988_);
v_rendered_2990_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_versoBlocksToString(v_blocks_2989_);
v___x_2991_ = lean_unsigned_to_nat(0u);
v___x_2992_ = lean_array_get_size(v_blocks_2989_);
lean_dec_ref(v_blocks_2989_);
v___x_2993_ = lean_box(0);
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_Doc_Parser_document_formatter___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2994_, 0, v___x_2992_);
lean_closure_set(v___f_2994_, 1, v_rendered_2990_);
lean_closure_set(v___f_2994_, 2, v___x_2991_);
lean_closure_set(v___f_2994_, 3, v___x_2993_);
v___x_2995_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_visitArgs___boxed), 6, 1);
lean_closure_set(v___x_2995_, 0, v___f_2994_);
v___x_2996_ = l_Lean_PrettyPrinter_Formatter_visitArgs(v___x_2995_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___lam__1___boxed(lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_){
_start:
{
lean_object* v_res_3002_; 
v_res_3002_ = l_Lean_Doc_Parser_document_formatter___lam__1(v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_);
lean_dec(v___y_3000_);
lean_dec_ref(v___y_2999_);
lean_dec(v___y_2998_);
lean_dec_ref(v___y_2997_);
return v_res_3002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter(lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_){
_start:
{
lean_object* v___f_3009_; lean_object* v___x_3010_; 
v___f_3009_ = ((lean_object*)(l_Lean_Doc_Parser_document_formatter___closed__0));
v___x_3010_ = l_Lean_PrettyPrinter_Formatter_concat(v___f_3009_, v_a_3004_, v_a_3005_, v_a_3006_, v_a_3007_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Parser_document_formatter___boxed(lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_){
_start:
{
lean_object* v_res_3016_; 
v_res_3016_ = l_Lean_Doc_Parser_document_formatter(v_a_3011_, v_a_3012_, v_a_3013_, v_a_3014_);
lean_dec(v_a_3014_);
lean_dec_ref(v_a_3013_);
lean_dec(v_a_3012_);
lean_dec_ref(v_a_3011_);
return v_res_3016_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(lean_object* v_upperBound_3017_, lean_object* v___x_3018_, lean_object* v_rendered_3019_, lean_object* v_inst_3020_, lean_object* v_R_3021_, lean_object* v_a_3022_, lean_object* v_b_3023_, lean_object* v_c_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_){
_start:
{
lean_object* v___x_3030_; 
v___x_3030_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___redArg(v_upperBound_3017_, v___x_3018_, v_rendered_3019_, v_a_3022_, v_b_3023_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2___boxed(lean_object* v_upperBound_3031_, lean_object* v___x_3032_, lean_object* v_rendered_3033_, lean_object* v_inst_3034_, lean_object* v_R_3035_, lean_object* v_a_3036_, lean_object* v_b_3037_, lean_object* v_c_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Doc_Parser_document_formatter_spec__2(v_upperBound_3031_, v___x_3032_, v_rendered_3033_, v_inst_3034_, v_R_3035_, v_a_3036_, v_b_3037_, v_c_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_);
lean_dec(v___y_3042_);
lean_dec_ref(v___y_3041_);
lean_dec(v___y_3040_);
lean_dec_ref(v___y_3039_);
lean_dec_ref(v_rendered_3033_);
lean_dec(v___x_3032_);
lean_dec(v_upperBound_3031_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1(){
_start:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; 
v___x_3062_ = l_Lean_PrettyPrinter_formatterAttribute;
v___x_3063_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__4));
v___x_3064_ = ((lean_object*)(l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___closed__6));
v___x_3065_ = lean_alloc_closure((void*)(l_Lean_Doc_Parser_document_formatter___boxed), 5, 0);
v___x_3066_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3062_, v___x_3063_, v___x_3064_, v___x_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1___boxed(lean_object* v_a_3067_){
_start:
{
lean_object* v_res_3068_; 
v_res_3068_ = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1();
return v_res_3068_;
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
res = l___private_Lean_DocString_Formatter_0__Lean_Doc_Parser_document_formatter___regBuiltin_Lean_Doc_Parser_document_formatter__1();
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
