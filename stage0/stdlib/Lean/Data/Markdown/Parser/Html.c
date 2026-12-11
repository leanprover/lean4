// Lean compiler output
// Module: Lean.Data.Markdown.Parser.Html
// Imports: public import Init.While public import Init.Control.Option public import Init.Control.State import Init.Data.String.Iterate public import Lean.Data.Markdown.InlineCursor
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
lean_object* l_Lean_Markdown_InlineCursor_front_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Markdown_InlineCursor_drop1(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_InlineCursor_isEmpty___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7;
static lean_once_cell_t l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8;
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_startsWithAscii(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_startsWithAscii___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_isRawTextTagName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pre"};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__0 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__0_value;
static const lean_string_object l_Lean_Markdown_isRawTextTagName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "script"};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__1 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__1_value;
static const lean_string_object l_Lean_Markdown_isRawTextTagName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "style"};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__2 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__2_value;
static const lean_string_object l_Lean_Markdown_isRawTextTagName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "textarea"};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__3 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__3_value;
static const lean_ctor_object l_Lean_Markdown_isRawTextTagName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__4 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_isRawTextTagName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__2_value),((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__4_value)}};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__5 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__5_value;
static const lean_ctor_object l_Lean_Markdown_isRawTextTagName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__1_value),((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__5_value)}};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__6 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__6_value;
static const lean_ctor_object l_Lean_Markdown_isRawTextTagName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__0_value),((lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__6_value)}};
static const lean_object* l_Lean_Markdown_isRawTextTagName___closed__7 = (const lean_object*)&l_Lean_Markdown_isRawTextTagName___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_isRawTextTagName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_isRawTextTagName___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "title"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__0_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "tr"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__1 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__1_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "track"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__2 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__2_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ul"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__3 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__3_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__4 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__4_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__2_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__4_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__5 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__5_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__1_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__5_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__6 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__6_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__0_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__6_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__7 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__7_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "td"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__8 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__8_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tfoot"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__9 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__9_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "th"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__10 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__10_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "thead"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__11 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__11_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__11_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__7_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__12 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__12_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__10_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__12_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__13 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__13_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__9_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__13_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__14 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__14_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__8_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__14_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__15 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__15_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "section"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__16 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__16_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "summary"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__17 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__17_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "table"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__18 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__18_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tbody"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__19 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__19_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__19_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__15_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__20 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__20_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__18_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__20_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__21 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__21_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__17_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__21_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__22 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__22_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__16_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__22_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__23 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__23_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "option"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__24 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__24_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__25 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__25_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "param"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__26 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__26_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "search"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__27 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__27_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__27_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__23_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__28 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__28_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__26_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__28_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__29 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__29_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__25_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__29_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__30 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__30_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__24_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__30_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__31 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__31_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nav"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__32 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__32_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "noframes"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__33 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__33_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ol"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__34 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__34_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optgroup"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__35 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__35_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__35_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__31_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__36 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__36_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__34_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__36_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__37 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__37_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__33_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__37_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__38 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__38_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__32_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__38_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__39 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__39_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "link"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__40 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__40_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "main"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__41 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__41_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "menu"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__42 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__42_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "menuitem"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__43 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__43_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__43_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__39_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__44 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__44_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__42_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__44_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__45 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__45_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__41_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__45_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__46 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__46_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__40_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__46_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__47 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__47_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "head"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__48 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__48_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__49 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__49_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "hr"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__50 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__50_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "html"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__51 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__51_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "iframe"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__52 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__52_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "legend"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__53 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__53_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "li"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__54 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__54_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__54_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__47_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__55 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__55_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__53_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__55_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__56 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__56_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__52_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__56_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__57 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__57_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__51_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__57_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__58 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__58_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__50_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__58_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__59 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__59_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__49_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__59_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__60 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__60_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__48_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__60_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__61 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__61_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h3"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__62 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__62_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h4"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__63 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__63_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h5"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__64 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__64_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h6"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__65 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__65_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__65_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__61_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__66 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__66_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__64_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__66_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__67 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__67_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__63_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__67_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__68 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__68_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__62_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__68_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__69 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__69_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "frame"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__70 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__70_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "frameset"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__71 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__71_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h1"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__72 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__72_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "h2"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__73 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__73_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__73_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__69_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__74 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__74_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__72_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__74_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__75 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__75_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__71_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__75_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__76 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__76_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__70_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__76_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__77 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__77_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "figcaption"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__78 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__78_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "figure"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__79 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__79_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "footer"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__80 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__80_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "form"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__81 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__81_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__81_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__77_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__82 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__82_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__80_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__82_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__83 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__83_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__79_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__83_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__84 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__84_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__78_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__84_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__85 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__85_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "div"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__86 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__86_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "dl"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__87 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__87_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "dt"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__88 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__88_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fieldset"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__89 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__89_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__89_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__85_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__90 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__90_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__88_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__90_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__91 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__91_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__87_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__91_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__92 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__92_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__86_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__92_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__93 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__93_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "dd"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__94 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__94_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__95_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "details"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__95 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__95_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__96_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "dialog"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__96 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__96_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__97_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dir"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__97 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__97_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__98_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__97_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__93_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__98 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__98_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__99_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__96_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__98_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__99 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__99_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__100_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__95_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__99_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__100 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__100_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__101_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__94_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__100_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__101 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__101_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__102_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caption"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__102 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__102_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__103_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "center"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__103 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__103_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__104_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "col"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__104 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__104_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__105_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "colgroup"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__105 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__105_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__106_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__105_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__101_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__106 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__106_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__107_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__104_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__106_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__107 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__107_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__108_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__103_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__107_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__108 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__108_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__109_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__102_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__108_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__109 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__109_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__110_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "address"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__110 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__110_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__111_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "article"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__111 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__111_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__112_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "aside"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__112 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__112_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__113_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "base"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__113 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__113_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__114_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basefont"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__114 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__114_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__115_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "blockquote"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__115 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__115_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__116_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "body"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__116 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__116_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__117_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__116_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__109_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__117 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__117_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__118_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__115_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__117_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__118 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__118_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__119_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__114_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__118_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__119 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__119_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__120_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__113_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__119_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__120 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__120_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__121_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__112_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__120_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__121 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__121_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__122_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__111_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__121_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__122 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__122_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__123_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__110_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__122_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__123 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__123_value;
LEAN_EXPORT const lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames___closed__123_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_isBlockTagName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_isBlockTagName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Markdown.HtmlBlockKind.rawText"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__1_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Markdown.HtmlBlockKind.comment"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__3_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Lean.Markdown.HtmlBlockKind.processingInstruction"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__4 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__4_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__5 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__5_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Markdown.HtmlBlockKind.declaration"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__6 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__6_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__6_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__7 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__7_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Markdown.HtmlBlockKind.cdata"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__8 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__8_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__8_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__9 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__9_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Markdown.HtmlBlockKind.blockTag"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__10 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__10_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__10_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__11 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__11_value;
static const lean_string_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Markdown.HtmlBlockKind.completeTag"};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__12 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__12_value;
static const lean_ctor_object l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__12_value)}};
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__13 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__13_value;
static lean_once_cell_t l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14;
static lean_once_cell_t l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprHtmlBlockKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprHtmlBlockKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprHtmlBlockKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprHtmlBlockKind = (const lean_object*)&l_Lean_Markdown_instReprHtmlBlockKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqHtmlBlockKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqHtmlBlockKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqHtmlBlockKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqHtmlBlockKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqHtmlBlockKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqHtmlBlockKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqHtmlBlockKind = (const lean_object*)&l_Lean_Markdown_instBEqHtmlBlockKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedHtmlBlockKind_default;
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedHtmlBlockKind;
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_interruptsParagraph___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "</pre>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__0 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__0_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "</script>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__1 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__1_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "</style>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__2 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__2_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "</textarea>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__3 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__3_value;
static const lean_ctor_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__4 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__2_value),((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__4_value)}};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__5 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__5_value;
static const lean_ctor_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__1_value),((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__5_value)}};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__6 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__6_value;
static const lean_ctor_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__0_value),((lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__6_value)}};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__7 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__7_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "-->"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__8 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__8_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\?>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__9 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__9_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ">"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__10 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__10_value;
static const lean_string_object l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]]>"};
static const lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__11 = (const lean_object*)&l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__11_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endConditionMet(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar(uint32_t v_c_1_){
_start:
{
uint32_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = 65;
v___x_16_ = lean_uint32_dec_le(v___x_15_, v_c_1_);
if (v___x_16_ == 0)
{
goto v___jp_10_;
}
else
{
uint32_t v___x_17_; uint8_t v___x_18_; 
v___x_17_ = 90;
v___x_18_ = lean_uint32_dec_le(v_c_1_, v___x_17_);
if (v___x_18_ == 0)
{
goto v___jp_10_;
}
else
{
return v___x_18_;
}
}
v___jp_2_:
{
uint32_t v___x_3_; uint8_t v___x_4_; 
v___x_3_ = 45;
v___x_4_ = lean_uint32_dec_eq(v_c_1_, v___x_3_);
return v___x_4_;
}
v___jp_5_:
{
uint32_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = 48;
v___x_7_ = lean_uint32_dec_le(v___x_6_, v_c_1_);
if (v___x_7_ == 0)
{
goto v___jp_2_;
}
else
{
uint32_t v___x_8_; uint8_t v___x_9_; 
v___x_8_ = 57;
v___x_9_ = lean_uint32_dec_le(v_c_1_, v___x_8_);
if (v___x_9_ == 0)
{
goto v___jp_2_;
}
else
{
return v___x_9_;
}
}
}
v___jp_10_:
{
uint32_t v___x_11_; uint8_t v___x_12_; 
v___x_11_ = 97;
v___x_12_ = lean_uint32_dec_le(v___x_11_, v_c_1_);
if (v___x_12_ == 0)
{
goto v___jp_5_;
}
else
{
uint32_t v___x_13_; uint8_t v___x_14_; 
v___x_13_ = 122;
v___x_14_ = lean_uint32_dec_le(v_c_1_, v___x_13_);
if (v___x_14_ == 0)
{
goto v___jp_5_;
}
else
{
return v___x_14_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar___boxed(lean_object* v_c_19_){
_start:
{
uint32_t v_c_boxed_20_; uint8_t v_res_21_; lean_object* v_r_22_; 
v_c_boxed_20_ = lean_unbox_uint32(v_c_19_);
lean_dec(v_c_19_);
v_res_21_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar(v_c_boxed_20_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart(uint32_t v_c_23_){
_start:
{
uint32_t v___x_34_; uint8_t v___x_35_; 
v___x_34_ = 65;
v___x_35_ = lean_uint32_dec_le(v___x_34_, v_c_23_);
if (v___x_35_ == 0)
{
goto v___jp_29_;
}
else
{
uint32_t v___x_36_; uint8_t v___x_37_; 
v___x_36_ = 90;
v___x_37_ = lean_uint32_dec_le(v_c_23_, v___x_36_);
if (v___x_37_ == 0)
{
goto v___jp_29_;
}
else
{
return v___x_37_;
}
}
v___jp_24_:
{
uint32_t v___x_25_; uint8_t v___x_26_; 
v___x_25_ = 95;
v___x_26_ = lean_uint32_dec_eq(v_c_23_, v___x_25_);
if (v___x_26_ == 0)
{
uint32_t v___x_27_; uint8_t v___x_28_; 
v___x_27_ = 58;
v___x_28_ = lean_uint32_dec_eq(v_c_23_, v___x_27_);
return v___x_28_;
}
else
{
return v___x_26_;
}
}
v___jp_29_:
{
uint32_t v___x_30_; uint8_t v___x_31_; 
v___x_30_ = 97;
v___x_31_ = lean_uint32_dec_le(v___x_30_, v_c_23_);
if (v___x_31_ == 0)
{
goto v___jp_24_;
}
else
{
uint32_t v___x_32_; uint8_t v___x_33_; 
v___x_32_ = 122;
v___x_33_ = lean_uint32_dec_le(v_c_23_, v___x_32_);
if (v___x_33_ == 0)
{
goto v___jp_24_;
}
else
{
return v___x_33_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart___boxed(lean_object* v_c_38_){
_start:
{
uint32_t v_c_boxed_39_; uint8_t v_res_40_; lean_object* v_r_41_; 
v_c_boxed_39_ = lean_unbox_uint32(v_c_38_);
lean_dec(v_c_38_);
v_res_40_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart(v_c_boxed_39_);
v_r_41_ = lean_box(v_res_40_);
return v_r_41_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar(uint32_t v_c_42_){
_start:
{
uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_62_ = 65;
v___x_63_ = lean_uint32_dec_le(v___x_62_, v_c_42_);
if (v___x_63_ == 0)
{
goto v___jp_57_;
}
else
{
uint32_t v___x_64_; uint8_t v___x_65_; 
v___x_64_ = 90;
v___x_65_ = lean_uint32_dec_le(v_c_42_, v___x_64_);
if (v___x_65_ == 0)
{
goto v___jp_57_;
}
else
{
return v___x_65_;
}
}
v___jp_43_:
{
uint32_t v___x_44_; uint8_t v___x_45_; 
v___x_44_ = 95;
v___x_45_ = lean_uint32_dec_eq(v_c_42_, v___x_44_);
if (v___x_45_ == 0)
{
uint32_t v___x_46_; uint8_t v___x_47_; 
v___x_46_ = 46;
v___x_47_ = lean_uint32_dec_eq(v_c_42_, v___x_46_);
if (v___x_47_ == 0)
{
uint32_t v___x_48_; uint8_t v___x_49_; 
v___x_48_ = 58;
v___x_49_ = lean_uint32_dec_eq(v_c_42_, v___x_48_);
if (v___x_49_ == 0)
{
uint32_t v___x_50_; uint8_t v___x_51_; 
v___x_50_ = 45;
v___x_51_ = lean_uint32_dec_eq(v_c_42_, v___x_50_);
return v___x_51_;
}
else
{
return v___x_49_;
}
}
else
{
return v___x_47_;
}
}
else
{
return v___x_45_;
}
}
v___jp_52_:
{
uint32_t v___x_53_; uint8_t v___x_54_; 
v___x_53_ = 48;
v___x_54_ = lean_uint32_dec_le(v___x_53_, v_c_42_);
if (v___x_54_ == 0)
{
goto v___jp_43_;
}
else
{
uint32_t v___x_55_; uint8_t v___x_56_; 
v___x_55_ = 57;
v___x_56_ = lean_uint32_dec_le(v_c_42_, v___x_55_);
if (v___x_56_ == 0)
{
goto v___jp_43_;
}
else
{
return v___x_56_;
}
}
}
v___jp_57_:
{
uint32_t v___x_58_; uint8_t v___x_59_; 
v___x_58_ = 97;
v___x_59_ = lean_uint32_dec_le(v___x_58_, v_c_42_);
if (v___x_59_ == 0)
{
goto v___jp_52_;
}
else
{
uint32_t v___x_60_; uint8_t v___x_61_; 
v___x_60_ = 122;
v___x_61_ = lean_uint32_dec_le(v_c_42_, v___x_60_);
if (v___x_61_ == 0)
{
goto v___jp_52_;
}
else
{
return v___x_61_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar___boxed(lean_object* v_c_66_){
_start:
{
uint32_t v_c_boxed_67_; uint8_t v_res_68_; lean_object* v_r_69_; 
v_c_boxed_67_ = lean_unbox_uint32(v_c_66_);
lean_dec(v_c_66_);
v_res_68_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar(v_c_boxed_67_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(uint32_t v_c_70_){
_start:
{
uint32_t v___x_71_; uint8_t v___x_72_; 
v___x_71_ = 32;
v___x_72_ = lean_uint32_dec_eq(v_c_70_, v___x_71_);
if (v___x_72_ == 0)
{
uint32_t v___x_73_; uint8_t v___x_74_; 
v___x_73_ = 9;
v___x_74_ = lean_uint32_dec_eq(v_c_70_, v___x_73_);
if (v___x_74_ == 0)
{
uint32_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = 13;
v___x_76_ = lean_uint32_dec_eq(v_c_70_, v___x_75_);
if (v___x_76_ == 0)
{
uint32_t v___x_77_; uint8_t v___x_78_; 
v___x_77_ = 10;
v___x_78_ = lean_uint32_dec_eq(v_c_70_, v___x_77_);
if (v___x_78_ == 0)
{
uint32_t v___x_79_; uint8_t v___x_80_; 
v___x_79_ = 34;
v___x_80_ = lean_uint32_dec_eq(v_c_70_, v___x_79_);
if (v___x_80_ == 0)
{
uint32_t v___x_81_; uint8_t v___x_82_; 
v___x_81_ = 39;
v___x_82_ = lean_uint32_dec_eq(v_c_70_, v___x_81_);
if (v___x_82_ == 0)
{
uint32_t v___x_83_; uint8_t v___x_84_; 
v___x_83_ = 61;
v___x_84_ = lean_uint32_dec_eq(v_c_70_, v___x_83_);
if (v___x_84_ == 0)
{
uint32_t v___x_85_; uint8_t v___x_86_; 
v___x_85_ = 60;
v___x_86_ = lean_uint32_dec_eq(v_c_70_, v___x_85_);
if (v___x_86_ == 0)
{
uint32_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 62;
v___x_88_ = lean_uint32_dec_eq(v_c_70_, v___x_87_);
if (v___x_88_ == 0)
{
uint32_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 96;
v___x_90_ = lean_uint32_dec_eq(v_c_70_, v___x_89_);
if (v___x_90_ == 0)
{
uint8_t v___x_91_; 
v___x_91_ = 1;
return v___x_91_;
}
else
{
return v___x_88_;
}
}
else
{
return v___x_86_;
}
}
else
{
return v___x_84_;
}
}
else
{
return v___x_82_;
}
}
else
{
return v___x_80_;
}
}
else
{
return v___x_78_;
}
}
else
{
return v___x_76_;
}
}
else
{
return v___x_74_;
}
}
else
{
return v___x_72_;
}
}
else
{
uint8_t v___x_92_; 
v___x_92_ = 0;
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar___boxed(lean_object* v_c_93_){
_start:
{
uint32_t v_c_boxed_94_; uint8_t v_res_95_; lean_object* v_r_96_; 
v_c_boxed_94_ = lean_unbox_uint32(v_c_93_);
lean_dec(v_c_93_);
v_res_95_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(v_c_boxed_94_);
v_r_96_ = lean_box(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(lean_object* v_s_97_, lean_object* v_fst_98_, lean_object* v_snd_99_, lean_object* v_x_100_){
_start:
{
lean_object* v___x_101_; 
lean_inc(v_fst_98_);
v___x_101_ = l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(v_s_97_, v_fst_98_);
if (lean_obj_tag(v___x_101_) == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_102_, 0, v_fst_98_);
lean_ctor_set(v___x_102_, 1, v_snd_99_);
v___x_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
return v___x_103_;
}
else
{
lean_object* v_val_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_135_; 
v_val_104_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_135_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_135_ == 0)
{
v___x_106_ = v___x_101_;
v_isShared_107_ = v_isSharedCheck_135_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_val_104_);
lean_dec(v___x_101_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_135_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
uint8_t v___x_108_; 
v___x_108_ = lean_unbox(v_snd_99_);
if (v___x_108_ == 0)
{
lean_object* v_snd_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_121_; 
lean_dec(v_snd_99_);
lean_dec(v_fst_98_);
v_snd_109_ = lean_ctor_get(v_val_104_, 1);
v_isSharedCheck_121_ = !lean_is_exclusive(v_val_104_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v_val_104_, 0);
lean_dec(v_unused_122_);
v___x_111_ = v_val_104_;
v_isShared_112_ = v_isSharedCheck_121_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_snd_109_);
lean_dec(v_val_104_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_121_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
v___x_113_ = 1;
v___x_114_ = lean_box(v___x_113_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_114_);
lean_ctor_set(v___x_111_, 0, v_snd_109_);
v___x_116_ = v___x_111_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_snd_109_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v___x_114_);
v___x_116_ = v_reuseFailAlloc_120_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_118_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 0, v___x_116_);
v___x_118_ = v___x_106_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_116_);
v___x_118_ = v_reuseFailAlloc_119_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
return v___x_118_;
}
}
}
}
else
{
lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_132_; 
v_isSharedCheck_132_ = !lean_is_exclusive(v_val_104_);
if (v_isSharedCheck_132_ == 0)
{
lean_object* v_unused_133_; lean_object* v_unused_134_; 
v_unused_133_ = lean_ctor_get(v_val_104_, 1);
lean_dec(v_unused_133_);
v_unused_134_ = lean_ctor_get(v_val_104_, 0);
lean_dec(v_unused_134_);
v___x_124_ = v_val_104_;
v_isShared_125_ = v_isSharedCheck_132_;
goto v_resetjp_123_;
}
else
{
lean_dec(v_val_104_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_132_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_127_; 
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 1, v_snd_99_);
lean_ctor_set(v___x_124_, 0, v_fst_98_);
v___x_127_ = v___x_124_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_fst_98_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_snd_99_);
v___x_127_ = v_reuseFailAlloc_131_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_129_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set_tag(v___x_106_, 0);
lean_ctor_set(v___x_106_, 0, v___x_127_);
v___x_129_ = v___x_106_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_127_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0___boxed(lean_object* v_s_136_, lean_object* v_fst_137_, lean_object* v_snd_138_, lean_object* v_x_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(v_s_136_, v_fst_137_, v_snd_138_, v_x_139_);
lean_dec(v_x_139_);
lean_dec_ref(v_s_136_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(lean_object* v_s_141_, lean_object* v_fst_142_, lean_object* v_snd_143_, lean_object* v_00___144_){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = l_Lean_Markdown_InlineCursor_drop1(v_s_141_, v_fst_142_);
v___x_146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
lean_ctor_set(v___x_146_, 1, v_snd_143_);
v___x_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1___boxed(lean_object* v_s_148_, lean_object* v_fst_149_, lean_object* v_snd_150_, lean_object* v_00___151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(v_s_148_, v_fst_149_, v_snd_150_, v_00___151_);
lean_dec_ref(v_s_148_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg(lean_object* v_s_153_, lean_object* v_a_154_){
_start:
{
lean_object* v___y_156_; lean_object* v_fst_160_; lean_object* v_snd_161_; lean_object* v___x_162_; 
v_fst_160_ = lean_ctor_get(v_a_154_, 0);
lean_inc(v_fst_160_);
v_snd_161_ = lean_ctor_get(v_a_154_, 1);
lean_inc(v_snd_161_);
lean_dec_ref(v_a_154_);
v___x_162_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_153_, v_fst_160_);
if (lean_obj_tag(v___x_162_) == 0)
{
lean_object* v___x_163_; 
v___x_163_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(v_s_153_, v_fst_160_, v_snd_161_, v___x_162_);
v___y_156_ = v___x_163_;
goto v___jp_155_;
}
else
{
lean_object* v_val_164_; uint32_t v___x_165_; uint32_t v___x_166_; uint8_t v___x_167_; 
v_val_164_ = lean_ctor_get(v___x_162_, 0);
v___x_165_ = 32;
v___x_166_ = lean_unbox_uint32(v_val_164_);
v___x_167_ = lean_uint32_dec_eq(v___x_166_, v___x_165_);
if (v___x_167_ == 0)
{
uint32_t v___x_168_; uint32_t v___x_169_; uint8_t v___x_170_; 
v___x_168_ = 9;
v___x_169_ = lean_unbox_uint32(v_val_164_);
v___x_170_ = lean_uint32_dec_eq(v___x_169_, v___x_168_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; 
v___x_171_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(v_s_153_, v_fst_160_, v_snd_161_, v___x_162_);
lean_dec_ref_known(v___x_162_, 1);
v___y_156_ = v___x_171_;
goto v___jp_155_;
}
else
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_dec_ref_known(v___x_162_, 1);
v___x_172_ = lean_box(0);
v___x_173_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(v_s_153_, v_fst_160_, v_snd_161_, v___x_172_);
v___y_156_ = v___x_173_;
goto v___jp_155_;
}
}
else
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_dec_ref_known(v___x_162_, 1);
v___x_174_ = lean_box(0);
v___x_175_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(v_s_153_, v_fst_160_, v_snd_161_, v___x_174_);
v___y_156_ = v___x_175_;
goto v___jp_155_;
}
}
v___jp_155_:
{
if (lean_obj_tag(v___y_156_) == 0)
{
lean_object* v_a_157_; 
v_a_157_ = lean_ctor_get(v___y_156_, 0);
lean_inc(v_a_157_);
lean_dec_ref_known(v___y_156_, 1);
return v_a_157_;
}
else
{
lean_object* v_a_158_; 
v_a_158_ = lean_ctor_get(v___y_156_, 0);
lean_inc(v_a_158_);
lean_dec_ref_known(v___y_156_, 1);
v_a_154_ = v_a_158_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___boxed(lean_object* v_s_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg(v_s_176_, v_a_177_);
lean_dec_ref(v_s_176_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(lean_object* v_s_179_, lean_object* v_cur_180_){
_start:
{
uint8_t v_sawLineEnding_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v_fst_185_; 
v_sawLineEnding_181_ = 0;
v___x_182_ = lean_box(v_sawLineEnding_181_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v_cur_180_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
v___x_184_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg(v_s_179_, v___x_183_);
v_fst_185_ = lean_ctor_get(v___x_184_, 0);
lean_inc(v_fst_185_);
lean_dec_ref(v___x_184_);
return v_fst_185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace___boxed(lean_object* v_s_186_, lean_object* v_cur_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_186_, v_cur_187_);
lean_dec_ref(v_s_186_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0(lean_object* v_s_189_, lean_object* v_inst_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg(v_s_189_, v_a_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___boxed(lean_object* v_s_193_, lean_object* v_inst_194_, lean_object* v_a_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0(v_s_193_, v_inst_194_, v_a_195_);
lean_dec_ref(v_s_193_);
return v_res_196_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
if (lean_obj_tag(v_x_197_) == 0)
{
if (lean_obj_tag(v_x_198_) == 0)
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
}
else
{
if (lean_obj_tag(v_x_198_) == 0)
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
else
{
lean_object* v_val_202_; lean_object* v_val_203_; uint32_t v___x_204_; uint32_t v___x_205_; uint8_t v___x_206_; 
v_val_202_ = lean_ctor_get(v_x_197_, 0);
v_val_203_ = lean_ctor_get(v_x_198_, 0);
v___x_204_ = lean_unbox_uint32(v_val_202_);
v___x_205_ = lean_unbox_uint32(v_val_203_);
v___x_206_ = lean_uint32_dec_eq(v___x_204_, v___x_205_);
return v___x_206_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0___boxed(lean_object* v_x_207_, lean_object* v_x_208_){
_start:
{
uint8_t v_res_209_; lean_object* v_r_210_; 
v_res_209_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v_x_207_, v_x_208_);
lean_dec(v_x_208_);
lean_dec(v_x_207_);
v_r_210_ = lean_box(v_res_209_);
return v_r_210_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(lean_object* v_s_211_, lean_object* v_x_212_, lean_object* v_x_213_){
_start:
{
if (lean_obj_tag(v_x_213_) == 0)
{
lean_object* v___x_214_; 
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v_x_212_);
return v___x_214_;
}
else
{
lean_object* v_head_215_; lean_object* v_tail_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_head_215_ = lean_ctor_get(v_x_213_, 0);
v_tail_216_ = lean_ctor_get(v_x_213_, 1);
v___x_217_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_211_, v_x_212_);
lean_inc(v_head_215_);
v___x_218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_218_, 0, v_head_215_);
v___x_219_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_217_, v___x_218_);
lean_dec_ref_known(v___x_218_, 1);
lean_dec(v___x_217_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; 
lean_dec_ref(v_x_212_);
v___x_220_ = lean_box(0);
return v___x_220_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_Markdown_InlineCursor_drop1(v_s_211_, v_x_212_);
v_x_212_ = v___x_221_;
v_x_213_ = v_tail_216_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1___boxed(lean_object* v_s_223_, lean_object* v_x_224_, lean_object* v_x_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_223_, v_x_224_, v_x_225_);
lean_dec(v_x_225_);
lean_dec_ref(v_s_223_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars(lean_object* v_s_227_, lean_object* v_cur_228_, lean_object* v_pat_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_227_, v_cur_228_, v_pat_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars___boxed(lean_object* v_s_231_, lean_object* v_cur_232_, lean_object* v_pat_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars(v_s_231_, v_cur_232_, v_pat_233_);
lean_dec(v_pat_233_);
lean_dec_ref(v_s_231_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg(lean_object* v_s_235_, lean_object* v_pat_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_snd_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_257_; 
v_snd_238_ = lean_ctor_get(v_a_237_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_a_237_);
if (v_isSharedCheck_257_ == 0)
{
lean_object* v_unused_258_; 
v_unused_258_ = lean_ctor_get(v_a_237_, 0);
lean_dec(v_unused_258_);
v___x_240_ = v_a_237_;
v_isShared_241_ = v_isSharedCheck_257_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_snd_238_);
lean_dec(v_a_237_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_257_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = lean_box(0);
v___x_243_ = l_Lean_Markdown_InlineCursor_isEmpty___redArg(v_snd_238_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; 
lean_inc(v_snd_238_);
v___x_244_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_235_, v_snd_238_, v_pat_236_);
if (lean_obj_tag(v___x_244_) == 0)
{
lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_245_ = l_Lean_Markdown_InlineCursor_drop1(v_s_235_, v_snd_238_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v___x_245_);
lean_ctor_set(v___x_240_, 0, v___x_242_);
v___x_247_ = v___x_240_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___x_245_);
v___x_247_ = v_reuseFailAlloc_249_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
v_a_237_ = v___x_247_;
goto _start;
}
}
else
{
lean_object* v___x_250_; lean_object* v___x_252_; 
v___x_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_250_, 0, v___x_244_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v___x_250_);
v___x_252_ = v___x_240_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_snd_238_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
else
{
lean_object* v___x_255_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v___x_242_);
v___x_255_ = v___x_240_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_snd_238_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg___boxed(lean_object* v_s_259_, lean_object* v_pat_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg(v_s_259_, v_pat_260_, v_a_261_);
lean_dec(v_pat_260_);
lean_dec_ref(v_s_259_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(lean_object* v_s_263_, lean_object* v_cur_264_, lean_object* v_pat_265_){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v_fst_269_; 
v___x_266_ = lean_box(0);
v___x_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
lean_ctor_set(v___x_267_, 1, v_cur_264_);
v___x_268_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg(v_s_263_, v_pat_265_, v___x_267_);
v_fst_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_fst_269_);
lean_dec_ref(v___x_268_);
if (lean_obj_tag(v_fst_269_) == 0)
{
return v___x_266_;
}
else
{
lean_object* v_val_270_; 
v_val_270_ = lean_ctor_get(v_fst_269_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v_fst_269_, 1);
return v_val_270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast___boxed(lean_object* v_s_271_, lean_object* v_cur_272_, lean_object* v_pat_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_271_, v_cur_272_, v_pat_273_);
lean_dec(v_pat_273_);
lean_dec_ref(v_s_271_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0(lean_object* v_s_275_, lean_object* v_pat_276_, lean_object* v_inst_277_, lean_object* v_a_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___redArg(v_s_275_, v_pat_276_, v_a_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0___boxed(lean_object* v_s_280_, lean_object* v_pat_281_, lean_object* v_inst_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast_spec__0(v_s_280_, v_pat_281_, v_inst_282_, v_a_283_);
lean_dec(v_pat_281_);
lean_dec_ref(v_s_280_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorIdx___impl(uint8_t v_x_285_){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = lean_box(v_x_285_);
v___x_287_ = lean_obj_tag_nat(v___x_286_);
lean_dec(v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorIdx___impl___boxed(lean_object* v_x_288_){
_start:
{
uint8_t v_x_4__boxed_289_; lean_object* v_res_290_; 
v_x_4__boxed_289_ = lean_unbox(v_x_288_);
v_res_290_ = l_Lean_Markdown_HtmlCloser_ctorIdx___impl(v_x_4__boxed_289_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___redArg(lean_object* v_k_291_){
_start:
{
lean_inc(v_k_291_);
return v_k_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___redArg___boxed(lean_object* v_k_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_Markdown_HtmlCloser_ctorElim___redArg(v_k_292_);
lean_dec(v_k_292_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim(lean_object* v_motive_294_, lean_object* v_ctorIdx_295_, uint8_t v_t_296_, lean_object* v_h_297_, lean_object* v_k_298_){
_start:
{
lean_inc(v_k_298_);
return v_k_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_ctorElim___boxed(lean_object* v_motive_299_, lean_object* v_ctorIdx_300_, lean_object* v_t_301_, lean_object* v_h_302_, lean_object* v_k_303_){
_start:
{
uint8_t v_t_boxed_304_; lean_object* v_res_305_; 
v_t_boxed_304_ = lean_unbox(v_t_301_);
v_res_305_ = l_Lean_Markdown_HtmlCloser_ctorElim(v_motive_299_, v_ctorIdx_300_, v_t_boxed_304_, v_h_302_, v_k_303_);
lean_dec(v_k_303_);
lean_dec(v_ctorIdx_300_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___redArg(lean_object* v_comment_306_){
_start:
{
lean_inc(v_comment_306_);
return v_comment_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___redArg___boxed(lean_object* v_comment_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_Lean_Markdown_HtmlCloser_comment_elim___redArg(v_comment_307_);
lean_dec(v_comment_307_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim(lean_object* v_motive_309_, uint8_t v_t_310_, lean_object* v_h_311_, lean_object* v_comment_312_){
_start:
{
lean_inc(v_comment_312_);
return v_comment_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_comment_elim___boxed(lean_object* v_motive_313_, lean_object* v_t_314_, lean_object* v_h_315_, lean_object* v_comment_316_){
_start:
{
uint8_t v_t_boxed_317_; lean_object* v_res_318_; 
v_t_boxed_317_ = lean_unbox(v_t_314_);
v_res_318_ = l_Lean_Markdown_HtmlCloser_comment_elim(v_motive_313_, v_t_boxed_317_, v_h_315_, v_comment_316_);
lean_dec(v_comment_316_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___redArg(lean_object* v_processingInstruction_319_){
_start:
{
lean_inc(v_processingInstruction_319_);
return v_processingInstruction_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___redArg___boxed(lean_object* v_processingInstruction_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_Markdown_HtmlCloser_processingInstruction_elim___redArg(v_processingInstruction_320_);
lean_dec(v_processingInstruction_320_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim(lean_object* v_motive_322_, uint8_t v_t_323_, lean_object* v_h_324_, lean_object* v_processingInstruction_325_){
_start:
{
lean_inc(v_processingInstruction_325_);
return v_processingInstruction_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_processingInstruction_elim___boxed(lean_object* v_motive_326_, lean_object* v_t_327_, lean_object* v_h_328_, lean_object* v_processingInstruction_329_){
_start:
{
uint8_t v_t_boxed_330_; lean_object* v_res_331_; 
v_t_boxed_330_ = lean_unbox(v_t_327_);
v_res_331_ = l_Lean_Markdown_HtmlCloser_processingInstruction_elim(v_motive_326_, v_t_boxed_330_, v_h_328_, v_processingInstruction_329_);
lean_dec(v_processingInstruction_329_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___redArg(lean_object* v_cdata_332_){
_start:
{
lean_inc(v_cdata_332_);
return v_cdata_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___redArg___boxed(lean_object* v_cdata_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_Markdown_HtmlCloser_cdata_elim___redArg(v_cdata_333_);
lean_dec(v_cdata_333_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim(lean_object* v_motive_335_, uint8_t v_t_336_, lean_object* v_h_337_, lean_object* v_cdata_338_){
_start:
{
lean_inc(v_cdata_338_);
return v_cdata_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_cdata_elim___boxed(lean_object* v_motive_339_, lean_object* v_t_340_, lean_object* v_h_341_, lean_object* v_cdata_342_){
_start:
{
uint8_t v_t_boxed_343_; lean_object* v_res_344_; 
v_t_boxed_343_ = lean_unbox(v_t_340_);
v_res_344_ = l_Lean_Markdown_HtmlCloser_cdata_elim(v_motive_339_, v_t_boxed_343_, v_h_341_, v_cdata_342_);
lean_dec(v_cdata_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___redArg(lean_object* v_declaration_345_){
_start:
{
lean_inc(v_declaration_345_);
return v_declaration_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___redArg___boxed(lean_object* v_declaration_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Markdown_HtmlCloser_declaration_elim___redArg(v_declaration_346_);
lean_dec(v_declaration_346_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim(lean_object* v_motive_348_, uint8_t v_t_349_, lean_object* v_h_350_, lean_object* v_declaration_351_){
_start:
{
lean_inc(v_declaration_351_);
return v_declaration_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlCloser_declaration_elim___boxed(lean_object* v_motive_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_declaration_355_){
_start:
{
uint8_t v_t_boxed_356_; lean_object* v_res_357_; 
v_t_boxed_356_ = lean_unbox(v_t_353_);
v_res_357_ = l_Lean_Markdown_HtmlCloser_declaration_elim(v_motive_352_, v_t_boxed_356_, v_h_354_, v_declaration_355_);
lean_dec(v_declaration_355_);
return v_res_357_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_358_; lean_object* v___x_359_; 
v___x_358_ = 62;
v___x_359_ = lean_box_uint32(v___x_358_);
return v___x_359_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_360_ = lean_box(0);
v___x_361_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1;
v___x_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
lean_ctor_set(v___x_362_, 1, v___x_360_);
return v___x_362_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_363_; lean_object* v___x_364_; 
v___x_363_ = 45;
v___x_364_ = lean_box_uint32(v___x_363_);
return v___x_364_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_365_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0);
v___x_366_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v___x_365_);
return v___x_367_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_368_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1);
v___x_369_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v___x_368_);
return v___x_370_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1(void){
_start:
{
uint32_t v___x_371_; lean_object* v___x_372_; 
v___x_371_ = 63;
v___x_372_ = lean_box_uint32(v___x_371_);
return v___x_372_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_373_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0);
v___x_374_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1;
v___x_375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v___x_373_);
return v___x_375_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1(void){
_start:
{
uint32_t v___x_376_; lean_object* v___x_377_; 
v___x_376_ = 93;
v___x_377_ = lean_box_uint32(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0);
v___x_379_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1;
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
lean_ctor_set(v___x_380_, 1, v___x_378_);
return v___x_380_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_381_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4);
v___x_382_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1;
v___x_383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars(uint8_t v_x_384_){
_start:
{
switch(v_x_384_)
{
case 0:
{
lean_object* v___x_385_; 
v___x_385_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__2);
return v___x_385_;
}
case 1:
{
lean_object* v___x_386_; 
v___x_386_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3);
return v___x_386_;
}
case 2:
{
lean_object* v___x_387_; 
v___x_387_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__5);
return v___x_387_;
}
default: 
{
lean_object* v___x_388_; 
v___x_388_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0);
return v___x_388_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___boxed(lean_object* v_x_389_){
_start:
{
uint8_t v_x_123__boxed_390_; lean_object* v_res_391_; 
v_x_123__boxed_390_ = lean_unbox(v_x_389_);
v_res_391_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars(v_x_123__boxed_390_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(lean_object* v_memo_392_, uint8_t v_x_393_){
_start:
{
switch(v_x_393_)
{
case 0:
{
lean_object* v_comment_x3f_394_; 
v_comment_x3f_394_ = lean_ctor_get(v_memo_392_, 0);
lean_inc(v_comment_x3f_394_);
return v_comment_x3f_394_;
}
case 1:
{
lean_object* v_processingInstruction_x3f_395_; 
v_processingInstruction_x3f_395_ = lean_ctor_get(v_memo_392_, 1);
lean_inc(v_processingInstruction_x3f_395_);
return v_processingInstruction_x3f_395_;
}
case 2:
{
lean_object* v_cdata_x3f_396_; 
v_cdata_x3f_396_ = lean_ctor_get(v_memo_392_, 2);
lean_inc(v_cdata_x3f_396_);
return v_cdata_x3f_396_;
}
default: 
{
lean_object* v_declaration_x3f_397_; 
v_declaration_x3f_397_ = lean_ctor_get(v_memo_392_, 3);
lean_inc(v_declaration_x3f_397_);
return v_declaration_x3f_397_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg___boxed(lean_object* v_memo_398_, lean_object* v_x_399_){
_start:
{
uint8_t v_x_34__boxed_400_; lean_object* v_res_401_; 
v_x_34__boxed_400_ = lean_unbox(v_x_399_);
v_res_401_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(v_memo_398_, v_x_34__boxed_400_);
lean_dec_ref(v_memo_398_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f(lean_object* v_s_402_, lean_object* v_memo_403_, uint8_t v_x_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(v_memo_403_, v_x_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___boxed(lean_object* v_s_406_, lean_object* v_memo_407_, lean_object* v_x_408_){
_start:
{
uint8_t v_x_37__boxed_409_; lean_object* v_res_410_; 
v_x_37__boxed_409_ = lean_unbox(v_x_408_);
v_res_410_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f(v_s_406_, v_memo_407_, v_x_37__boxed_409_);
lean_dec_ref(v_memo_407_);
lean_dec_ref(v_s_406_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(lean_object* v_memo_411_, uint8_t v_closer_412_, lean_object* v_start_413_){
_start:
{
switch(v_closer_412_)
{
case 0:
{
lean_object* v_processingInstruction_x3f_414_; lean_object* v_cdata_x3f_415_; lean_object* v_declaration_x3f_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_424_; 
v_processingInstruction_x3f_414_ = lean_ctor_get(v_memo_411_, 1);
v_cdata_x3f_415_ = lean_ctor_get(v_memo_411_, 2);
v_declaration_x3f_416_ = lean_ctor_get(v_memo_411_, 3);
v_isSharedCheck_424_ = !lean_is_exclusive(v_memo_411_);
if (v_isSharedCheck_424_ == 0)
{
lean_object* v_unused_425_; 
v_unused_425_ = lean_ctor_get(v_memo_411_, 0);
lean_dec(v_unused_425_);
v___x_418_ = v_memo_411_;
v_isShared_419_ = v_isSharedCheck_424_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_declaration_x3f_416_);
lean_inc(v_cdata_x3f_415_);
lean_inc(v_processingInstruction_x3f_414_);
lean_dec(v_memo_411_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_424_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_420_; lean_object* v___x_422_; 
v___x_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_420_, 0, v_start_413_);
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 0, v___x_420_);
v___x_422_ = v___x_418_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_processingInstruction_x3f_414_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v_cdata_x3f_415_);
lean_ctor_set(v_reuseFailAlloc_423_, 3, v_declaration_x3f_416_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
case 1:
{
lean_object* v_comment_x3f_426_; lean_object* v_cdata_x3f_427_; lean_object* v_declaration_x3f_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_436_; 
v_comment_x3f_426_ = lean_ctor_get(v_memo_411_, 0);
v_cdata_x3f_427_ = lean_ctor_get(v_memo_411_, 2);
v_declaration_x3f_428_ = lean_ctor_get(v_memo_411_, 3);
v_isSharedCheck_436_ = !lean_is_exclusive(v_memo_411_);
if (v_isSharedCheck_436_ == 0)
{
lean_object* v_unused_437_; 
v_unused_437_ = lean_ctor_get(v_memo_411_, 1);
lean_dec(v_unused_437_);
v___x_430_ = v_memo_411_;
v_isShared_431_ = v_isSharedCheck_436_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_declaration_x3f_428_);
lean_inc(v_cdata_x3f_427_);
lean_inc(v_comment_x3f_426_);
lean_dec(v_memo_411_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_436_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_432_; lean_object* v___x_434_; 
v___x_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_432_, 0, v_start_413_);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 1, v___x_432_);
v___x_434_ = v___x_430_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_comment_x3f_426_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v___x_432_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_cdata_x3f_427_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v_declaration_x3f_428_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
return v___x_434_;
}
}
}
case 2:
{
lean_object* v_comment_x3f_438_; lean_object* v_processingInstruction_x3f_439_; lean_object* v_declaration_x3f_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_448_; 
v_comment_x3f_438_ = lean_ctor_get(v_memo_411_, 0);
v_processingInstruction_x3f_439_ = lean_ctor_get(v_memo_411_, 1);
v_declaration_x3f_440_ = lean_ctor_get(v_memo_411_, 3);
v_isSharedCheck_448_ = !lean_is_exclusive(v_memo_411_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; 
v_unused_449_ = lean_ctor_get(v_memo_411_, 2);
lean_dec(v_unused_449_);
v___x_442_ = v_memo_411_;
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_declaration_x3f_440_);
lean_inc(v_processingInstruction_x3f_439_);
lean_inc(v_comment_x3f_438_);
lean_dec(v_memo_411_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_444_, 0, v_start_413_);
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 2, v___x_444_);
v___x_446_ = v___x_442_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_comment_x3f_438_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_processingInstruction_x3f_439_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v___x_444_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v_declaration_x3f_440_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
default: 
{
lean_object* v_comment_x3f_450_; lean_object* v_processingInstruction_x3f_451_; lean_object* v_cdata_x3f_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_460_; 
v_comment_x3f_450_ = lean_ctor_get(v_memo_411_, 0);
v_processingInstruction_x3f_451_ = lean_ctor_get(v_memo_411_, 1);
v_cdata_x3f_452_ = lean_ctor_get(v_memo_411_, 2);
v_isSharedCheck_460_ = !lean_is_exclusive(v_memo_411_);
if (v_isSharedCheck_460_ == 0)
{
lean_object* v_unused_461_; 
v_unused_461_ = lean_ctor_get(v_memo_411_, 3);
lean_dec(v_unused_461_);
v___x_454_ = v_memo_411_;
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_cdata_x3f_452_);
lean_inc(v_processingInstruction_x3f_451_);
lean_inc(v_comment_x3f_450_);
lean_dec(v_memo_411_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_456_; lean_object* v___x_458_; 
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v_start_413_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 3, v___x_456_);
v___x_458_ = v___x_454_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_comment_x3f_450_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_processingInstruction_x3f_451_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_cdata_x3f_452_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg___boxed(lean_object* v_memo_462_, lean_object* v_closer_463_, lean_object* v_start_464_){
_start:
{
uint8_t v_closer_boxed_465_; lean_object* v_res_466_; 
v_closer_boxed_465_ = lean_unbox(v_closer_463_);
v_res_466_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(v_memo_462_, v_closer_boxed_465_, v_start_464_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure(lean_object* v_s_467_, lean_object* v_memo_468_, uint8_t v_closer_469_, lean_object* v_start_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(v_memo_468_, v_closer_469_, v_start_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___boxed(lean_object* v_s_472_, lean_object* v_memo_473_, lean_object* v_closer_474_, lean_object* v_start_475_){
_start:
{
uint8_t v_closer_boxed_476_; lean_object* v_res_477_; 
v_closer_boxed_476_ = lean_unbox(v_closer_474_);
v_res_477_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure(v_s_472_, v_memo_473_, v_closer_boxed_476_, v_start_475_);
lean_dec_ref(v_s_472_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption___redArg(lean_object* v_x_x3f_478_, lean_object* v_a_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v_x_x3f_478_);
lean_ctor_set(v___x_480_, 1, v_a_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption(lean_object* v_s_481_, lean_object* v_00_u03b1_482_, lean_object* v_x_x3f_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_485_, 0, v_x_x3f_483_);
lean_ctor_set(v___x_485_, 1, v_a_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlM_ofOption___boxed(lean_object* v_s_486_, lean_object* v_00_u03b1_487_, lean_object* v_x_x3f_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l_Lean_Markdown_HtmlM_ofOption(v_s_486_, v_00_u03b1_487_, v_x_x3f_488_, v_a_489_);
lean_dec_ref(v_s_486_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(lean_object* v_s_491_, lean_object* v_cur_492_, uint8_t v_closer_493_, lean_object* v_a_494_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(v_a_494_, v_closer_493_);
if (lean_obj_tag(v___x_502_) == 0)
{
goto v___jp_495_;
}
else
{
lean_object* v_val_503_; lean_object* v_startPos_504_; uint8_t v___x_505_; 
v_val_503_ = lean_ctor_get(v___x_502_, 0);
lean_inc(v_val_503_);
lean_dec_ref_known(v___x_502_, 1);
v_startPos_504_ = lean_ctor_get(v_cur_492_, 2);
v___x_505_ = lean_nat_dec_le(v_val_503_, v_startPos_504_);
lean_dec(v_val_503_);
if (v___x_505_ == 0)
{
goto v___jp_495_;
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; 
lean_dec_ref(v_cur_492_);
v___x_506_ = lean_box(0);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v_a_494_);
return v___x_507_;
}
}
v___jp_495_:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars(v_closer_493_);
lean_inc_ref(v_cur_492_);
v___x_497_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_491_, v_cur_492_, v___x_496_);
lean_dec(v___x_496_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_object* v_startPos_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_startPos_498_ = lean_ctor_get(v_cur_492_, 2);
lean_inc(v_startPos_498_);
lean_dec_ref(v_cur_492_);
v___x_499_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(v_a_494_, v_closer_493_, v_startPos_498_);
v___x_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_497_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; 
lean_dec_ref(v_cur_492_);
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_497_);
lean_ctor_set(v___x_501_, 1, v_a_494_);
return v___x_501_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser___boxed(lean_object* v_s_508_, lean_object* v_cur_509_, lean_object* v_closer_510_, lean_object* v_a_511_){
_start:
{
uint8_t v_closer_boxed_512_; lean_object* v_res_513_; 
v_closer_boxed_512_ = lean_unbox(v_closer_510_);
v_res_513_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_508_, v_cur_509_, v_closer_boxed_512_, v_a_511_);
lean_dec_ref(v_s_508_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(lean_object* v_s_514_, lean_object* v_q_515_, lean_object* v_lineEnd_516_){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_517_ = lean_unsigned_to_nat(1u);
v___x_518_ = lean_nat_add(v_q_515_, v___x_517_);
v___x_519_ = lean_nat_dec_le(v___x_518_, v_lineEnd_516_);
lean_dec(v___x_518_);
if (v___x_519_ == 0)
{
return v_q_515_;
}
else
{
lean_object* v_str_520_; lean_object* v_startInclusive_521_; lean_object* v___x_522_; uint32_t v___x_523_; uint8_t v___x_524_; 
v_str_520_ = lean_ctor_get(v_s_514_, 0);
v_startInclusive_521_ = lean_ctor_get(v_s_514_, 1);
v___x_522_ = lean_nat_add(v_startInclusive_521_, v_q_515_);
v___x_523_ = lean_string_utf8_get_fast(v_str_520_, v___x_522_);
v___x_524_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(v___x_523_);
if (v___x_524_ == 0)
{
lean_dec(v___x_522_);
return v_q_515_;
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; 
lean_dec(v_q_515_);
v___x_525_ = lean_string_utf8_next_fast(v_str_520_, v___x_522_);
lean_dec(v___x_522_);
v___x_526_ = lean_nat_sub(v___x_525_, v_startInclusive_521_);
v_q_515_ = v___x_526_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0___boxed(lean_object* v_s_528_, lean_object* v_q_529_, lean_object* v_lineEnd_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(v_s_528_, v_q_529_, v_lineEnd_530_);
lean_dec(v_lineEnd_530_);
lean_dec_ref(v_s_528_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(lean_object* v_s_532_, lean_object* v_cur_533_){
_start:
{
lean_object* v_source_534_; lean_object* v_line_535_; lean_object* v_startPos_536_; lean_object* v_stopPos_537_; lean_object* v___y_539_; lean_object* v___x_582_; uint8_t v___x_583_; 
v_source_534_ = lean_ctor_get(v_cur_533_, 0);
v_line_535_ = lean_ctor_get(v_cur_533_, 1);
v_startPos_536_ = lean_ctor_get(v_cur_533_, 2);
v_stopPos_537_ = lean_ctor_get(v_cur_533_, 3);
v___x_582_ = lean_array_get_size(v_source_534_);
v___x_583_ = lean_nat_dec_lt(v_line_535_, v___x_582_);
if (v___x_583_ == 0)
{
lean_inc(v_stopPos_537_);
v___y_539_ = v_stopPos_537_;
goto v___jp_538_;
}
else
{
lean_object* v___x_584_; lean_object* v_endExclusive_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_584_ = lean_array_fget_borrowed(v_source_534_, v_line_535_);
v_endExclusive_585_ = lean_ctor_get(v___x_584_, 1);
v___x_586_ = lean_unsigned_to_nat(1u);
v___x_587_ = lean_nat_add(v_endExclusive_585_, v___x_586_);
v___x_588_ = lean_nat_dec_le(v___x_587_, v_stopPos_537_);
lean_dec(v___x_587_);
if (v___x_588_ == 0)
{
lean_inc(v_stopPos_537_);
v___y_539_ = v_stopPos_537_;
goto v___jp_538_;
}
else
{
lean_inc(v_endExclusive_585_);
v___y_539_ = v_endExclusive_585_;
goto v___jp_538_;
}
}
v___jp_538_:
{
lean_object* v_pos_540_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
lean_inc(v_startPos_536_);
v_pos_540_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(v_s_532_, v_startPos_536_, v___y_539_);
v___x_541_ = lean_unsigned_to_nat(1u);
v___x_542_ = lean_nat_add(v_pos_540_, v___x_541_);
v___x_543_ = lean_nat_dec_le(v___x_542_, v___y_539_);
lean_dec(v___x_542_);
if (v___x_543_ == 0)
{
uint8_t v_decide_544_; 
v_decide_544_ = lean_nat_dec_eq(v___y_539_, v_stopPos_537_);
if (v_decide_544_ == 0)
{
lean_object* v___x_545_; 
lean_dec(v_pos_540_);
v___x_545_ = l_String_Slice_Pos_prev_x3f(v_s_532_, v___y_539_);
lean_dec(v___y_539_);
if (lean_obj_tag(v___x_545_) == 0)
{
return v_cur_533_;
}
else
{
lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_555_; 
lean_inc(v_stopPos_537_);
lean_inc(v_line_535_);
lean_inc_ref(v_source_534_);
v_isSharedCheck_555_ = !lean_is_exclusive(v_cur_533_);
if (v_isSharedCheck_555_ == 0)
{
lean_object* v_unused_556_; lean_object* v_unused_557_; lean_object* v_unused_558_; lean_object* v_unused_559_; 
v_unused_556_ = lean_ctor_get(v_cur_533_, 3);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_cur_533_, 2);
lean_dec(v_unused_557_);
v_unused_558_ = lean_ctor_get(v_cur_533_, 1);
lean_dec(v_unused_558_);
v_unused_559_ = lean_ctor_get(v_cur_533_, 0);
lean_dec(v_unused_559_);
v___x_547_ = v_cur_533_;
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
else
{
lean_dec(v_cur_533_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v_val_549_; lean_object* v___x_551_; 
v_val_549_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_val_549_);
lean_dec_ref_known(v___x_545_, 1);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 2, v_val_549_);
v___x_551_ = v___x_547_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_source_534_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_line_535_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_val_549_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_stopPos_537_);
v___x_551_ = v_reuseFailAlloc_554_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_552_; 
v___x_552_ = l_Lean_Markdown_InlineCursor_drop1(v_s_532_, v___x_551_);
v_cur_533_ = v___x_552_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_566_; 
lean_inc(v_stopPos_537_);
lean_inc(v_line_535_);
lean_inc_ref(v_source_534_);
lean_dec(v___y_539_);
v_isSharedCheck_566_ = !lean_is_exclusive(v_cur_533_);
if (v_isSharedCheck_566_ == 0)
{
lean_object* v_unused_567_; lean_object* v_unused_568_; lean_object* v_unused_569_; lean_object* v_unused_570_; 
v_unused_567_ = lean_ctor_get(v_cur_533_, 3);
lean_dec(v_unused_567_);
v_unused_568_ = lean_ctor_get(v_cur_533_, 2);
lean_dec(v_unused_568_);
v_unused_569_ = lean_ctor_get(v_cur_533_, 1);
lean_dec(v_unused_569_);
v_unused_570_ = lean_ctor_get(v_cur_533_, 0);
lean_dec(v_unused_570_);
v___x_561_ = v_cur_533_;
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
else
{
lean_dec(v_cur_533_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_564_; 
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 2, v_pos_540_);
v___x_564_ = v___x_561_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v_source_534_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v_line_535_);
lean_ctor_set(v_reuseFailAlloc_565_, 2, v_pos_540_);
lean_ctor_set(v_reuseFailAlloc_565_, 3, v_stopPos_537_);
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
else
{
lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_577_; 
lean_inc(v_stopPos_537_);
lean_inc(v_line_535_);
lean_inc_ref(v_source_534_);
lean_dec(v___y_539_);
v_isSharedCheck_577_ = !lean_is_exclusive(v_cur_533_);
if (v_isSharedCheck_577_ == 0)
{
lean_object* v_unused_578_; lean_object* v_unused_579_; lean_object* v_unused_580_; lean_object* v_unused_581_; 
v_unused_578_ = lean_ctor_get(v_cur_533_, 3);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_cur_533_, 2);
lean_dec(v_unused_579_);
v_unused_580_ = lean_ctor_get(v_cur_533_, 1);
lean_dec(v_unused_580_);
v_unused_581_ = lean_ctor_get(v_cur_533_, 0);
lean_dec(v_unused_581_);
v___x_572_ = v_cur_533_;
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_cur_533_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_575_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 2, v_pos_540_);
v___x_575_ = v___x_572_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_source_534_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_line_535_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_pos_540_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_stopPos_537_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0___boxed(lean_object* v_s_589_, lean_object* v_cur_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(v_s_589_, v_cur_590_);
lean_dec_ref(v_s_589_);
return v_res_591_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_592_; lean_object* v___x_593_; 
v___x_592_ = 39;
v___x_593_ = lean_box_uint32(v___x_592_);
return v___x_593_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0(void){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_594_ = lean_box(0);
v___x_595_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1;
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___x_594_);
return v___x_596_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_597_; lean_object* v___x_598_; 
v___x_597_ = 34;
v___x_598_ = lean_box_uint32(v___x_597_);
return v___x_598_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_599_ = lean_box(0);
v___x_600_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1;
v___x_601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
lean_ctor_set(v___x_601_, 1, v___x_599_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(lean_object* v_s_602_, lean_object* v_cur_603_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_602_, v_cur_603_);
if (lean_obj_tag(v___x_604_) == 0)
{
lean_object* v___x_605_; 
lean_dec_ref(v_cur_603_);
v___x_605_ = lean_box(0);
return v___x_605_;
}
else
{
lean_object* v_val_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_629_; 
v_val_606_ = lean_ctor_get(v___x_604_, 0);
v_isSharedCheck_629_ = !lean_is_exclusive(v___x_604_);
if (v_isSharedCheck_629_ == 0)
{
v___x_608_ = v___x_604_;
v_isShared_609_ = v_isSharedCheck_629_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_val_606_);
lean_dec(v___x_604_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_629_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
uint32_t v___x_610_; uint32_t v___x_611_; uint8_t v___x_612_; 
v___x_610_ = 34;
v___x_611_ = lean_unbox_uint32(v_val_606_);
v___x_612_ = lean_uint32_dec_eq(v___x_611_, v___x_610_);
if (v___x_612_ == 0)
{
uint32_t v___x_613_; uint32_t v___x_614_; uint8_t v___x_615_; 
v___x_613_ = 39;
v___x_614_ = lean_unbox_uint32(v_val_606_);
v___x_615_ = lean_uint32_dec_eq(v___x_614_, v___x_613_);
if (v___x_615_ == 0)
{
uint32_t v___x_616_; uint8_t v___x_617_; 
v___x_616_ = lean_unbox_uint32(v_val_606_);
lean_dec(v_val_606_);
v___x_617_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; 
lean_del_object(v___x_608_);
lean_dec_ref(v_cur_603_);
v___x_618_ = lean_box(0);
return v___x_618_;
}
else
{
lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_619_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(v_s_602_, v_cur_603_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 0, v___x_619_);
v___x_621_ = v___x_608_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_619_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
else
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
lean_del_object(v___x_608_);
lean_dec(v_val_606_);
v___x_623_ = l_Lean_Markdown_InlineCursor_drop1(v_s_602_, v_cur_603_);
v___x_624_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0);
v___x_625_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_602_, v___x_623_, v___x_624_);
return v___x_625_;
}
}
else
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
lean_del_object(v___x_608_);
lean_dec(v_val_606_);
v___x_626_ = l_Lean_Markdown_InlineCursor_drop1(v_s_602_, v_cur_603_);
v___x_627_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1);
v___x_628_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_602_, v___x_626_, v___x_627_);
return v___x_628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___boxed(lean_object* v_s_630_, lean_object* v_cur_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(v_s_630_, v_cur_631_);
lean_dec_ref(v_s_630_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(lean_object* v_s_633_, lean_object* v_q_634_, lean_object* v_lineEnd_635_){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_add(v_q_634_, v___x_636_);
v___x_638_ = lean_nat_dec_le(v___x_637_, v_lineEnd_635_);
lean_dec(v___x_637_);
if (v___x_638_ == 0)
{
return v_q_634_;
}
else
{
lean_object* v_str_639_; lean_object* v_startInclusive_640_; lean_object* v___x_641_; uint32_t v___x_642_; uint8_t v___x_643_; 
v_str_639_ = lean_ctor_get(v_s_633_, 0);
v_startInclusive_640_ = lean_ctor_get(v_s_633_, 1);
v___x_641_ = lean_nat_add(v_startInclusive_640_, v_q_634_);
v___x_642_ = lean_string_utf8_get_fast(v_str_639_, v___x_641_);
v___x_643_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar(v___x_642_);
if (v___x_643_ == 0)
{
lean_dec(v___x_641_);
return v_q_634_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; 
lean_dec(v_q_634_);
v___x_644_ = lean_string_utf8_next_fast(v_str_639_, v___x_641_);
lean_dec(v___x_641_);
v___x_645_ = lean_nat_sub(v___x_644_, v_startInclusive_640_);
v_q_634_ = v___x_645_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2___boxed(lean_object* v_s_647_, lean_object* v_q_648_, lean_object* v_lineEnd_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(v_s_647_, v_q_648_, v_lineEnd_649_);
lean_dec(v_lineEnd_649_);
lean_dec_ref(v_s_647_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(lean_object* v_s_651_, lean_object* v_cur_652_){
_start:
{
lean_object* v_source_653_; lean_object* v_line_654_; lean_object* v_startPos_655_; lean_object* v_stopPos_656_; lean_object* v___y_658_; lean_object* v___x_701_; uint8_t v___x_702_; 
v_source_653_ = lean_ctor_get(v_cur_652_, 0);
v_line_654_ = lean_ctor_get(v_cur_652_, 1);
v_startPos_655_ = lean_ctor_get(v_cur_652_, 2);
v_stopPos_656_ = lean_ctor_get(v_cur_652_, 3);
v___x_701_ = lean_array_get_size(v_source_653_);
v___x_702_ = lean_nat_dec_lt(v_line_654_, v___x_701_);
if (v___x_702_ == 0)
{
lean_inc(v_stopPos_656_);
v___y_658_ = v_stopPos_656_;
goto v___jp_657_;
}
else
{
lean_object* v___x_703_; lean_object* v_endExclusive_704_; lean_object* v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_703_ = lean_array_fget_borrowed(v_source_653_, v_line_654_);
v_endExclusive_704_ = lean_ctor_get(v___x_703_, 1);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_706_ = lean_nat_add(v_endExclusive_704_, v___x_705_);
v___x_707_ = lean_nat_dec_le(v___x_706_, v_stopPos_656_);
lean_dec(v___x_706_);
if (v___x_707_ == 0)
{
lean_inc(v_stopPos_656_);
v___y_658_ = v_stopPos_656_;
goto v___jp_657_;
}
else
{
lean_inc(v_endExclusive_704_);
v___y_658_ = v_endExclusive_704_;
goto v___jp_657_;
}
}
v___jp_657_:
{
lean_object* v_pos_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
lean_inc(v_startPos_655_);
v_pos_659_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(v_s_651_, v_startPos_655_, v___y_658_);
v___x_660_ = lean_unsigned_to_nat(1u);
v___x_661_ = lean_nat_add(v_pos_659_, v___x_660_);
v___x_662_ = lean_nat_dec_le(v___x_661_, v___y_658_);
lean_dec(v___x_661_);
if (v___x_662_ == 0)
{
uint8_t v_decide_663_; 
v_decide_663_ = lean_nat_dec_eq(v___y_658_, v_stopPos_656_);
if (v_decide_663_ == 0)
{
lean_object* v___x_664_; 
lean_dec(v_pos_659_);
v___x_664_ = l_String_Slice_Pos_prev_x3f(v_s_651_, v___y_658_);
lean_dec(v___y_658_);
if (lean_obj_tag(v___x_664_) == 0)
{
return v_cur_652_;
}
else
{
lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_674_; 
lean_inc(v_stopPos_656_);
lean_inc(v_line_654_);
lean_inc_ref(v_source_653_);
v_isSharedCheck_674_ = !lean_is_exclusive(v_cur_652_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; lean_object* v_unused_676_; lean_object* v_unused_677_; lean_object* v_unused_678_; 
v_unused_675_ = lean_ctor_get(v_cur_652_, 3);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_cur_652_, 2);
lean_dec(v_unused_676_);
v_unused_677_ = lean_ctor_get(v_cur_652_, 1);
lean_dec(v_unused_677_);
v_unused_678_ = lean_ctor_get(v_cur_652_, 0);
lean_dec(v_unused_678_);
v___x_666_ = v_cur_652_;
v_isShared_667_ = v_isSharedCheck_674_;
goto v_resetjp_665_;
}
else
{
lean_dec(v_cur_652_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_674_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v_val_668_; lean_object* v___x_670_; 
v_val_668_ = lean_ctor_get(v___x_664_, 0);
lean_inc(v_val_668_);
lean_dec_ref_known(v___x_664_, 1);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 2, v_val_668_);
v___x_670_ = v___x_666_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_source_653_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_line_654_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_val_668_);
lean_ctor_set(v_reuseFailAlloc_673_, 3, v_stopPos_656_);
v___x_670_ = v_reuseFailAlloc_673_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_671_; 
v___x_671_ = l_Lean_Markdown_InlineCursor_drop1(v_s_651_, v___x_670_);
v_cur_652_ = v___x_671_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_685_; 
lean_inc(v_stopPos_656_);
lean_inc(v_line_654_);
lean_inc_ref(v_source_653_);
lean_dec(v___y_658_);
v_isSharedCheck_685_ = !lean_is_exclusive(v_cur_652_);
if (v_isSharedCheck_685_ == 0)
{
lean_object* v_unused_686_; lean_object* v_unused_687_; lean_object* v_unused_688_; lean_object* v_unused_689_; 
v_unused_686_ = lean_ctor_get(v_cur_652_, 3);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_cur_652_, 2);
lean_dec(v_unused_687_);
v_unused_688_ = lean_ctor_get(v_cur_652_, 1);
lean_dec(v_unused_688_);
v_unused_689_ = lean_ctor_get(v_cur_652_, 0);
lean_dec(v_unused_689_);
v___x_680_ = v_cur_652_;
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
else
{
lean_dec(v_cur_652_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 2, v_pos_659_);
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_source_653_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_line_654_);
lean_ctor_set(v_reuseFailAlloc_684_, 2, v_pos_659_);
lean_ctor_set(v_reuseFailAlloc_684_, 3, v_stopPos_656_);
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
else
{
lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_696_; 
lean_inc(v_stopPos_656_);
lean_inc(v_line_654_);
lean_inc_ref(v_source_653_);
lean_dec(v___y_658_);
v_isSharedCheck_696_ = !lean_is_exclusive(v_cur_652_);
if (v_isSharedCheck_696_ == 0)
{
lean_object* v_unused_697_; lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; 
v_unused_697_ = lean_ctor_get(v_cur_652_, 3);
lean_dec(v_unused_697_);
v_unused_698_ = lean_ctor_get(v_cur_652_, 2);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_cur_652_, 1);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_cur_652_, 0);
lean_dec(v_unused_700_);
v___x_691_ = v_cur_652_;
v_isShared_692_ = v_isSharedCheck_696_;
goto v_resetjp_690_;
}
else
{
lean_dec(v_cur_652_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_696_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v___x_694_; 
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 2, v_pos_659_);
v___x_694_ = v___x_691_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_source_653_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v_line_654_);
lean_ctor_set(v_reuseFailAlloc_695_, 2, v_pos_659_);
lean_ctor_set(v_reuseFailAlloc_695_, 3, v_stopPos_656_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1___boxed(lean_object* v_s_708_, lean_object* v_cur_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(v_s_708_, v_cur_709_);
lean_dec_ref(v_s_708_);
return v_res_710_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1;
v___x_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_713_; lean_object* v___x_714_; 
v___x_713_ = 47;
v___x_714_ = lean_box_uint32(v___x_713_);
return v___x_714_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1;
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v___x_715_);
return v___x_716_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_717_; lean_object* v___x_718_; 
v___x_717_ = 61;
v___x_718_ = lean_box_uint32(v___x_717_);
return v___x_718_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1;
v___x_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(lean_object* v_s_721_, lean_object* v_a_722_){
_start:
{
lean_object* v_snd_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_767_; 
v_snd_723_ = lean_ctor_get(v_a_722_, 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v_a_722_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; 
v_unused_768_ = lean_ctor_get(v_a_722_, 0);
lean_dec(v_unused_768_);
v___x_725_ = v_a_722_;
v_isShared_726_ = v_isSharedCheck_767_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_snd_723_);
lean_dec(v_a_722_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_767_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___y_728_; lean_object* v___x_739_; lean_object* v_startPos_745_; lean_object* v_startPos_746_; uint8_t v_decide_747_; 
lean_inc(v_snd_723_);
v___x_739_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_721_, v_snd_723_);
v_startPos_745_ = lean_ctor_get(v___x_739_, 2);
v_startPos_746_ = lean_ctor_get(v_snd_723_, 2);
v_decide_747_ = lean_nat_dec_eq(v_startPos_745_, v_startPos_746_);
if (v_decide_747_ == 0)
{
lean_object* v___x_748_; 
v___x_748_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_721_, v___x_739_);
if (lean_obj_tag(v___x_748_) == 0)
{
goto v___jp_740_;
}
else
{
lean_object* v_val_749_; uint32_t v___x_750_; uint8_t v___x_751_; 
v_val_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_val_749_);
lean_dec_ref_known(v___x_748_, 1);
v___x_750_ = lean_unbox_uint32(v_val_749_);
lean_dec(v_val_749_);
v___x_751_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart(v___x_750_);
if (v___x_751_ == 0)
{
goto v___jp_740_;
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; uint8_t v___x_758_; 
lean_del_object(v___x_725_);
lean_dec(v_snd_723_);
v___x_752_ = lean_box(0);
v___x_753_ = l_Lean_Markdown_InlineCursor_drop1(v_s_721_, v___x_739_);
v___x_754_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(v_s_721_, v___x_753_);
lean_inc_ref(v___x_754_);
v___x_755_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_721_, v___x_754_);
v___x_756_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_721_, v___x_755_);
v___x_757_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2);
v___x_758_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_756_, v___x_757_);
lean_dec(v___x_756_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; 
lean_dec_ref(v___x_755_);
v___x_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_752_);
lean_ctor_set(v___x_759_, 1, v___x_754_);
v_a_722_ = v___x_759_;
goto _start;
}
else
{
lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
lean_dec_ref(v___x_754_);
v___x_761_ = l_Lean_Markdown_InlineCursor_drop1(v_s_721_, v___x_755_);
v___x_762_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_721_, v___x_761_);
v___x_763_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(v_s_721_, v___x_762_);
if (lean_obj_tag(v___x_763_) == 0)
{
return v___x_752_;
}
else
{
lean_object* v_val_764_; lean_object* v___x_765_; 
v_val_764_ = lean_ctor_get(v___x_763_, 0);
lean_inc(v_val_764_);
lean_dec_ref_known(v___x_763_, 1);
v___x_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_752_);
lean_ctor_set(v___x_765_, 1, v_val_764_);
v_a_722_ = v___x_765_;
goto _start;
}
}
}
}
}
else
{
goto v___jp_740_;
}
v___jp_727_:
{
lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_729_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_721_, v___y_728_);
v___x_730_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_731_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; 
lean_dec_ref(v___y_728_);
lean_del_object(v___x_725_);
lean_dec(v_snd_723_);
v___x_732_ = lean_box(0);
return v___x_732_;
}
else
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_736_; 
v___x_733_ = l_Lean_Markdown_InlineCursor_drop1(v_s_721_, v___y_728_);
v___x_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 0, v___x_734_);
v___x_736_ = v___x_725_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_snd_723_);
v___x_736_ = v_reuseFailAlloc_738_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_737_; 
v___x_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
return v___x_737_;
}
}
}
v___jp_740_:
{
lean_object* v___x_741_; lean_object* v___x_742_; uint8_t v___x_743_; 
v___x_741_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_721_, v___x_739_);
v___x_742_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1);
v___x_743_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_741_, v___x_742_);
lean_dec(v___x_741_);
if (v___x_743_ == 0)
{
v___y_728_ = v___x_739_;
goto v___jp_727_;
}
else
{
lean_object* v___x_744_; 
v___x_744_ = l_Lean_Markdown_InlineCursor_drop1(v_s_721_, v___x_739_);
v___y_728_ = v___x_744_;
goto v___jp_727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___boxed(lean_object* v_s_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_769_, v_a_770_);
lean_dec_ref(v_s_769_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(lean_object* v_s_772_, lean_object* v_q_773_, lean_object* v_lineEnd_774_){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_775_ = lean_unsigned_to_nat(1u);
v___x_776_ = lean_nat_add(v_q_773_, v___x_775_);
v___x_777_ = lean_nat_dec_le(v___x_776_, v_lineEnd_774_);
lean_dec(v___x_776_);
if (v___x_777_ == 0)
{
return v_q_773_;
}
else
{
lean_object* v_str_778_; lean_object* v_startInclusive_779_; lean_object* v___x_780_; uint32_t v___x_781_; uint8_t v___x_782_; 
v_str_778_ = lean_ctor_get(v_s_772_, 0);
v_startInclusive_779_ = lean_ctor_get(v_s_772_, 1);
v___x_780_ = lean_nat_add(v_startInclusive_779_, v_q_773_);
v___x_781_ = lean_string_utf8_get_fast(v_str_778_, v___x_780_);
v___x_782_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar(v___x_781_);
if (v___x_782_ == 0)
{
lean_dec(v___x_780_);
return v_q_773_;
}
else
{
lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec(v_q_773_);
v___x_783_ = lean_string_utf8_next_fast(v_str_778_, v___x_780_);
lean_dec(v___x_780_);
v___x_784_ = lean_nat_sub(v___x_783_, v_startInclusive_779_);
v_q_773_ = v___x_784_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0___boxed(lean_object* v_s_786_, lean_object* v_q_787_, lean_object* v_lineEnd_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(v_s_786_, v_q_787_, v_lineEnd_788_);
lean_dec(v_lineEnd_788_);
lean_dec_ref(v_s_786_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(lean_object* v_s_790_, lean_object* v_cur_791_){
_start:
{
lean_object* v_source_792_; lean_object* v_line_793_; lean_object* v_startPos_794_; lean_object* v_stopPos_795_; lean_object* v___y_797_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_source_792_ = lean_ctor_get(v_cur_791_, 0);
v_line_793_ = lean_ctor_get(v_cur_791_, 1);
v_startPos_794_ = lean_ctor_get(v_cur_791_, 2);
v_stopPos_795_ = lean_ctor_get(v_cur_791_, 3);
v___x_840_ = lean_array_get_size(v_source_792_);
v___x_841_ = lean_nat_dec_lt(v_line_793_, v___x_840_);
if (v___x_841_ == 0)
{
lean_inc(v_stopPos_795_);
v___y_797_ = v_stopPos_795_;
goto v___jp_796_;
}
else
{
lean_object* v___x_842_; lean_object* v_endExclusive_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; 
v___x_842_ = lean_array_fget_borrowed(v_source_792_, v_line_793_);
v_endExclusive_843_ = lean_ctor_get(v___x_842_, 1);
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = lean_nat_add(v_endExclusive_843_, v___x_844_);
v___x_846_ = lean_nat_dec_le(v___x_845_, v_stopPos_795_);
lean_dec(v___x_845_);
if (v___x_846_ == 0)
{
lean_inc(v_stopPos_795_);
v___y_797_ = v_stopPos_795_;
goto v___jp_796_;
}
else
{
lean_inc(v_endExclusive_843_);
v___y_797_ = v_endExclusive_843_;
goto v___jp_796_;
}
}
v___jp_796_:
{
lean_object* v_pos_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
lean_inc(v_startPos_794_);
v_pos_798_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(v_s_790_, v_startPos_794_, v___y_797_);
v___x_799_ = lean_unsigned_to_nat(1u);
v___x_800_ = lean_nat_add(v_pos_798_, v___x_799_);
v___x_801_ = lean_nat_dec_le(v___x_800_, v___y_797_);
lean_dec(v___x_800_);
if (v___x_801_ == 0)
{
uint8_t v_decide_802_; 
v_decide_802_ = lean_nat_dec_eq(v___y_797_, v_stopPos_795_);
if (v_decide_802_ == 0)
{
lean_object* v___x_803_; 
lean_dec(v_pos_798_);
v___x_803_ = l_String_Slice_Pos_prev_x3f(v_s_790_, v___y_797_);
lean_dec(v___y_797_);
if (lean_obj_tag(v___x_803_) == 0)
{
return v_cur_791_;
}
else
{
lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_813_; 
lean_inc(v_stopPos_795_);
lean_inc(v_line_793_);
lean_inc_ref(v_source_792_);
v_isSharedCheck_813_ = !lean_is_exclusive(v_cur_791_);
if (v_isSharedCheck_813_ == 0)
{
lean_object* v_unused_814_; lean_object* v_unused_815_; lean_object* v_unused_816_; lean_object* v_unused_817_; 
v_unused_814_ = lean_ctor_get(v_cur_791_, 3);
lean_dec(v_unused_814_);
v_unused_815_ = lean_ctor_get(v_cur_791_, 2);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_cur_791_, 1);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_cur_791_, 0);
lean_dec(v_unused_817_);
v___x_805_ = v_cur_791_;
v_isShared_806_ = v_isSharedCheck_813_;
goto v_resetjp_804_;
}
else
{
lean_dec(v_cur_791_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_813_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v_val_807_; lean_object* v___x_809_; 
v_val_807_ = lean_ctor_get(v___x_803_, 0);
lean_inc(v_val_807_);
lean_dec_ref_known(v___x_803_, 1);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 2, v_val_807_);
v___x_809_ = v___x_805_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_source_792_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_line_793_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v_val_807_);
lean_ctor_set(v_reuseFailAlloc_812_, 3, v_stopPos_795_);
v___x_809_ = v_reuseFailAlloc_812_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
lean_object* v___x_810_; 
v___x_810_ = l_Lean_Markdown_InlineCursor_drop1(v_s_790_, v___x_809_);
v_cur_791_ = v___x_810_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_824_; 
lean_inc(v_stopPos_795_);
lean_inc(v_line_793_);
lean_inc_ref(v_source_792_);
lean_dec(v___y_797_);
v_isSharedCheck_824_ = !lean_is_exclusive(v_cur_791_);
if (v_isSharedCheck_824_ == 0)
{
lean_object* v_unused_825_; lean_object* v_unused_826_; lean_object* v_unused_827_; lean_object* v_unused_828_; 
v_unused_825_ = lean_ctor_get(v_cur_791_, 3);
lean_dec(v_unused_825_);
v_unused_826_ = lean_ctor_get(v_cur_791_, 2);
lean_dec(v_unused_826_);
v_unused_827_ = lean_ctor_get(v_cur_791_, 1);
lean_dec(v_unused_827_);
v_unused_828_ = lean_ctor_get(v_cur_791_, 0);
lean_dec(v_unused_828_);
v___x_819_ = v_cur_791_;
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
else
{
lean_dec(v_cur_791_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 2, v_pos_798_);
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_source_792_);
lean_ctor_set(v_reuseFailAlloc_823_, 1, v_line_793_);
lean_ctor_set(v_reuseFailAlloc_823_, 2, v_pos_798_);
lean_ctor_set(v_reuseFailAlloc_823_, 3, v_stopPos_795_);
v___x_822_ = v_reuseFailAlloc_823_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
return v___x_822_;
}
}
}
}
else
{
lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_835_; 
lean_inc(v_stopPos_795_);
lean_inc(v_line_793_);
lean_inc_ref(v_source_792_);
lean_dec(v___y_797_);
v_isSharedCheck_835_ = !lean_is_exclusive(v_cur_791_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; lean_object* v_unused_837_; lean_object* v_unused_838_; lean_object* v_unused_839_; 
v_unused_836_ = lean_ctor_get(v_cur_791_, 3);
lean_dec(v_unused_836_);
v_unused_837_ = lean_ctor_get(v_cur_791_, 2);
lean_dec(v_unused_837_);
v_unused_838_ = lean_ctor_get(v_cur_791_, 1);
lean_dec(v_unused_838_);
v_unused_839_ = lean_ctor_get(v_cur_791_, 0);
lean_dec(v_unused_839_);
v___x_830_ = v_cur_791_;
v_isShared_831_ = v_isSharedCheck_835_;
goto v_resetjp_829_;
}
else
{
lean_dec(v_cur_791_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_835_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_833_; 
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 2, v_pos_798_);
v___x_833_ = v___x_830_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_source_792_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_line_793_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_pos_798_);
lean_ctor_set(v_reuseFailAlloc_834_, 3, v_stopPos_795_);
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
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0___boxed(lean_object* v_s_847_, lean_object* v_cur_848_){
_start:
{
lean_object* v_res_849_; 
v_res_849_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_847_, v_cur_848_);
lean_dec_ref(v_s_847_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f(lean_object* v_s_850_, lean_object* v_cur_851_){
_start:
{
lean_object* v___x_852_; lean_object* v_cur_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_852_ = l_Lean_Markdown_InlineCursor_drop1(v_s_850_, v_cur_851_);
v_cur_853_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_850_, v___x_852_);
v___x_854_ = lean_box(0);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
lean_ctor_set(v___x_855_, 1, v_cur_853_);
v___x_856_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_850_, v___x_855_);
if (lean_obj_tag(v___x_856_) == 0)
{
return v___x_854_;
}
else
{
lean_object* v_val_857_; lean_object* v_fst_858_; 
v_val_857_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_val_857_);
lean_dec_ref_known(v___x_856_, 1);
v_fst_858_ = lean_ctor_get(v_val_857_, 0);
lean_inc(v_fst_858_);
lean_dec(v_val_857_);
if (lean_obj_tag(v_fst_858_) == 0)
{
return v___x_854_;
}
else
{
return v_fst_858_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f___boxed(lean_object* v_s_859_, lean_object* v_cur_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Lean_Markdown_parseOpenTag_x3f(v_s_859_, v_cur_860_);
lean_dec_ref(v_s_859_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2(lean_object* v_s_862_, lean_object* v_inst_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_862_, v_a_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___boxed(lean_object* v_s_866_, lean_object* v_inst_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2(v_s_866_, v_inst_867_, v_a_868_);
lean_dec_ref(v_s_866_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f(lean_object* v_s_870_, lean_object* v_cur_871_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_870_, v_cur_871_);
if (lean_obj_tag(v___x_882_) == 0)
{
lean_object* v___x_883_; 
lean_dec_ref(v_cur_871_);
v___x_883_ = lean_box(0);
return v___x_883_;
}
else
{
lean_object* v_val_884_; uint32_t v___x_894_; uint32_t v___x_895_; uint8_t v___x_896_; 
v_val_884_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_val_884_);
lean_dec_ref_known(v___x_882_, 1);
v___x_894_ = 65;
v___x_895_ = lean_unbox_uint32(v_val_884_);
v___x_896_ = lean_uint32_dec_le(v___x_894_, v___x_895_);
if (v___x_896_ == 0)
{
goto v___jp_885_;
}
else
{
uint32_t v___x_897_; uint32_t v___x_898_; uint8_t v___x_899_; 
v___x_897_ = 90;
v___x_898_ = lean_unbox_uint32(v_val_884_);
v___x_899_ = lean_uint32_dec_le(v___x_898_, v___x_897_);
if (v___x_899_ == 0)
{
goto v___jp_885_;
}
else
{
lean_dec(v_val_884_);
goto v___jp_872_;
}
}
v___jp_885_:
{
uint32_t v___x_886_; uint32_t v___x_887_; uint8_t v___x_888_; 
v___x_886_ = 97;
v___x_887_ = lean_unbox_uint32(v_val_884_);
v___x_888_ = lean_uint32_dec_le(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
lean_dec(v_val_884_);
lean_dec_ref(v_cur_871_);
v___x_889_ = lean_box(0);
return v___x_889_;
}
else
{
uint32_t v___x_890_; uint32_t v___x_891_; uint8_t v___x_892_; 
v___x_890_ = 122;
v___x_891_ = lean_unbox_uint32(v_val_884_);
lean_dec(v_val_884_);
v___x_892_ = lean_uint32_dec_le(v___x_891_, v___x_890_);
if (v___x_892_ == 0)
{
lean_object* v___x_893_; 
lean_dec_ref(v_cur_871_);
v___x_893_ = lean_box(0);
return v___x_893_;
}
else
{
goto v___jp_872_;
}
}
}
}
v___jp_872_:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_873_ = l_Lean_Markdown_InlineCursor_drop1(v_s_870_, v_cur_871_);
v___x_874_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_870_, v___x_873_);
v___x_875_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_870_, v___x_874_);
v___x_876_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_870_, v___x_875_);
v___x_877_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_878_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_876_, v___x_877_);
lean_dec(v___x_876_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; 
lean_dec_ref(v___x_875_);
v___x_879_ = lean_box(0);
return v___x_879_;
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = l_Lean_Markdown_InlineCursor_drop1(v_s_870_, v___x_875_);
v___x_881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
return v___x_881_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f___boxed(lean_object* v_s_900_, lean_object* v_cur_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_Lean_Markdown_parseClosingTag_x3f(v_s_900_, v_cur_901_);
lean_dec_ref(v_s_900_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f(lean_object* v_s_903_, lean_object* v_cur_904_, lean_object* v_a_905_){
_start:
{
uint8_t v___x_906_; lean_object* v___x_907_; 
v___x_906_ = 1;
v___x_907_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_903_, v_cur_904_, v___x_906_, v_a_905_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f___boxed(lean_object* v_s_908_, lean_object* v_cur_909_, lean_object* v_a_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l_Lean_Markdown_parseProcessingInstruction_x3f(v_s_908_, v_cur_909_, v_a_910_);
lean_dec_ref(v_s_908_);
return v_res_911_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0(void){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_912_ = lean_box(0);
v___x_913_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_ctor_set(v___x_914_, 1, v___x_912_);
return v___x_914_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_915_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0);
v___x_916_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v___x_915_);
return v___x_917_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_918_; lean_object* v___x_919_; 
v___x_918_ = 91;
v___x_919_ = lean_box_uint32(v___x_918_);
return v___x_919_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_920_ = lean_box(0);
v___x_921_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1;
v___x_922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
lean_ctor_set(v___x_922_, 1, v___x_920_);
return v___x_922_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1(void){
_start:
{
uint32_t v___x_923_; lean_object* v___x_924_; 
v___x_923_ = 65;
v___x_924_ = lean_box_uint32(v___x_923_);
return v___x_924_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_925_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2);
v___x_926_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1;
v___x_927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
lean_ctor_set(v___x_927_, 1, v___x_925_);
return v___x_927_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1(void){
_start:
{
uint32_t v___x_928_; lean_object* v___x_929_; 
v___x_928_ = 84;
v___x_929_ = lean_box_uint32(v___x_928_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_930_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3);
v___x_931_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1;
v___x_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v___x_930_);
return v___x_932_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5(void){
_start:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_933_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4);
v___x_934_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1;
v___x_935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
lean_ctor_set(v___x_935_, 1, v___x_933_);
return v___x_935_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1(void){
_start:
{
uint32_t v___x_936_; lean_object* v___x_937_; 
v___x_936_ = 68;
v___x_937_ = lean_box_uint32(v___x_936_);
return v___x_937_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_938_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5);
v___x_939_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1;
v___x_940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
lean_ctor_set(v___x_940_, 1, v___x_938_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1(void){
_start:
{
uint32_t v___x_941_; lean_object* v___x_942_; 
v___x_941_ = 67;
v___x_942_ = lean_box_uint32(v___x_941_);
return v___x_942_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7(void){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6);
v___x_944_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1;
v___x_945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
lean_ctor_set(v___x_945_, 1, v___x_943_);
return v___x_945_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8(void){
_start:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_946_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7);
v___x_947_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1;
v___x_948_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_947_);
lean_ctor_set(v___x_948_, 1, v___x_946_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f(lean_object* v_s_949_, lean_object* v_cur_950_, lean_object* v_a_951_){
_start:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1);
lean_inc_ref(v_cur_950_);
v___x_957_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_949_, v_cur_950_, v___x_956_);
if (lean_obj_tag(v___x_957_) == 0)
{
uint32_t v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_958_ = 65;
v___x_959_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8);
lean_inc_ref(v_cur_950_);
v___x_960_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_949_, v_cur_950_, v___x_959_);
if (lean_obj_tag(v___x_960_) == 0)
{
lean_object* v___x_961_; 
v___x_961_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_949_, v_cur_950_);
if (lean_obj_tag(v___x_961_) == 0)
{
lean_object* v___x_962_; 
lean_dec_ref(v_cur_950_);
v___x_962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_960_);
lean_ctor_set(v___x_962_, 1, v_a_951_);
return v___x_962_;
}
else
{
lean_object* v_val_963_; uint32_t v___x_973_; uint8_t v___x_974_; 
v_val_963_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_val_963_);
lean_dec_ref_known(v___x_961_, 1);
v___x_973_ = lean_unbox_uint32(v_val_963_);
v___x_974_ = lean_uint32_dec_le(v___x_958_, v___x_973_);
if (v___x_974_ == 0)
{
goto v___jp_964_;
}
else
{
uint32_t v___x_975_; uint32_t v___x_976_; uint8_t v___x_977_; 
v___x_975_ = 90;
v___x_976_ = lean_unbox_uint32(v_val_963_);
v___x_977_ = lean_uint32_dec_le(v___x_976_, v___x_975_);
if (v___x_977_ == 0)
{
goto v___jp_964_;
}
else
{
lean_dec(v_val_963_);
goto v___jp_952_;
}
}
v___jp_964_:
{
uint32_t v___x_965_; uint32_t v___x_966_; uint8_t v___x_967_; 
v___x_965_ = 97;
v___x_966_ = lean_unbox_uint32(v_val_963_);
v___x_967_ = lean_uint32_dec_le(v___x_965_, v___x_966_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; 
lean_dec(v_val_963_);
lean_dec_ref(v_cur_950_);
v___x_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_960_);
lean_ctor_set(v___x_968_, 1, v_a_951_);
return v___x_968_;
}
else
{
uint32_t v___x_969_; uint32_t v___x_970_; uint8_t v___x_971_; 
v___x_969_ = 122;
v___x_970_ = lean_unbox_uint32(v_val_963_);
lean_dec(v_val_963_);
v___x_971_ = lean_uint32_dec_le(v___x_970_, v___x_969_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; 
lean_dec_ref(v_cur_950_);
v___x_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_960_);
lean_ctor_set(v___x_972_, 1, v_a_951_);
return v___x_972_;
}
else
{
goto v___jp_952_;
}
}
}
}
}
else
{
lean_object* v_val_978_; uint8_t v___x_979_; lean_object* v___x_980_; 
lean_dec_ref(v_cur_950_);
v_val_978_ = lean_ctor_get(v___x_960_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_960_, 1);
v___x_979_ = 2;
v___x_980_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_949_, v_val_978_, v___x_979_, v_a_951_);
return v___x_980_;
}
}
else
{
lean_object* v_val_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_998_; 
lean_dec_ref(v_cur_950_);
v_val_981_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_998_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_998_ == 0)
{
v___x_983_ = v___x_957_;
v_isShared_984_ = v_isSharedCheck_998_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_val_981_);
lean_dec(v___x_957_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_998_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_985_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_949_, v_val_981_);
v___x_986_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_987_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_985_, v___x_986_);
lean_dec(v___x_985_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; lean_object* v___x_989_; 
lean_del_object(v___x_983_);
v___x_988_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1);
lean_inc(v_val_981_);
v___x_989_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_949_, v_val_981_, v___x_988_);
if (lean_obj_tag(v___x_989_) == 0)
{
uint8_t v___x_990_; lean_object* v___x_991_; 
v___x_990_ = 0;
v___x_991_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_949_, v_val_981_, v___x_990_, v_a_951_);
return v___x_991_;
}
else
{
lean_object* v___x_992_; 
lean_dec(v_val_981_);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_989_);
lean_ctor_set(v___x_992_, 1, v_a_951_);
return v___x_992_;
}
}
else
{
lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_993_ = l_Lean_Markdown_InlineCursor_drop1(v_s_949_, v_val_981_);
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 0, v___x_993_);
v___x_995_ = v___x_983_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_993_);
v___x_995_ = v_reuseFailAlloc_997_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_996_; 
v___x_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
lean_ctor_set(v___x_996_, 1, v_a_951_);
return v___x_996_;
}
}
}
}
v___jp_952_:
{
lean_object* v___x_953_; uint8_t v___x_954_; lean_object* v___x_955_; 
v___x_953_ = l_Lean_Markdown_InlineCursor_drop1(v_s_949_, v_cur_950_);
v___x_954_ = 3;
v___x_955_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_949_, v___x_953_, v___x_954_, v_a_951_);
return v___x_955_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___boxed(lean_object* v_s_999_, lean_object* v_cur_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Lean_Markdown_parseMarkupDeclaration_x3f(v_s_999_, v_cur_1000_, v_a_1001_);
lean_dec_ref(v_s_999_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(lean_object* v_s_1007_, lean_object* v_input_1008_, uint8_t v_ignoreCase_1009_, lean_object* v___x_1010_, lean_object* v_needle_1011_, lean_object* v_a_1012_, lean_object* v_b_1013_){
_start:
{
uint8_t v_decide_1014_; 
v_decide_1014_ = lean_nat_dec_eq(v_a_1012_, v___x_1010_);
if (v_decide_1014_ == 0)
{
lean_object* v_snd_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1054_; 
v_snd_1015_ = lean_ctor_get(v_b_1013_, 1);
v_isSharedCheck_1054_ = !lean_is_exclusive(v_b_1013_);
if (v_isSharedCheck_1054_ == 0)
{
lean_object* v_unused_1055_; 
v_unused_1055_ = lean_ctor_get(v_b_1013_, 0);
lean_dec(v_unused_1055_);
v___x_1017_ = v_b_1013_;
v_isShared_1018_ = v_isSharedCheck_1054_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_snd_1015_);
lean_dec(v_b_1013_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1054_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v_endExclusive_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v_endExclusive_1019_ = lean_ctor_get(v_input_1008_, 1);
v___x_1020_ = lean_unsigned_to_nat(1u);
v___x_1021_ = lean_nat_add(v_snd_1015_, v___x_1020_);
v___x_1022_ = lean_nat_dec_le(v___x_1021_, v_endExclusive_1019_);
lean_dec(v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; lean_object* v___x_1025_; 
lean_dec(v_a_1012_);
v___x_1023_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__0));
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 0, v___x_1023_);
v___x_1025_ = v___x_1017_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1023_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_snd_1015_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
else
{
lean_object* v_str_1027_; lean_object* v_startInclusive_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint32_t v___x_1031_; uint32_t v___y_1033_; lean_object* v___x_1046_; uint32_t v___x_1047_; 
v_str_1027_ = lean_ctor_get(v_s_1007_, 0);
v_startInclusive_1028_ = lean_ctor_get(v_s_1007_, 1);
v___x_1029_ = lean_box(0);
v___x_1030_ = lean_string_utf8_next_fast(v_needle_1011_, v_a_1012_);
v___x_1031_ = lean_string_utf8_get_fast(v_needle_1011_, v_a_1012_);
lean_dec(v_a_1012_);
v___x_1046_ = lean_nat_add(v_startInclusive_1028_, v_snd_1015_);
v___x_1047_ = lean_string_utf8_get_fast(v_str_1027_, v___x_1046_);
lean_dec(v___x_1046_);
if (v_ignoreCase_1009_ == 0)
{
v___y_1033_ = v___x_1047_;
goto v___jp_1032_;
}
else
{
uint32_t v___x_1048_; uint8_t v___x_1049_; 
v___x_1048_ = 65;
v___x_1049_ = lean_uint32_dec_le(v___x_1048_, v___x_1047_);
if (v___x_1049_ == 0)
{
v___y_1033_ = v___x_1047_;
goto v___jp_1032_;
}
else
{
uint32_t v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = 90;
v___x_1051_ = lean_uint32_dec_le(v___x_1047_, v___x_1050_);
if (v___x_1051_ == 0)
{
v___y_1033_ = v___x_1047_;
goto v___jp_1032_;
}
else
{
uint32_t v___x_1052_; uint32_t v___x_1053_; 
v___x_1052_ = 32;
v___x_1053_ = lean_uint32_add(v___x_1047_, v___x_1052_);
v___y_1033_ = v___x_1053_;
goto v___jp_1032_;
}
}
}
v___jp_1032_:
{
uint8_t v___x_1034_; 
v___x_1034_ = lean_uint32_dec_eq(v___y_1033_, v___x_1031_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1035_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__1));
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 0, v___x_1035_);
v___x_1037_ = v___x_1017_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_snd_1015_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
else
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___x_1039_ = lean_nat_add(v_startInclusive_1028_, v_snd_1015_);
lean_dec(v_snd_1015_);
v___x_1040_ = lean_string_utf8_next_fast(v_str_1027_, v___x_1039_);
lean_dec(v___x_1039_);
v___x_1041_ = lean_nat_sub(v___x_1040_, v_startInclusive_1028_);
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 1, v___x_1041_);
lean_ctor_set(v___x_1017_, 0, v___x_1029_);
v___x_1043_ = v___x_1017_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
v_a_1012_ = v___x_1030_;
v_b_1013_ = v___x_1043_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec(v_a_1012_);
return v_b_1013_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___boxed(lean_object* v_s_1056_, lean_object* v_input_1057_, lean_object* v_ignoreCase_1058_, lean_object* v___x_1059_, lean_object* v_needle_1060_, lean_object* v_a_1061_, lean_object* v_b_1062_){
_start:
{
uint8_t v_ignoreCase_boxed_1063_; lean_object* v_res_1064_; 
v_ignoreCase_boxed_1063_ = lean_unbox(v_ignoreCase_1058_);
v_res_1064_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1056_, v_input_1057_, v_ignoreCase_boxed_1063_, v___x_1059_, v_needle_1060_, v_a_1061_, v_b_1062_);
lean_dec_ref(v_needle_1060_);
lean_dec(v___x_1059_);
lean_dec_ref(v_input_1057_);
lean_dec_ref(v_s_1056_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(lean_object* v_s_1065_, lean_object* v_input_1066_, lean_object* v_p_1067_, lean_object* v_needle_1068_, uint8_t v_ignoreCase_1069_){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v_fst_1075_; 
v___x_1070_ = lean_string_utf8_byte_size(v_needle_1068_);
v___x_1071_ = lean_box(0);
v___x_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
lean_ctor_set(v___x_1072_, 1, v_p_1067_);
v___x_1073_ = lean_unsigned_to_nat(0u);
v___x_1074_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1065_, v_input_1066_, v_ignoreCase_1069_, v___x_1070_, v_needle_1068_, v___x_1073_, v___x_1072_);
v_fst_1075_ = lean_ctor_get(v___x_1074_, 0);
if (lean_obj_tag(v_fst_1075_) == 0)
{
lean_object* v_snd_1076_; lean_object* v___x_1077_; 
v_snd_1076_ = lean_ctor_get(v___x_1074_, 1);
lean_inc(v_snd_1076_);
lean_dec_ref(v___x_1074_);
v___x_1077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1077_, 0, v_snd_1076_);
return v___x_1077_;
}
else
{
lean_object* v_val_1078_; 
lean_inc_ref(v_fst_1075_);
lean_dec_ref(v___x_1074_);
v_val_1078_ = lean_ctor_get(v_fst_1075_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v_fst_1075_, 1);
return v_val_1078_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f___boxed(lean_object* v_s_1079_, lean_object* v_input_1080_, lean_object* v_p_1081_, lean_object* v_needle_1082_, lean_object* v_ignoreCase_1083_){
_start:
{
uint8_t v_ignoreCase_boxed_1084_; lean_object* v_res_1085_; 
v_ignoreCase_boxed_1084_ = lean_unbox(v_ignoreCase_1083_);
v_res_1085_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1079_, v_input_1080_, v_p_1081_, v_needle_1082_, v_ignoreCase_boxed_1084_);
lean_dec_ref(v_needle_1082_);
lean_dec_ref(v_input_1080_);
lean_dec_ref(v_s_1079_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0(lean_object* v_s_1086_, lean_object* v_input_1087_, uint8_t v_ignoreCase_1088_, lean_object* v___x_1089_, lean_object* v___x_1090_, lean_object* v_needle_1091_, lean_object* v_inst_1092_, lean_object* v_R_1093_, lean_object* v_a_1094_, lean_object* v_b_1095_, lean_object* v_c_1096_){
_start:
{
lean_object* v___x_1097_; 
v___x_1097_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1086_, v_input_1087_, v_ignoreCase_1088_, v___x_1089_, v_needle_1091_, v_a_1094_, v_b_1095_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___boxed(lean_object* v_s_1098_, lean_object* v_input_1099_, lean_object* v_ignoreCase_1100_, lean_object* v___x_1101_, lean_object* v___x_1102_, lean_object* v_needle_1103_, lean_object* v_inst_1104_, lean_object* v_R_1105_, lean_object* v_a_1106_, lean_object* v_b_1107_, lean_object* v_c_1108_){
_start:
{
uint8_t v_ignoreCase_boxed_1109_; lean_object* v_res_1110_; 
v_ignoreCase_boxed_1109_ = lean_unbox(v_ignoreCase_1100_);
v_res_1110_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0(v_s_1098_, v_input_1099_, v_ignoreCase_boxed_1109_, v___x_1101_, v___x_1102_, v_needle_1103_, v_inst_1104_, v_R_1105_, v_a_1106_, v_b_1107_, v_c_1108_);
lean_dec_ref(v_needle_1103_);
lean_dec_ref(v___x_1102_);
lean_dec(v___x_1101_);
lean_dec_ref(v_input_1099_);
lean_dec_ref(v_s_1098_);
return v_res_1110_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_startsWithAscii(lean_object* v_s_1111_, lean_object* v_text_1112_, lean_object* v_needle_1113_, uint8_t v_ignoreCase_1114_){
_start:
{
lean_object* v_startInclusive_1115_; lean_object* v___x_1116_; 
v_startInclusive_1115_ = lean_ctor_get(v_text_1112_, 0);
lean_inc(v_startInclusive_1115_);
v___x_1116_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1111_, v_text_1112_, v_startInclusive_1115_, v_needle_1113_, v_ignoreCase_1114_);
lean_dec_ref(v_text_1112_);
if (lean_obj_tag(v___x_1116_) == 0)
{
uint8_t v___x_1117_; 
v___x_1117_ = 0;
return v___x_1117_;
}
else
{
uint8_t v___x_1118_; 
lean_dec_ref_known(v___x_1116_, 1);
v___x_1118_ = 1;
return v___x_1118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_startsWithAscii___boxed(lean_object* v_s_1119_, lean_object* v_text_1120_, lean_object* v_needle_1121_, lean_object* v_ignoreCase_1122_){
_start:
{
uint8_t v_ignoreCase_boxed_1123_; uint8_t v_res_1124_; lean_object* v_r_1125_; 
v_ignoreCase_boxed_1123_ = lean_unbox(v_ignoreCase_1122_);
v_res_1124_ = l_Lean_Markdown_startsWithAscii(v_s_1119_, v_text_1120_, v_needle_1121_, v_ignoreCase_boxed_1123_);
lean_dec_ref(v_needle_1121_);
lean_dec_ref(v_s_1119_);
v_r_1125_ = lean_box(v_res_1124_);
return v_r_1125_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(lean_object* v_x_1126_, lean_object* v_x_1127_){
_start:
{
if (lean_obj_tag(v_x_1126_) == 0)
{
if (lean_obj_tag(v_x_1127_) == 0)
{
uint8_t v___x_1128_; 
v___x_1128_ = 1;
return v___x_1128_;
}
else
{
uint8_t v___x_1129_; 
v___x_1129_ = 0;
return v___x_1129_;
}
}
else
{
if (lean_obj_tag(v_x_1127_) == 0)
{
uint8_t v___x_1130_; 
v___x_1130_ = 0;
return v___x_1130_;
}
else
{
lean_object* v_val_1131_; lean_object* v_val_1132_; uint8_t v_decide_1133_; 
v_val_1131_ = lean_ctor_get(v_x_1126_, 0);
v_val_1132_ = lean_ctor_get(v_x_1127_, 0);
v_decide_1133_ = lean_nat_dec_eq(v_val_1131_, v_val_1132_);
return v_decide_1133_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg___boxed(lean_object* v_x_1134_, lean_object* v_x_1135_){
_start:
{
uint8_t v_res_1136_; lean_object* v_r_1137_; 
v_res_1136_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v_x_1134_, v_x_1135_);
lean_dec(v_x_1135_);
lean_dec(v_x_1134_);
v_r_1137_ = lean_box(v_res_1136_);
return v_r_1137_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0(lean_object* v_s_1138_, lean_object* v_x_1139_, lean_object* v_x_1140_){
_start:
{
uint8_t v___x_1141_; 
v___x_1141_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v_x_1139_, v_x_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___boxed(lean_object* v_s_1142_, lean_object* v_x_1143_, lean_object* v_x_1144_){
_start:
{
uint8_t v_res_1145_; lean_object* v_r_1146_; 
v_res_1145_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0(v_s_1142_, v_x_1143_, v_x_1144_);
lean_dec(v_x_1144_);
lean_dec(v_x_1143_);
lean_dec_ref(v_s_1142_);
v_r_1146_ = lean_box(v_res_1145_);
return v_r_1146_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(lean_object* v_s_1147_, lean_object* v_text_1148_, lean_object* v_needle_1149_, uint8_t v_ignoreCase_1150_){
_start:
{
lean_object* v_startInclusive_1151_; lean_object* v_endExclusive_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v_startInclusive_1151_ = lean_ctor_get(v_text_1148_, 0);
lean_inc(v_startInclusive_1151_);
v_endExclusive_1152_ = lean_ctor_get(v_text_1148_, 1);
lean_inc(v_endExclusive_1152_);
v___x_1153_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1147_, v_text_1148_, v_startInclusive_1151_, v_needle_1149_, v_ignoreCase_1150_);
lean_dec_ref(v_text_1148_);
v___x_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_endExclusive_1152_);
v___x_1155_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v___x_1153_, v___x_1154_);
lean_dec_ref_known(v___x_1154_, 1);
lean_dec(v___x_1153_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii___boxed(lean_object* v_s_1156_, lean_object* v_text_1157_, lean_object* v_needle_1158_, lean_object* v_ignoreCase_1159_){
_start:
{
uint8_t v_ignoreCase_boxed_1160_; uint8_t v_res_1161_; lean_object* v_r_1162_; 
v_ignoreCase_boxed_1160_ = lean_unbox(v_ignoreCase_1159_);
v_res_1161_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(v_s_1156_, v_text_1157_, v_needle_1158_, v_ignoreCase_boxed_1160_);
lean_dec_ref(v_needle_1158_);
lean_dec_ref(v_s_1156_);
v_r_1162_ = lean_box(v_res_1161_);
return v_r_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(lean_object* v_text_1163_, lean_object* v_s_1164_, lean_object* v_needle_1165_, uint8_t v_ignoreCase_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v_snd_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1202_; 
v_snd_1168_ = lean_ctor_get(v_a_1167_, 1);
v_isSharedCheck_1202_ = !lean_is_exclusive(v_a_1167_);
if (v_isSharedCheck_1202_ == 0)
{
lean_object* v_unused_1203_; 
v_unused_1203_ = lean_ctor_get(v_a_1167_, 0);
lean_dec(v_unused_1203_);
v___x_1170_ = v_a_1167_;
v_isShared_1171_ = v_isSharedCheck_1202_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_snd_1168_);
lean_dec(v_a_1167_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1202_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v_endExclusive_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v_endExclusive_1172_ = lean_ctor_get(v_text_1163_, 1);
v___x_1173_ = lean_box(0);
v___x_1174_ = lean_unsigned_to_nat(1u);
v___x_1175_ = lean_nat_add(v_snd_1168_, v___x_1174_);
v___x_1176_ = lean_nat_dec_le(v___x_1175_, v_endExclusive_1172_);
lean_dec(v___x_1175_);
if (v___x_1176_ == 0)
{
lean_object* v___x_1178_; 
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1173_);
v___x_1178_ = v___x_1170_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_snd_1168_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
else
{
lean_object* v___x_1180_; 
lean_inc(v_snd_1168_);
v___x_1180_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1164_, v_text_1163_, v_snd_1168_, v_needle_1165_, v_ignoreCase_1166_);
if (lean_obj_tag(v___x_1180_) == 0)
{
lean_object* v_str_1181_; lean_object* v_startInclusive_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1187_; 
v_str_1181_ = lean_ctor_get(v_s_1164_, 0);
v_startInclusive_1182_ = lean_ctor_get(v_s_1164_, 1);
v___x_1183_ = lean_nat_add(v_startInclusive_1182_, v_snd_1168_);
lean_dec(v_snd_1168_);
v___x_1184_ = lean_string_utf8_next_fast(v_str_1181_, v___x_1183_);
lean_dec(v___x_1183_);
v___x_1185_ = lean_nat_sub(v___x_1184_, v_startInclusive_1182_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 1, v___x_1185_);
lean_ctor_set(v___x_1170_, 0, v___x_1173_);
v___x_1187_ = v___x_1170_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v___x_1185_);
v___x_1187_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
v_a_1167_ = v___x_1187_;
goto _start;
}
}
else
{
lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1200_; 
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1200_ == 0)
{
lean_object* v_unused_1201_; 
v_unused_1201_ = lean_ctor_get(v___x_1180_, 0);
lean_dec(v_unused_1201_);
v___x_1191_ = v___x_1180_;
v_isShared_1192_ = v_isSharedCheck_1200_;
goto v_resetjp_1190_;
}
else
{
lean_dec(v___x_1180_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1200_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1193_; lean_object* v___x_1195_; 
v___x_1193_ = lean_box(v___x_1176_);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 0, v___x_1193_);
v___x_1195_ = v___x_1191_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1193_);
v___x_1195_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1197_; 
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1195_);
v___x_1197_ = v___x_1170_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1195_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v_snd_1168_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg___boxed(lean_object* v_text_1204_, lean_object* v_s_1205_, lean_object* v_needle_1206_, lean_object* v_ignoreCase_1207_, lean_object* v_a_1208_){
_start:
{
uint8_t v_ignoreCase_boxed_1209_; lean_object* v_res_1210_; 
v_ignoreCase_boxed_1209_ = lean_unbox(v_ignoreCase_1207_);
v_res_1210_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1204_, v_s_1205_, v_needle_1206_, v_ignoreCase_boxed_1209_, v_a_1208_);
lean_dec_ref(v_needle_1206_);
lean_dec_ref(v_s_1205_);
lean_dec_ref(v_text_1204_);
return v_res_1210_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(lean_object* v_s_1211_, lean_object* v_text_1212_, lean_object* v_needle_1213_, uint8_t v_ignoreCase_1214_){
_start:
{
lean_object* v_startInclusive_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_fst_1219_; 
v_startInclusive_1215_ = lean_ctor_get(v_text_1212_, 0);
v___x_1216_ = lean_box(0);
lean_inc(v_startInclusive_1215_);
v___x_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1216_);
lean_ctor_set(v___x_1217_, 1, v_startInclusive_1215_);
v___x_1218_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1212_, v_s_1211_, v_needle_1213_, v_ignoreCase_1214_, v___x_1217_);
v_fst_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_fst_1219_);
lean_dec_ref(v___x_1218_);
if (lean_obj_tag(v_fst_1219_) == 0)
{
uint8_t v___x_1220_; 
v___x_1220_ = 0;
return v___x_1220_;
}
else
{
lean_object* v_val_1221_; uint8_t v___x_1222_; 
v_val_1221_ = lean_ctor_get(v_fst_1219_, 0);
lean_inc(v_val_1221_);
lean_dec_ref_known(v_fst_1219_, 1);
v___x_1222_ = lean_unbox(v_val_1221_);
lean_dec(v_val_1221_);
return v___x_1222_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii___boxed(lean_object* v_s_1223_, lean_object* v_text_1224_, lean_object* v_needle_1225_, lean_object* v_ignoreCase_1226_){
_start:
{
uint8_t v_ignoreCase_boxed_1227_; uint8_t v_res_1228_; lean_object* v_r_1229_; 
v_ignoreCase_boxed_1227_ = lean_unbox(v_ignoreCase_1226_);
v_res_1228_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1223_, v_text_1224_, v_needle_1225_, v_ignoreCase_boxed_1227_);
lean_dec_ref(v_needle_1225_);
lean_dec_ref(v_text_1224_);
lean_dec_ref(v_s_1223_);
v_r_1229_ = lean_box(v_res_1228_);
return v_r_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0(lean_object* v_text_1230_, lean_object* v_s_1231_, lean_object* v_needle_1232_, uint8_t v_ignoreCase_1233_, lean_object* v_inst_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1230_, v_s_1231_, v_needle_1232_, v_ignoreCase_1233_, v_a_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___boxed(lean_object* v_text_1237_, lean_object* v_s_1238_, lean_object* v_needle_1239_, lean_object* v_ignoreCase_1240_, lean_object* v_inst_1241_, lean_object* v_a_1242_){
_start:
{
uint8_t v_ignoreCase_boxed_1243_; lean_object* v_res_1244_; 
v_ignoreCase_boxed_1243_ = lean_unbox(v_ignoreCase_1240_);
v_res_1244_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0(v_text_1237_, v_s_1238_, v_needle_1239_, v_ignoreCase_boxed_1243_, v_inst_1241_, v_a_1242_);
lean_dec_ref(v_needle_1239_);
lean_dec_ref(v_s_1238_);
lean_dec_ref(v_text_1237_);
return v_res_1244_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(lean_object* v_s_1245_, lean_object* v_name_1246_, lean_object* v_x_1247_){
_start:
{
if (lean_obj_tag(v_x_1247_) == 0)
{
uint8_t v___x_1248_; 
lean_dec_ref(v_name_1246_);
v___x_1248_ = 0;
return v___x_1248_;
}
else
{
lean_object* v_head_1249_; lean_object* v_tail_1250_; uint8_t v___x_1251_; uint8_t v___x_1252_; 
v_head_1249_ = lean_ctor_get(v_x_1247_, 0);
v_tail_1250_ = lean_ctor_get(v_x_1247_, 1);
v___x_1251_ = 1;
lean_inc_ref(v_name_1246_);
v___x_1252_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(v_s_1245_, v_name_1246_, v_head_1249_, v___x_1251_);
if (v___x_1252_ == 0)
{
v_x_1247_ = v_tail_1250_;
goto _start;
}
else
{
lean_dec_ref(v_name_1246_);
return v___x_1252_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0___boxed(lean_object* v_s_1254_, lean_object* v_name_1255_, lean_object* v_x_1256_){
_start:
{
uint8_t v_res_1257_; lean_object* v_r_1258_; 
v_res_1257_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1254_, v_name_1255_, v_x_1256_);
lean_dec(v_x_1256_);
lean_dec_ref(v_s_1254_);
v_r_1258_ = lean_box(v_res_1257_);
return v_r_1258_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isRawTextTagName(lean_object* v_s_1275_, lean_object* v_name_1276_){
_start:
{
lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = ((lean_object*)(l_Lean_Markdown_isRawTextTagName___closed__7));
v___x_1278_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1275_, v_name_1276_, v___x_1277_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isRawTextTagName___boxed(lean_object* v_s_1279_, lean_object* v_name_1280_){
_start:
{
uint8_t v_res_1281_; lean_object* v_r_1282_; 
v_res_1281_ = l_Lean_Markdown_isRawTextTagName(v_s_1279_, v_name_1280_);
lean_dec_ref(v_s_1279_);
v_r_1282_ = lean_box(v_res_1281_);
return v_r_1282_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isBlockTagName(lean_object* v_s_1532_, lean_object* v_name_1533_){
_start:
{
lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1534_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames));
v___x_1535_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1532_, v_name_1533_, v___x_1534_);
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isBlockTagName___boxed(lean_object* v_s_1536_, lean_object* v_name_1537_){
_start:
{
uint8_t v_res_1538_; lean_object* v_r_1539_; 
v_res_1538_ = l_Lean_Markdown_isBlockTagName(v_s_1536_, v_name_1537_);
lean_dec_ref(v_s_1536_);
v_r_1539_ = lean_box(v_res_1538_);
return v_r_1539_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(lean_object* v_s_1540_, lean_object* v_q_1541_, lean_object* v_lineEnd_1542_){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1543_ = lean_unsigned_to_nat(1u);
v___x_1544_ = lean_nat_add(v_q_1541_, v___x_1543_);
v___x_1545_ = lean_nat_dec_le(v___x_1544_, v_lineEnd_1542_);
lean_dec(v___x_1544_);
if (v___x_1545_ == 0)
{
return v_q_1541_;
}
else
{
lean_object* v_str_1546_; lean_object* v_startInclusive_1547_; lean_object* v___x_1548_; uint32_t v___x_1553_; uint32_t v___x_1554_; uint8_t v___x_1555_; 
v_str_1546_ = lean_ctor_get(v_s_1540_, 0);
v_startInclusive_1547_ = lean_ctor_get(v_s_1540_, 1);
v___x_1548_ = lean_nat_add(v_startInclusive_1547_, v_q_1541_);
v___x_1553_ = lean_string_utf8_get_fast(v_str_1546_, v___x_1548_);
v___x_1554_ = 32;
v___x_1555_ = lean_uint32_dec_eq(v___x_1553_, v___x_1554_);
if (v___x_1555_ == 0)
{
uint32_t v___x_1556_; uint8_t v___x_1557_; 
v___x_1556_ = 9;
v___x_1557_ = lean_uint32_dec_eq(v___x_1553_, v___x_1556_);
if (v___x_1557_ == 0)
{
lean_dec(v___x_1548_);
return v_q_1541_;
}
else
{
lean_dec(v_q_1541_);
goto v___jp_1549_;
}
}
else
{
lean_dec(v_q_1541_);
goto v___jp_1549_;
}
v___jp_1549_:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = lean_string_utf8_next_fast(v_str_1546_, v___x_1548_);
lean_dec(v___x_1548_);
v___x_1551_ = lean_nat_sub(v___x_1550_, v_startInclusive_1547_);
v_q_1541_ = v___x_1551_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0___boxed(lean_object* v_s_1558_, lean_object* v_q_1559_, lean_object* v_lineEnd_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(v_s_1558_, v_q_1559_, v_lineEnd_1560_);
lean_dec(v_lineEnd_1560_);
lean_dec_ref(v_s_1558_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(lean_object* v_s_1562_, lean_object* v_cur_1563_){
_start:
{
lean_object* v_source_1564_; lean_object* v_line_1565_; lean_object* v_startPos_1566_; lean_object* v_stopPos_1567_; lean_object* v___y_1569_; lean_object* v___x_1612_; uint8_t v___x_1613_; 
v_source_1564_ = lean_ctor_get(v_cur_1563_, 0);
v_line_1565_ = lean_ctor_get(v_cur_1563_, 1);
v_startPos_1566_ = lean_ctor_get(v_cur_1563_, 2);
v_stopPos_1567_ = lean_ctor_get(v_cur_1563_, 3);
v___x_1612_ = lean_array_get_size(v_source_1564_);
v___x_1613_ = lean_nat_dec_lt(v_line_1565_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_inc(v_stopPos_1567_);
v___y_1569_ = v_stopPos_1567_;
goto v___jp_1568_;
}
else
{
lean_object* v___x_1614_; lean_object* v_endExclusive_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1614_ = lean_array_fget_borrowed(v_source_1564_, v_line_1565_);
v_endExclusive_1615_ = lean_ctor_get(v___x_1614_, 1);
v___x_1616_ = lean_unsigned_to_nat(1u);
v___x_1617_ = lean_nat_add(v_endExclusive_1615_, v___x_1616_);
v___x_1618_ = lean_nat_dec_le(v___x_1617_, v_stopPos_1567_);
lean_dec(v___x_1617_);
if (v___x_1618_ == 0)
{
lean_inc(v_stopPos_1567_);
v___y_1569_ = v_stopPos_1567_;
goto v___jp_1568_;
}
else
{
lean_inc(v_endExclusive_1615_);
v___y_1569_ = v_endExclusive_1615_;
goto v___jp_1568_;
}
}
v___jp_1568_:
{
lean_object* v_pos_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
lean_inc(v_startPos_1566_);
v_pos_1570_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(v_s_1562_, v_startPos_1566_, v___y_1569_);
v___x_1571_ = lean_unsigned_to_nat(1u);
v___x_1572_ = lean_nat_add(v_pos_1570_, v___x_1571_);
v___x_1573_ = lean_nat_dec_le(v___x_1572_, v___y_1569_);
lean_dec(v___x_1572_);
if (v___x_1573_ == 0)
{
uint8_t v_decide_1574_; 
v_decide_1574_ = lean_nat_dec_eq(v___y_1569_, v_stopPos_1567_);
if (v_decide_1574_ == 0)
{
lean_object* v___x_1575_; 
lean_dec(v_pos_1570_);
v___x_1575_ = l_String_Slice_Pos_prev_x3f(v_s_1562_, v___y_1569_);
lean_dec(v___y_1569_);
if (lean_obj_tag(v___x_1575_) == 0)
{
return v_cur_1563_;
}
else
{
lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1585_; 
lean_inc(v_stopPos_1567_);
lean_inc(v_line_1565_);
lean_inc_ref(v_source_1564_);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_cur_1563_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; lean_object* v_unused_1587_; lean_object* v_unused_1588_; lean_object* v_unused_1589_; 
v_unused_1586_ = lean_ctor_get(v_cur_1563_, 3);
lean_dec(v_unused_1586_);
v_unused_1587_ = lean_ctor_get(v_cur_1563_, 2);
lean_dec(v_unused_1587_);
v_unused_1588_ = lean_ctor_get(v_cur_1563_, 1);
lean_dec(v_unused_1588_);
v_unused_1589_ = lean_ctor_get(v_cur_1563_, 0);
lean_dec(v_unused_1589_);
v___x_1577_ = v_cur_1563_;
v_isShared_1578_ = v_isSharedCheck_1585_;
goto v_resetjp_1576_;
}
else
{
lean_dec(v_cur_1563_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1585_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v_val_1579_; lean_object* v___x_1581_; 
v_val_1579_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_val_1579_);
lean_dec_ref_known(v___x_1575_, 1);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 2, v_val_1579_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_source_1564_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_line_1565_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_val_1579_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v_stopPos_1567_);
v___x_1581_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
lean_object* v___x_1582_; 
v___x_1582_ = l_Lean_Markdown_InlineCursor_drop1(v_s_1562_, v___x_1581_);
v_cur_1563_ = v___x_1582_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
lean_inc(v_stopPos_1567_);
lean_inc(v_line_1565_);
lean_inc_ref(v_source_1564_);
lean_dec(v___y_1569_);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_cur_1563_);
if (v_isSharedCheck_1596_ == 0)
{
lean_object* v_unused_1597_; lean_object* v_unused_1598_; lean_object* v_unused_1599_; lean_object* v_unused_1600_; 
v_unused_1597_ = lean_ctor_get(v_cur_1563_, 3);
lean_dec(v_unused_1597_);
v_unused_1598_ = lean_ctor_get(v_cur_1563_, 2);
lean_dec(v_unused_1598_);
v_unused_1599_ = lean_ctor_get(v_cur_1563_, 1);
lean_dec(v_unused_1599_);
v_unused_1600_ = lean_ctor_get(v_cur_1563_, 0);
lean_dec(v_unused_1600_);
v___x_1591_ = v_cur_1563_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_dec(v_cur_1563_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 2, v_pos_1570_);
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_source_1564_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_line_1565_);
lean_ctor_set(v_reuseFailAlloc_1595_, 2, v_pos_1570_);
lean_ctor_set(v_reuseFailAlloc_1595_, 3, v_stopPos_1567_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
}
else
{
lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
lean_inc(v_stopPos_1567_);
lean_inc(v_line_1565_);
lean_inc_ref(v_source_1564_);
lean_dec(v___y_1569_);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_cur_1563_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; 
v_unused_1608_ = lean_ctor_get(v_cur_1563_, 3);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_cur_1563_, 2);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_cur_1563_, 1);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_cur_1563_, 0);
lean_dec(v_unused_1611_);
v___x_1602_ = v_cur_1563_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_dec(v_cur_1563_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1605_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 2, v_pos_1570_);
v___x_1605_ = v___x_1602_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_source_1564_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_line_1565_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_pos_1570_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v_stopPos_1567_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0___boxed(lean_object* v_s_1619_, lean_object* v_cur_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(v_s_1619_, v_cur_1620_);
lean_dec_ref(v_s_1619_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f(lean_object* v_s_1622_, lean_object* v_cur_1623_){
_start:
{
lean_object* v_afterTag_1625_; lean_object* v___x_1633_; lean_object* v___x_1634_; uint8_t v___x_1635_; 
v___x_1633_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_1622_, v_cur_1623_);
v___x_1634_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1);
v___x_1635_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_1633_, v___x_1634_);
if (v___x_1635_ == 0)
{
if (lean_obj_tag(v___x_1633_) == 0)
{
lean_object* v___x_1636_; 
lean_dec_ref(v_cur_1623_);
v___x_1636_ = lean_box(0);
return v___x_1636_;
}
else
{
lean_object* v_val_1637_; uint32_t v___x_1647_; uint32_t v___x_1648_; uint8_t v___x_1649_; 
v_val_1637_ = lean_ctor_get(v___x_1633_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v___x_1633_, 1);
v___x_1647_ = 65;
v___x_1648_ = lean_unbox_uint32(v_val_1637_);
v___x_1649_ = lean_uint32_dec_le(v___x_1647_, v___x_1648_);
if (v___x_1649_ == 0)
{
goto v___jp_1638_;
}
else
{
uint32_t v___x_1650_; uint32_t v___x_1651_; uint8_t v___x_1652_; 
v___x_1650_ = 90;
v___x_1651_ = lean_unbox_uint32(v_val_1637_);
v___x_1652_ = lean_uint32_dec_le(v___x_1651_, v___x_1650_);
if (v___x_1652_ == 0)
{
goto v___jp_1638_;
}
else
{
lean_dec(v_val_1637_);
goto v___jp_1630_;
}
}
v___jp_1638_:
{
uint32_t v___x_1639_; uint32_t v___x_1640_; uint8_t v___x_1641_; 
v___x_1639_ = 97;
v___x_1640_ = lean_unbox_uint32(v_val_1637_);
v___x_1641_ = lean_uint32_dec_le(v___x_1639_, v___x_1640_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; 
lean_dec(v_val_1637_);
lean_dec_ref(v_cur_1623_);
v___x_1642_ = lean_box(0);
return v___x_1642_;
}
else
{
uint32_t v___x_1643_; uint32_t v___x_1644_; uint8_t v___x_1645_; 
v___x_1643_ = 122;
v___x_1644_ = lean_unbox_uint32(v_val_1637_);
lean_dec(v_val_1637_);
v___x_1645_ = lean_uint32_dec_le(v___x_1644_, v___x_1643_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; 
lean_dec_ref(v_cur_1623_);
v___x_1646_ = lean_box(0);
return v___x_1646_;
}
else
{
goto v___jp_1630_;
}
}
}
}
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
lean_dec(v___x_1633_);
v___x_1653_ = l_Lean_Markdown_InlineCursor_drop1(v_s_1622_, v_cur_1623_);
v___x_1654_ = l_Lean_Markdown_parseClosingTag_x3f(v_s_1622_, v___x_1653_);
if (lean_obj_tag(v___x_1654_) == 0)
{
return v___x_1654_;
}
else
{
lean_object* v_val_1655_; 
v_val_1655_ = lean_ctor_get(v___x_1654_, 0);
lean_inc(v_val_1655_);
lean_dec_ref_known(v___x_1654_, 1);
v_afterTag_1625_ = v_val_1655_;
goto v___jp_1624_;
}
}
v___jp_1624_:
{
lean_object* v_atEnd_1626_; uint8_t v___x_1627_; 
v_atEnd_1626_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(v_s_1622_, v_afterTag_1625_);
v___x_1627_ = l_Lean_Markdown_InlineCursor_isEmpty___redArg(v_atEnd_1626_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; 
lean_dec_ref(v_atEnd_1626_);
v___x_1628_ = lean_box(0);
return v___x_1628_;
}
else
{
lean_object* v___x_1629_; 
v___x_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1629_, 0, v_atEnd_1626_);
return v___x_1629_;
}
}
v___jp_1630_:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Lean_Markdown_parseOpenTag_x3f(v_s_1622_, v_cur_1623_);
if (lean_obj_tag(v___x_1631_) == 0)
{
return v___x_1631_;
}
else
{
lean_object* v_val_1632_; 
v_val_1632_ = lean_ctor_get(v___x_1631_, 0);
lean_inc(v_val_1632_);
lean_dec_ref_known(v___x_1631_, 1);
v_afterTag_1625_ = v_val_1632_;
goto v___jp_1624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f___boxed(lean_object* v_s_1656_, lean_object* v_cur_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Lean_Markdown_parseCompleteTagLine_x3f(v_s_1656_, v_cur_1657_);
lean_dec_ref(v_s_1656_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl(uint8_t v_x_1659_){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1660_ = lean_box(v_x_1659_);
v___x_1661_ = lean_obj_tag_nat(v___x_1660_);
lean_dec(v___x_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl___boxed(lean_object* v_x_1662_){
_start:
{
uint8_t v_x_4__boxed_1663_; lean_object* v_res_1664_; 
v_x_4__boxed_1663_ = lean_unbox(v_x_1662_);
v_res_1664_ = l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl(v_x_4__boxed_1663_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg(lean_object* v_k_1665_){
_start:
{
lean_inc(v_k_1665_);
return v_k_1665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg___boxed(lean_object* v_k_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg(v_k_1666_);
lean_dec(v_k_1666_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim(lean_object* v_motive_1668_, lean_object* v_ctorIdx_1669_, uint8_t v_t_1670_, lean_object* v_h_1671_, lean_object* v_k_1672_){
_start:
{
lean_inc(v_k_1672_);
return v_k_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___boxed(lean_object* v_motive_1673_, lean_object* v_ctorIdx_1674_, lean_object* v_t_1675_, lean_object* v_h_1676_, lean_object* v_k_1677_){
_start:
{
uint8_t v_t_boxed_1678_; lean_object* v_res_1679_; 
v_t_boxed_1678_ = lean_unbox(v_t_1675_);
v_res_1679_ = l_Lean_Markdown_HtmlBlockKind_ctorElim(v_motive_1673_, v_ctorIdx_1674_, v_t_boxed_1678_, v_h_1676_, v_k_1677_);
lean_dec(v_k_1677_);
lean_dec(v_ctorIdx_1674_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg(lean_object* v_rawText_1680_){
_start:
{
lean_inc(v_rawText_1680_);
return v_rawText_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg___boxed(lean_object* v_rawText_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg(v_rawText_1681_);
lean_dec(v_rawText_1681_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim(lean_object* v_motive_1683_, uint8_t v_t_1684_, lean_object* v_h_1685_, lean_object* v_rawText_1686_){
_start:
{
lean_inc(v_rawText_1686_);
return v_rawText_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___boxed(lean_object* v_motive_1687_, lean_object* v_t_1688_, lean_object* v_h_1689_, lean_object* v_rawText_1690_){
_start:
{
uint8_t v_t_boxed_1691_; lean_object* v_res_1692_; 
v_t_boxed_1691_ = lean_unbox(v_t_1688_);
v_res_1692_ = l_Lean_Markdown_HtmlBlockKind_rawText_elim(v_motive_1687_, v_t_boxed_1691_, v_h_1689_, v_rawText_1690_);
lean_dec(v_rawText_1690_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg(lean_object* v_comment_1693_){
_start:
{
lean_inc(v_comment_1693_);
return v_comment_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg___boxed(lean_object* v_comment_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg(v_comment_1694_);
lean_dec(v_comment_1694_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim(lean_object* v_motive_1696_, uint8_t v_t_1697_, lean_object* v_h_1698_, lean_object* v_comment_1699_){
_start:
{
lean_inc(v_comment_1699_);
return v_comment_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___boxed(lean_object* v_motive_1700_, lean_object* v_t_1701_, lean_object* v_h_1702_, lean_object* v_comment_1703_){
_start:
{
uint8_t v_t_boxed_1704_; lean_object* v_res_1705_; 
v_t_boxed_1704_ = lean_unbox(v_t_1701_);
v_res_1705_ = l_Lean_Markdown_HtmlBlockKind_comment_elim(v_motive_1700_, v_t_boxed_1704_, v_h_1702_, v_comment_1703_);
lean_dec(v_comment_1703_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg(lean_object* v_processingInstruction_1706_){
_start:
{
lean_inc(v_processingInstruction_1706_);
return v_processingInstruction_1706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg___boxed(lean_object* v_processingInstruction_1707_){
_start:
{
lean_object* v_res_1708_; 
v_res_1708_ = l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg(v_processingInstruction_1707_);
lean_dec(v_processingInstruction_1707_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim(lean_object* v_motive_1709_, uint8_t v_t_1710_, lean_object* v_h_1711_, lean_object* v_processingInstruction_1712_){
_start:
{
lean_inc(v_processingInstruction_1712_);
return v_processingInstruction_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___boxed(lean_object* v_motive_1713_, lean_object* v_t_1714_, lean_object* v_h_1715_, lean_object* v_processingInstruction_1716_){
_start:
{
uint8_t v_t_boxed_1717_; lean_object* v_res_1718_; 
v_t_boxed_1717_ = lean_unbox(v_t_1714_);
v_res_1718_ = l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim(v_motive_1713_, v_t_boxed_1717_, v_h_1715_, v_processingInstruction_1716_);
lean_dec(v_processingInstruction_1716_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg(lean_object* v_declaration_1719_){
_start:
{
lean_inc(v_declaration_1719_);
return v_declaration_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg___boxed(lean_object* v_declaration_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg(v_declaration_1720_);
lean_dec(v_declaration_1720_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim(lean_object* v_motive_1722_, uint8_t v_t_1723_, lean_object* v_h_1724_, lean_object* v_declaration_1725_){
_start:
{
lean_inc(v_declaration_1725_);
return v_declaration_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___boxed(lean_object* v_motive_1726_, lean_object* v_t_1727_, lean_object* v_h_1728_, lean_object* v_declaration_1729_){
_start:
{
uint8_t v_t_boxed_1730_; lean_object* v_res_1731_; 
v_t_boxed_1730_ = lean_unbox(v_t_1727_);
v_res_1731_ = l_Lean_Markdown_HtmlBlockKind_declaration_elim(v_motive_1726_, v_t_boxed_1730_, v_h_1728_, v_declaration_1729_);
lean_dec(v_declaration_1729_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg(lean_object* v_cdata_1732_){
_start:
{
lean_inc(v_cdata_1732_);
return v_cdata_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg___boxed(lean_object* v_cdata_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg(v_cdata_1733_);
lean_dec(v_cdata_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim(lean_object* v_motive_1735_, uint8_t v_t_1736_, lean_object* v_h_1737_, lean_object* v_cdata_1738_){
_start:
{
lean_inc(v_cdata_1738_);
return v_cdata_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___boxed(lean_object* v_motive_1739_, lean_object* v_t_1740_, lean_object* v_h_1741_, lean_object* v_cdata_1742_){
_start:
{
uint8_t v_t_boxed_1743_; lean_object* v_res_1744_; 
v_t_boxed_1743_ = lean_unbox(v_t_1740_);
v_res_1744_ = l_Lean_Markdown_HtmlBlockKind_cdata_elim(v_motive_1739_, v_t_boxed_1743_, v_h_1741_, v_cdata_1742_);
lean_dec(v_cdata_1742_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg(lean_object* v_blockTag_1745_){
_start:
{
lean_inc(v_blockTag_1745_);
return v_blockTag_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg___boxed(lean_object* v_blockTag_1746_){
_start:
{
lean_object* v_res_1747_; 
v_res_1747_ = l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg(v_blockTag_1746_);
lean_dec(v_blockTag_1746_);
return v_res_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim(lean_object* v_motive_1748_, uint8_t v_t_1749_, lean_object* v_h_1750_, lean_object* v_blockTag_1751_){
_start:
{
lean_inc(v_blockTag_1751_);
return v_blockTag_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___boxed(lean_object* v_motive_1752_, lean_object* v_t_1753_, lean_object* v_h_1754_, lean_object* v_blockTag_1755_){
_start:
{
uint8_t v_t_boxed_1756_; lean_object* v_res_1757_; 
v_t_boxed_1756_ = lean_unbox(v_t_1753_);
v_res_1757_ = l_Lean_Markdown_HtmlBlockKind_blockTag_elim(v_motive_1752_, v_t_boxed_1756_, v_h_1754_, v_blockTag_1755_);
lean_dec(v_blockTag_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg(lean_object* v_completeTag_1758_){
_start:
{
lean_inc(v_completeTag_1758_);
return v_completeTag_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg___boxed(lean_object* v_completeTag_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg(v_completeTag_1759_);
lean_dec(v_completeTag_1759_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim(lean_object* v_motive_1761_, uint8_t v_t_1762_, lean_object* v_h_1763_, lean_object* v_completeTag_1764_){
_start:
{
lean_inc(v_completeTag_1764_);
return v_completeTag_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___boxed(lean_object* v_motive_1765_, lean_object* v_t_1766_, lean_object* v_h_1767_, lean_object* v_completeTag_1768_){
_start:
{
uint8_t v_t_boxed_1769_; lean_object* v_res_1770_; 
v_t_boxed_1769_ = lean_unbox(v_t_1766_);
v_res_1770_ = l_Lean_Markdown_HtmlBlockKind_completeTag_elim(v_motive_1765_, v_t_boxed_1769_, v_h_1767_, v_completeTag_1768_);
lean_dec(v_completeTag_1768_);
return v_res_1770_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14(void){
_start:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1792_ = lean_unsigned_to_nat(2u);
v___x_1793_ = lean_nat_to_int(v___x_1792_);
return v___x_1793_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15(void){
_start:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = lean_unsigned_to_nat(1u);
v___x_1795_ = lean_nat_to_int(v___x_1794_);
return v___x_1795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr(uint8_t v_x_1796_, lean_object* v_prec_1797_){
_start:
{
lean_object* v___y_1799_; lean_object* v___y_1806_; lean_object* v___y_1813_; lean_object* v___y_1820_; lean_object* v___y_1827_; lean_object* v___y_1834_; lean_object* v___y_1841_; 
switch(v_x_1796_)
{
case 0:
{
lean_object* v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = lean_unsigned_to_nat(1024u);
v___x_1848_ = lean_nat_dec_le(v___x_1847_, v_prec_1797_);
if (v___x_1848_ == 0)
{
lean_object* v___x_1849_; 
v___x_1849_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1799_ = v___x_1849_;
goto v___jp_1798_;
}
else
{
lean_object* v___x_1850_; 
v___x_1850_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1799_ = v___x_1850_;
goto v___jp_1798_;
}
}
case 1:
{
lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___x_1851_ = lean_unsigned_to_nat(1024u);
v___x_1852_ = lean_nat_dec_le(v___x_1851_, v_prec_1797_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1806_ = v___x_1853_;
goto v___jp_1805_;
}
else
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1806_ = v___x_1854_;
goto v___jp_1805_;
}
}
case 2:
{
lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = lean_unsigned_to_nat(1024u);
v___x_1856_ = lean_nat_dec_le(v___x_1855_, v_prec_1797_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; 
v___x_1857_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1813_ = v___x_1857_;
goto v___jp_1812_;
}
else
{
lean_object* v___x_1858_; 
v___x_1858_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1813_ = v___x_1858_;
goto v___jp_1812_;
}
}
case 3:
{
lean_object* v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = lean_unsigned_to_nat(1024u);
v___x_1860_ = lean_nat_dec_le(v___x_1859_, v_prec_1797_);
if (v___x_1860_ == 0)
{
lean_object* v___x_1861_; 
v___x_1861_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1820_ = v___x_1861_;
goto v___jp_1819_;
}
else
{
lean_object* v___x_1862_; 
v___x_1862_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1820_ = v___x_1862_;
goto v___jp_1819_;
}
}
case 4:
{
lean_object* v___x_1863_; uint8_t v___x_1864_; 
v___x_1863_ = lean_unsigned_to_nat(1024u);
v___x_1864_ = lean_nat_dec_le(v___x_1863_, v_prec_1797_);
if (v___x_1864_ == 0)
{
lean_object* v___x_1865_; 
v___x_1865_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1827_ = v___x_1865_;
goto v___jp_1826_;
}
else
{
lean_object* v___x_1866_; 
v___x_1866_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1827_ = v___x_1866_;
goto v___jp_1826_;
}
}
case 5:
{
lean_object* v___x_1867_; uint8_t v___x_1868_; 
v___x_1867_ = lean_unsigned_to_nat(1024u);
v___x_1868_ = lean_nat_dec_le(v___x_1867_, v_prec_1797_);
if (v___x_1868_ == 0)
{
lean_object* v___x_1869_; 
v___x_1869_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1834_ = v___x_1869_;
goto v___jp_1833_;
}
else
{
lean_object* v___x_1870_; 
v___x_1870_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1834_ = v___x_1870_;
goto v___jp_1833_;
}
}
default: 
{
lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1871_ = lean_unsigned_to_nat(1024u);
v___x_1872_ = lean_nat_dec_le(v___x_1871_, v_prec_1797_);
if (v___x_1872_ == 0)
{
lean_object* v___x_1873_; 
v___x_1873_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1841_ = v___x_1873_;
goto v___jp_1840_;
}
else
{
lean_object* v___x_1874_; 
v___x_1874_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1841_ = v___x_1874_;
goto v___jp_1840_;
}
}
}
v___jp_1798_:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; uint8_t v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1800_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__1));
lean_inc(v___y_1799_);
v___x_1801_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___y_1799_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = 0;
v___x_1803_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set_uint8(v___x_1803_, sizeof(void*)*1, v___x_1802_);
v___x_1804_ = l_Repr_addAppParen(v___x_1803_, v_prec_1797_);
return v___x_1804_;
}
v___jp_1805_:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; uint8_t v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1807_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__3));
lean_inc(v___y_1806_);
v___x_1808_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1808_, 0, v___y_1806_);
lean_ctor_set(v___x_1808_, 1, v___x_1807_);
v___x_1809_ = 0;
v___x_1810_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1810_, 0, v___x_1808_);
lean_ctor_set_uint8(v___x_1810_, sizeof(void*)*1, v___x_1809_);
v___x_1811_ = l_Repr_addAppParen(v___x_1810_, v_prec_1797_);
return v___x_1811_;
}
v___jp_1812_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; uint8_t v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1814_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__5));
lean_inc(v___y_1813_);
v___x_1815_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___y_1813_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
v___x_1816_ = 0;
v___x_1817_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1817_, 0, v___x_1815_);
lean_ctor_set_uint8(v___x_1817_, sizeof(void*)*1, v___x_1816_);
v___x_1818_ = l_Repr_addAppParen(v___x_1817_, v_prec_1797_);
return v___x_1818_;
}
v___jp_1819_:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1821_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__7));
lean_inc(v___y_1820_);
v___x_1822_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___y_1820_);
lean_ctor_set(v___x_1822_, 1, v___x_1821_);
v___x_1823_ = 0;
v___x_1824_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1824_, 0, v___x_1822_);
lean_ctor_set_uint8(v___x_1824_, sizeof(void*)*1, v___x_1823_);
v___x_1825_ = l_Repr_addAppParen(v___x_1824_, v_prec_1797_);
return v___x_1825_;
}
v___jp_1826_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1828_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__9));
lean_inc(v___y_1827_);
v___x_1829_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___y_1827_);
lean_ctor_set(v___x_1829_, 1, v___x_1828_);
v___x_1830_ = 0;
v___x_1831_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1831_, 0, v___x_1829_);
lean_ctor_set_uint8(v___x_1831_, sizeof(void*)*1, v___x_1830_);
v___x_1832_ = l_Repr_addAppParen(v___x_1831_, v_prec_1797_);
return v___x_1832_;
}
v___jp_1833_:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; uint8_t v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1835_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__11));
lean_inc(v___y_1834_);
v___x_1836_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___y_1834_);
lean_ctor_set(v___x_1836_, 1, v___x_1835_);
v___x_1837_ = 0;
v___x_1838_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1838_, 0, v___x_1836_);
lean_ctor_set_uint8(v___x_1838_, sizeof(void*)*1, v___x_1837_);
v___x_1839_ = l_Repr_addAppParen(v___x_1838_, v_prec_1797_);
return v___x_1839_;
}
v___jp_1840_:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1842_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__13));
lean_inc(v___y_1841_);
v___x_1843_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___y_1841_);
lean_ctor_set(v___x_1843_, 1, v___x_1842_);
v___x_1844_ = 0;
v___x_1845_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1845_, 0, v___x_1843_);
lean_ctor_set_uint8(v___x_1845_, sizeof(void*)*1, v___x_1844_);
v___x_1846_ = l_Repr_addAppParen(v___x_1845_, v_prec_1797_);
return v___x_1846_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___boxed(lean_object* v_x_1875_, lean_object* v_prec_1876_){
_start:
{
uint8_t v_x_387__boxed_1877_; lean_object* v_res_1878_; 
v_x_387__boxed_1877_ = lean_unbox(v_x_1875_);
v_res_1878_ = l_Lean_Markdown_instReprHtmlBlockKind_repr(v_x_387__boxed_1877_, v_prec_1876_);
lean_dec(v_prec_1876_);
return v_res_1878_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqHtmlBlockKind_beq(uint8_t v_x_1881_, uint8_t v_y_1882_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1883_ = lean_box(v_x_1881_);
v___x_1884_ = lean_obj_tag_nat(v___x_1883_);
lean_dec(v___x_1883_);
v___x_1885_ = lean_box(v_y_1882_);
v___x_1886_ = lean_obj_tag_nat(v___x_1885_);
lean_dec(v___x_1885_);
v___x_1887_ = lean_nat_dec_eq(v___x_1884_, v___x_1886_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqHtmlBlockKind_beq___boxed(lean_object* v_x_1888_, lean_object* v_y_1889_){
_start:
{
uint8_t v_x_24__boxed_1890_; uint8_t v_y_25__boxed_1891_; uint8_t v_res_1892_; lean_object* v_r_1893_; 
v_x_24__boxed_1890_ = lean_unbox(v_x_1888_);
v_y_25__boxed_1891_ = lean_unbox(v_y_1889_);
v_res_1892_ = l_Lean_Markdown_instBEqHtmlBlockKind_beq(v_x_24__boxed_1890_, v_y_25__boxed_1891_);
v_r_1893_ = lean_box(v_res_1892_);
return v_r_1893_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedHtmlBlockKind_default(void){
_start:
{
uint8_t v___x_1896_; 
v___x_1896_ = 0;
return v___x_1896_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedHtmlBlockKind(void){
_start:
{
uint8_t v___x_1897_; 
v___x_1897_ = 0;
return v___x_1897_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(uint8_t v_x_1898_){
_start:
{
switch(v_x_1898_)
{
case 5:
{
uint8_t v___x_1899_; 
v___x_1899_ = 1;
return v___x_1899_;
}
case 6:
{
uint8_t v___x_1900_; 
v___x_1900_ = 1;
return v___x_1900_;
}
default: 
{
uint8_t v___x_1901_; 
v___x_1901_ = 0;
return v___x_1901_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine___boxed(lean_object* v_x_1902_){
_start:
{
uint8_t v_x_35__boxed_1903_; uint8_t v_res_1904_; lean_object* v_r_1905_; 
v_x_35__boxed_1903_ = lean_unbox(v_x_1902_);
v_res_1904_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_x_35__boxed_1903_);
v_r_1905_ = lean_box(v_res_1904_);
return v_r_1905_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(uint8_t v_x_1906_){
_start:
{
if (v_x_1906_ == 6)
{
uint8_t v___x_1907_; 
v___x_1907_ = 0;
return v___x_1907_;
}
else
{
uint8_t v___x_1908_; 
v___x_1908_ = 1;
return v___x_1908_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_interruptsParagraph___boxed(lean_object* v_x_1909_){
_start:
{
uint8_t v_x_33__boxed_1910_; uint8_t v_res_1911_; lean_object* v_r_1912_; 
v_x_33__boxed_1910_ = lean_unbox(v_x_1909_);
v_res_1911_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v_x_33__boxed_1910_);
v_r_1912_ = lean_box(v_res_1911_);
return v_r_1912_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(lean_object* v_s_1913_, lean_object* v_line_1914_, lean_object* v_x_1915_){
_start:
{
if (lean_obj_tag(v_x_1915_) == 0)
{
uint8_t v___x_1916_; 
v___x_1916_ = 0;
return v___x_1916_;
}
else
{
lean_object* v_head_1917_; lean_object* v_tail_1918_; uint8_t v___x_1919_; uint8_t v___x_1920_; 
v_head_1917_ = lean_ctor_get(v_x_1915_, 0);
v_tail_1918_ = lean_ctor_get(v_x_1915_, 1);
v___x_1919_ = 1;
v___x_1920_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1913_, v_line_1914_, v_head_1917_, v___x_1919_);
if (v___x_1920_ == 0)
{
v_x_1915_ = v_tail_1918_;
goto _start;
}
else
{
return v___x_1920_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0___boxed(lean_object* v_s_1922_, lean_object* v_line_1923_, lean_object* v_x_1924_){
_start:
{
uint8_t v_res_1925_; lean_object* v_r_1926_; 
v_res_1925_ = l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(v_s_1922_, v_line_1923_, v_x_1924_);
lean_dec(v_x_1924_);
lean_dec_ref(v_line_1923_);
lean_dec_ref(v_s_1922_);
v_r_1926_ = lean_box(v_res_1925_);
return v_r_1926_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endConditionMet(lean_object* v_s_1947_, uint8_t v_kind_1948_, lean_object* v_line_1949_){
_start:
{
switch(v_kind_1948_)
{
case 0:
{
lean_object* v___x_1950_; uint8_t v___x_1951_; 
v___x_1950_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__7));
v___x_1951_ = l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(v_s_1947_, v_line_1949_, v___x_1950_);
return v___x_1951_;
}
case 1:
{
lean_object* v___x_1952_; uint8_t v___x_1953_; uint8_t v___x_1954_; 
v___x_1952_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__8));
v___x_1953_ = 0;
v___x_1954_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1947_, v_line_1949_, v___x_1952_, v___x_1953_);
return v___x_1954_;
}
case 2:
{
lean_object* v___x_1955_; uint8_t v___x_1956_; uint8_t v___x_1957_; 
v___x_1955_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__9));
v___x_1956_ = 0;
v___x_1957_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1947_, v_line_1949_, v___x_1955_, v___x_1956_);
return v___x_1957_;
}
case 3:
{
lean_object* v___x_1958_; uint8_t v___x_1959_; uint8_t v___x_1960_; 
v___x_1958_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__10));
v___x_1959_ = 0;
v___x_1960_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1947_, v_line_1949_, v___x_1958_, v___x_1959_);
return v___x_1960_;
}
case 4:
{
lean_object* v___x_1961_; uint8_t v___x_1962_; uint8_t v___x_1963_; 
v___x_1961_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__11));
v___x_1962_ = 0;
v___x_1963_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1947_, v_line_1949_, v___x_1961_, v___x_1962_);
return v___x_1963_;
}
default: 
{
uint8_t v___x_1964_; 
v___x_1964_ = 0;
return v___x_1964_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___boxed(lean_object* v_s_1965_, lean_object* v_kind_1966_, lean_object* v_line_1967_){
_start:
{
uint8_t v_kind_boxed_1968_; uint8_t v_res_1969_; lean_object* v_r_1970_; 
v_kind_boxed_1968_ = lean_unbox(v_kind_1966_);
v_res_1969_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_1965_, v_kind_boxed_1968_, v_line_1967_);
lean_dec_ref(v_line_1967_);
lean_dec_ref(v_s_1965_);
v_r_1970_ = lean_box(v_res_1969_);
return v_r_1970_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Option(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_State(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__3___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__4___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1);
l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1 = _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1);
l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1 = _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1();
lean_mark_persistent(l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1);
l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1 = _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1);
l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1 = _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1);
l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1 = _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1);
l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1 = _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1);
l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1 = _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1);
l_Lean_Markdown_instInhabitedHtmlBlockKind_default = _init_l_Lean_Markdown_instInhabitedHtmlBlockKind_default();
l_Lean_Markdown_instInhabitedHtmlBlockKind = _init_l_Lean_Markdown_instInhabitedHtmlBlockKind();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Control_Option(uint8_t builtin);
lean_object* initialize_Init_Control_State(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_Html(builtin);
}
#ifdef __cplusplus
}
#endif
