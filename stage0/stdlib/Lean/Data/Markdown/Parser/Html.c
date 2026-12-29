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
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineCursor_drop1(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_InlineCursor_isEmpty___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_101_) == 1)
{
lean_object* v_val_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_133_; 
v_val_102_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_133_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_133_ == 0)
{
v___x_104_ = v___x_101_;
v_isShared_105_ = v_isSharedCheck_133_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_val_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_133_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
uint8_t v___x_106_; 
v___x_106_ = lean_unbox(v_snd_99_);
if (v___x_106_ == 0)
{
lean_object* v_snd_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_119_; 
lean_dec(v_snd_99_);
lean_dec(v_fst_98_);
v_snd_107_ = lean_ctor_get(v_val_102_, 1);
v_isSharedCheck_119_ = !lean_is_exclusive(v_val_102_);
if (v_isSharedCheck_119_ == 0)
{
lean_object* v_unused_120_; 
v_unused_120_ = lean_ctor_get(v_val_102_, 0);
lean_dec(v_unused_120_);
v___x_109_ = v_val_102_;
v_isShared_110_ = v_isSharedCheck_119_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_snd_107_);
lean_dec(v_val_102_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_119_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
uint8_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_111_ = 1;
v___x_112_ = lean_box(v___x_111_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 1, v___x_112_);
lean_ctor_set(v___x_109_, 0, v_snd_107_);
v___x_114_ = v___x_109_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_snd_107_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v___x_112_);
v___x_114_ = v_reuseFailAlloc_118_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_116_; 
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 0, v___x_114_);
v___x_116_ = v___x_104_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___x_114_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
}
else
{
lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_130_; 
v_isSharedCheck_130_ = !lean_is_exclusive(v_val_102_);
if (v_isSharedCheck_130_ == 0)
{
lean_object* v_unused_131_; lean_object* v_unused_132_; 
v_unused_131_ = lean_ctor_get(v_val_102_, 1);
lean_dec(v_unused_131_);
v_unused_132_ = lean_ctor_get(v_val_102_, 0);
lean_dec(v_unused_132_);
v___x_122_ = v_val_102_;
v_isShared_123_ = v_isSharedCheck_130_;
goto v_resetjp_121_;
}
else
{
lean_dec(v_val_102_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_130_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_125_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v_snd_99_);
lean_ctor_set(v___x_122_, 0, v_fst_98_);
v___x_125_ = v___x_122_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_fst_98_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_snd_99_);
v___x_125_ = v_reuseFailAlloc_129_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_127_; 
if (v_isShared_105_ == 0)
{
lean_ctor_set_tag(v___x_104_, 0);
lean_ctor_set(v___x_104_, 0, v___x_125_);
v___x_127_ = v___x_104_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_125_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
}
}
}
else
{
lean_object* v___x_134_; lean_object* v___x_135_; 
lean_dec(v___x_101_);
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v_fst_98_);
lean_ctor_set(v___x_134_, 1, v_snd_99_);
v___x_135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
return v___x_135_;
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
if (lean_obj_tag(v___x_162_) == 1)
{
lean_object* v_val_163_; uint32_t v___x_164_; uint32_t v___x_165_; uint8_t v___x_166_; 
v_val_163_ = lean_ctor_get(v___x_162_, 0);
v___x_164_ = 32;
v___x_165_ = lean_unbox_uint32(v_val_163_);
v___x_166_ = lean_uint32_dec_eq(v___x_165_, v___x_164_);
if (v___x_166_ == 0)
{
uint32_t v___x_167_; uint32_t v___x_168_; uint8_t v___x_169_; 
v___x_167_ = 9;
v___x_168_ = lean_unbox_uint32(v_val_163_);
v___x_169_ = lean_uint32_dec_eq(v___x_168_, v___x_167_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(v_s_153_, v_fst_160_, v_snd_161_, v___x_162_);
lean_dec_ref_known(v___x_162_, 1);
v___y_156_ = v___x_170_;
goto v___jp_155_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; 
lean_dec_ref_known(v___x_162_, 1);
v___x_171_ = lean_box(0);
v___x_172_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(v_s_153_, v_fst_160_, v_snd_161_, v___x_171_);
v___y_156_ = v___x_172_;
goto v___jp_155_;
}
}
else
{
lean_object* v___x_173_; lean_object* v___x_174_; 
lean_dec_ref_known(v___x_162_, 1);
v___x_173_ = lean_box(0);
v___x_174_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__1(v_s_153_, v_fst_160_, v_snd_161_, v___x_173_);
v___y_156_ = v___x_174_;
goto v___jp_155_;
}
}
else
{
lean_object* v___x_175_; 
v___x_175_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace_spec__0___redArg___lam__0(v_s_153_, v_fst_160_, v_snd_161_, v___x_162_);
lean_dec(v___x_162_);
v___y_156_ = v___x_175_;
goto v___jp_155_;
}
v___jp_155_:
{
if (lean_ptr_tag(v___y_156_) == 0)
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
if (!lean_is_scalar(v_x_197_))
{
if (!lean_is_scalar(v_x_198_))
{
lean_object* v_val_202_; lean_object* v_val_203_; uint32_t v___x_204_; uint32_t v___x_205_; uint8_t v___x_206_; 
v_val_202_ = lean_ctor_get(v_x_197_, 0);
v_val_203_ = lean_ctor_get(v_x_198_, 0);
v___x_204_ = lean_unbox_uint32(v_val_202_);
v___x_205_ = lean_unbox_uint32(v_val_203_);
v___x_206_ = lean_uint32_dec_eq(v___x_204_, v___x_205_);
return v___x_206_;
}
else
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
}
else
{
if (!lean_is_scalar(v_x_198_))
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
else
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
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
if (!lean_is_scalar(v_x_213_))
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
else
{
lean_object* v___x_214_; 
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v_x_212_);
return v___x_214_;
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
if (lean_obj_tag(v___x_244_) == 1)
{
lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v___x_245_);
v___x_247_ = v___x_240_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_snd_238_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
return v___x_247_;
}
}
else
{
lean_object* v___x_249_; lean_object* v___x_251_; 
lean_dec(v___x_244_);
v___x_249_ = l_Lean_Markdown_InlineCursor_drop1(v_s_235_, v_snd_238_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v___x_249_);
lean_ctor_set(v___x_240_, 0, v___x_242_);
v___x_251_ = v___x_240_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v___x_249_);
v___x_251_ = v_reuseFailAlloc_253_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
v_a_237_ = v___x_251_;
goto _start;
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
if (!lean_is_scalar(v_fst_269_))
{
lean_object* v_val_270_; 
v_val_270_ = lean_ctor_get(v_fst_269_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v_fst_269_, 1);
return v_val_270_;
}
else
{
return v___x_266_;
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
case 3:
{
lean_object* v___x_388_; 
v___x_388_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0);
return v___x_388_;
}
default: LEAN_UNREACHABLE();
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
case 3:
{
lean_object* v_declaration_x3f_397_; 
v_declaration_x3f_397_ = lean_ctor_get(v_memo_392_, 3);
lean_inc(v_declaration_x3f_397_);
return v_declaration_x3f_397_;
}
default: LEAN_UNREACHABLE();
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
case 3:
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
default: LEAN_UNREACHABLE();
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
lean_object* v___x_503_; 
v___x_503_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_failedFrom_x3f___redArg(v_a_494_, v_closer_493_);
if (!lean_is_scalar(v___x_503_))
{
lean_object* v_val_504_; lean_object* v_startPos_505_; uint8_t v___x_506_; 
v_val_504_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_val_504_);
lean_dec_ref_known(v___x_503_, 1);
v_startPos_505_ = lean_ctor_get(v_cur_492_, 2);
v___x_506_ = lean_nat_dec_le(v_val_504_, v_startPos_505_);
lean_dec(v_val_504_);
if (v___x_506_ == 0)
{
goto v___jp_495_;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; 
lean_dec_ref(v_cur_492_);
v___x_507_ = lean_box(0);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
lean_ctor_set(v___x_508_, 1, v_a_494_);
return v___x_508_;
}
}
else
{
goto v___jp_495_;
}
v___jp_495_:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars(v_closer_493_);
lean_inc_ref(v_cur_492_);
v___x_497_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_491_, v_cur_492_, v___x_496_);
lean_dec(v___x_496_);
if (lean_obj_tag(v___x_497_) == 1)
{
lean_object* v___x_498_; 
lean_dec_ref(v_cur_492_);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v_a_494_);
return v___x_498_;
}
else
{
lean_object* v_startPos_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
lean_dec(v___x_497_);
v_startPos_499_ = lean_ctor_get(v_cur_492_, 2);
lean_inc(v_startPos_499_);
lean_dec_ref(v_cur_492_);
v___x_500_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlScanMemo_recordFailure___redArg(v_a_494_, v_closer_493_, v_startPos_499_);
v___x_501_ = lean_box(0);
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
lean_ctor_set(v___x_502_, 1, v___x_500_);
return v___x_502_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser___boxed(lean_object* v_s_509_, lean_object* v_cur_510_, lean_object* v_closer_511_, lean_object* v_a_512_){
_start:
{
uint8_t v_closer_boxed_513_; lean_object* v_res_514_; 
v_closer_boxed_513_ = lean_unbox(v_closer_511_);
v_res_514_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_509_, v_cur_510_, v_closer_boxed_513_, v_a_512_);
lean_dec_ref(v_s_509_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(lean_object* v_s_515_, lean_object* v_q_516_, lean_object* v_lineEnd_517_){
_start:
{
uint8_t v___x_518_; 
v___x_518_ = lean_nat_dec_lt(v_q_516_, v_lineEnd_517_);
if (v___x_518_ == 0)
{
return v_q_516_;
}
else
{
lean_object* v_str_519_; lean_object* v_startInclusive_520_; lean_object* v___x_521_; uint32_t v___x_522_; uint8_t v___x_523_; 
v_str_519_ = lean_ctor_get(v_s_515_, 0);
v_startInclusive_520_ = lean_ctor_get(v_s_515_, 1);
v___x_521_ = lean_nat_add(v_startInclusive_520_, v_q_516_);
v___x_522_ = lean_string_utf8_get_fast(v_str_519_, v___x_521_);
v___x_523_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(v___x_522_);
if (v___x_523_ == 0)
{
lean_dec(v___x_521_);
return v_q_516_;
}
else
{
lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v_q_516_);
v___x_524_ = lean_string_utf8_next_fast(v_str_519_, v___x_521_);
lean_dec(v___x_521_);
v___x_525_ = lean_nat_sub(v___x_524_, v_startInclusive_520_);
v_q_516_ = v___x_525_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0___boxed(lean_object* v_s_527_, lean_object* v_q_528_, lean_object* v_lineEnd_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(v_s_527_, v_q_528_, v_lineEnd_529_);
lean_dec(v_lineEnd_529_);
lean_dec_ref(v_s_527_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(lean_object* v_s_531_, lean_object* v_cur_532_){
_start:
{
lean_object* v_source_533_; lean_object* v_line_534_; lean_object* v_startPos_535_; lean_object* v_stopPos_536_; lean_object* v___y_538_; lean_object* v___x_579_; uint8_t v___x_580_; 
v_source_533_ = lean_ctor_get(v_cur_532_, 0);
v_line_534_ = lean_ctor_get(v_cur_532_, 1);
v_startPos_535_ = lean_ctor_get(v_cur_532_, 2);
v_stopPos_536_ = lean_ctor_get(v_cur_532_, 3);
v___x_579_ = lean_array_get_size(v_source_533_);
v___x_580_ = lean_nat_dec_lt(v_line_534_, v___x_579_);
if (v___x_580_ == 0)
{
lean_inc(v_stopPos_536_);
v___y_538_ = v_stopPos_536_;
goto v___jp_537_;
}
else
{
lean_object* v___x_581_; lean_object* v_endExclusive_582_; uint8_t v___x_583_; 
v___x_581_ = lean_array_fget_borrowed(v_source_533_, v_line_534_);
v_endExclusive_582_ = lean_ctor_get(v___x_581_, 1);
v___x_583_ = lean_nat_dec_lt(v_endExclusive_582_, v_stopPos_536_);
if (v___x_583_ == 0)
{
lean_inc(v_stopPos_536_);
v___y_538_ = v_stopPos_536_;
goto v___jp_537_;
}
else
{
lean_inc(v_endExclusive_582_);
v___y_538_ = v_endExclusive_582_;
goto v___jp_537_;
}
}
v___jp_537_:
{
lean_object* v_pos_539_; uint8_t v___x_540_; 
lean_inc(v_startPos_535_);
v_pos_539_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0_spec__0(v_s_531_, v_startPos_535_, v___y_538_);
v___x_540_ = lean_nat_dec_lt(v_pos_539_, v___y_538_);
if (v___x_540_ == 0)
{
uint8_t v_decide_541_; 
v_decide_541_ = lean_nat_dec_eq(v___y_538_, v_stopPos_536_);
if (v_decide_541_ == 0)
{
lean_object* v___x_542_; 
lean_dec(v_pos_539_);
v___x_542_ = l_String_Slice_Pos_prev_x3f(v_s_531_, v___y_538_);
lean_dec(v___y_538_);
if (!lean_is_scalar(v___x_542_))
{
lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_552_; 
lean_inc(v_stopPos_536_);
lean_inc(v_line_534_);
lean_inc_ref(v_source_533_);
v_isSharedCheck_552_ = !lean_is_exclusive(v_cur_532_);
if (v_isSharedCheck_552_ == 0)
{
lean_object* v_unused_553_; lean_object* v_unused_554_; lean_object* v_unused_555_; lean_object* v_unused_556_; 
v_unused_553_ = lean_ctor_get(v_cur_532_, 3);
lean_dec(v_unused_553_);
v_unused_554_ = lean_ctor_get(v_cur_532_, 2);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_cur_532_, 1);
lean_dec(v_unused_555_);
v_unused_556_ = lean_ctor_get(v_cur_532_, 0);
lean_dec(v_unused_556_);
v___x_544_ = v_cur_532_;
v_isShared_545_ = v_isSharedCheck_552_;
goto v_resetjp_543_;
}
else
{
lean_dec(v_cur_532_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_552_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_val_546_; lean_object* v___x_548_; 
v_val_546_ = lean_ctor_get(v___x_542_, 0);
lean_inc(v_val_546_);
lean_dec_ref_known(v___x_542_, 1);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 2, v_val_546_);
v___x_548_ = v___x_544_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_source_533_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_line_534_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_val_546_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_stopPos_536_);
v___x_548_ = v_reuseFailAlloc_551_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; 
v___x_549_ = l_Lean_Markdown_InlineCursor_drop1(v_s_531_, v___x_548_);
v_cur_532_ = v___x_549_;
goto _start;
}
}
}
else
{
return v_cur_532_;
}
}
else
{
lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_563_; 
lean_inc(v_stopPos_536_);
lean_inc(v_line_534_);
lean_inc_ref(v_source_533_);
lean_dec(v___y_538_);
v_isSharedCheck_563_ = !lean_is_exclusive(v_cur_532_);
if (v_isSharedCheck_563_ == 0)
{
lean_object* v_unused_564_; lean_object* v_unused_565_; lean_object* v_unused_566_; lean_object* v_unused_567_; 
v_unused_564_ = lean_ctor_get(v_cur_532_, 3);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_cur_532_, 2);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_cur_532_, 1);
lean_dec(v_unused_566_);
v_unused_567_ = lean_ctor_get(v_cur_532_, 0);
lean_dec(v_unused_567_);
v___x_558_ = v_cur_532_;
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
else
{
lean_dec(v_cur_532_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_561_; 
if (v_isShared_559_ == 0)
{
lean_ctor_set(v___x_558_, 2, v_pos_539_);
v___x_561_ = v___x_558_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_source_533_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_line_534_);
lean_ctor_set(v_reuseFailAlloc_562_, 2, v_pos_539_);
lean_ctor_set(v_reuseFailAlloc_562_, 3, v_stopPos_536_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
else
{
lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_574_; 
lean_inc(v_stopPos_536_);
lean_inc(v_line_534_);
lean_inc_ref(v_source_533_);
lean_dec(v___y_538_);
v_isSharedCheck_574_ = !lean_is_exclusive(v_cur_532_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; 
v_unused_575_ = lean_ctor_get(v_cur_532_, 3);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_cur_532_, 2);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_cur_532_, 1);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_cur_532_, 0);
lean_dec(v_unused_578_);
v___x_569_ = v_cur_532_;
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
else
{
lean_dec(v_cur_532_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_572_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 2, v_pos_539_);
v___x_572_ = v___x_569_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_source_533_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_line_534_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v_pos_539_);
lean_ctor_set(v_reuseFailAlloc_573_, 3, v_stopPos_536_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0___boxed(lean_object* v_s_584_, lean_object* v_cur_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(v_s_584_, v_cur_585_);
lean_dec_ref(v_s_584_);
return v_res_586_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_587_; lean_object* v___x_588_; 
v___x_587_ = 39;
v___x_588_ = lean_box_uint32(v___x_587_);
return v___x_588_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_box(0);
v___x_590_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0___boxed__const__1;
v___x_591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v___x_589_);
return v___x_591_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_592_; lean_object* v___x_593_; 
v___x_592_ = 34;
v___x_593_ = lean_box_uint32(v___x_592_);
return v___x_593_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1(void){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_594_ = lean_box(0);
v___x_595_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1___boxed__const__1;
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___x_594_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(lean_object* v_s_597_, lean_object* v_cur_598_){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_597_, v_cur_598_);
if (!lean_is_scalar(v___x_599_))
{
lean_object* v_val_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_624_; 
v_val_601_ = lean_ctor_get(v___x_599_, 0);
v_isSharedCheck_624_ = !lean_is_exclusive(v___x_599_);
if (v_isSharedCheck_624_ == 0)
{
v___x_603_ = v___x_599_;
v_isShared_604_ = v_isSharedCheck_624_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_val_601_);
lean_dec(v___x_599_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_624_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
uint32_t v___x_605_; uint32_t v___x_606_; uint8_t v___x_607_; 
v___x_605_ = 34;
v___x_606_ = lean_unbox_uint32(v_val_601_);
v___x_607_ = lean_uint32_dec_eq(v___x_606_, v___x_605_);
if (v___x_607_ == 0)
{
uint32_t v___x_608_; uint32_t v___x_609_; uint8_t v___x_610_; 
v___x_608_ = 39;
v___x_609_ = lean_unbox_uint32(v_val_601_);
v___x_610_ = lean_uint32_dec_eq(v___x_609_, v___x_608_);
if (v___x_610_ == 0)
{
uint32_t v___x_611_; uint8_t v___x_612_; 
v___x_611_ = lean_unbox_uint32(v_val_601_);
lean_dec(v_val_601_);
v___x_612_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isUnquotedValueChar(v___x_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
lean_del_object(v___x_603_);
lean_dec_ref(v_cur_598_);
v___x_613_ = lean_box(0);
return v___x_613_;
}
else
{
lean_object* v___x_614_; lean_object* v___x_616_; 
v___x_614_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f_spec__0(v_s_597_, v_cur_598_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_614_);
v___x_616_ = v___x_603_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_614_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
else
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
lean_del_object(v___x_603_);
lean_dec(v_val_601_);
v___x_618_ = l_Lean_Markdown_InlineCursor_drop1(v_s_597_, v_cur_598_);
v___x_619_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__0);
v___x_620_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_597_, v___x_618_, v___x_619_);
return v___x_620_;
}
}
else
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
lean_del_object(v___x_603_);
lean_dec(v_val_601_);
v___x_621_ = l_Lean_Markdown_InlineCursor_drop1(v_s_597_, v_cur_598_);
v___x_622_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___closed__1);
v___x_623_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePast(v_s_597_, v___x_621_, v___x_622_);
return v___x_623_;
}
}
}
else
{
lean_object* v___x_600_; 
lean_dec_ref(v_cur_598_);
v___x_600_ = lean_box(0);
return v___x_600_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f___boxed(lean_object* v_s_625_, lean_object* v_cur_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(v_s_625_, v_cur_626_);
lean_dec_ref(v_s_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(lean_object* v_s_628_, lean_object* v_q_629_, lean_object* v_lineEnd_630_){
_start:
{
uint8_t v___x_631_; 
v___x_631_ = lean_nat_dec_lt(v_q_629_, v_lineEnd_630_);
if (v___x_631_ == 0)
{
return v_q_629_;
}
else
{
lean_object* v_str_632_; lean_object* v_startInclusive_633_; lean_object* v___x_634_; uint32_t v___x_635_; uint8_t v___x_636_; 
v_str_632_ = lean_ctor_get(v_s_628_, 0);
v_startInclusive_633_ = lean_ctor_get(v_s_628_, 1);
v___x_634_ = lean_nat_add(v_startInclusive_633_, v_q_629_);
v___x_635_ = lean_string_utf8_get_fast(v_str_632_, v___x_634_);
v___x_636_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameChar(v___x_635_);
if (v___x_636_ == 0)
{
lean_dec(v___x_634_);
return v_q_629_;
}
else
{
lean_object* v___x_637_; lean_object* v___x_638_; 
lean_dec(v_q_629_);
v___x_637_ = lean_string_utf8_next_fast(v_str_632_, v___x_634_);
lean_dec(v___x_634_);
v___x_638_ = lean_nat_sub(v___x_637_, v_startInclusive_633_);
v_q_629_ = v___x_638_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2___boxed(lean_object* v_s_640_, lean_object* v_q_641_, lean_object* v_lineEnd_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(v_s_640_, v_q_641_, v_lineEnd_642_);
lean_dec(v_lineEnd_642_);
lean_dec_ref(v_s_640_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(lean_object* v_s_644_, lean_object* v_cur_645_){
_start:
{
lean_object* v_source_646_; lean_object* v_line_647_; lean_object* v_startPos_648_; lean_object* v_stopPos_649_; lean_object* v___y_651_; lean_object* v___x_692_; uint8_t v___x_693_; 
v_source_646_ = lean_ctor_get(v_cur_645_, 0);
v_line_647_ = lean_ctor_get(v_cur_645_, 1);
v_startPos_648_ = lean_ctor_get(v_cur_645_, 2);
v_stopPos_649_ = lean_ctor_get(v_cur_645_, 3);
v___x_692_ = lean_array_get_size(v_source_646_);
v___x_693_ = lean_nat_dec_lt(v_line_647_, v___x_692_);
if (v___x_693_ == 0)
{
lean_inc(v_stopPos_649_);
v___y_651_ = v_stopPos_649_;
goto v___jp_650_;
}
else
{
lean_object* v___x_694_; lean_object* v_endExclusive_695_; uint8_t v___x_696_; 
v___x_694_ = lean_array_fget_borrowed(v_source_646_, v_line_647_);
v_endExclusive_695_ = lean_ctor_get(v___x_694_, 1);
v___x_696_ = lean_nat_dec_lt(v_endExclusive_695_, v_stopPos_649_);
if (v___x_696_ == 0)
{
lean_inc(v_stopPos_649_);
v___y_651_ = v_stopPos_649_;
goto v___jp_650_;
}
else
{
lean_inc(v_endExclusive_695_);
v___y_651_ = v_endExclusive_695_;
goto v___jp_650_;
}
}
v___jp_650_:
{
lean_object* v_pos_652_; uint8_t v___x_653_; 
lean_inc(v_startPos_648_);
v_pos_652_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1_spec__2(v_s_644_, v_startPos_648_, v___y_651_);
v___x_653_ = lean_nat_dec_lt(v_pos_652_, v___y_651_);
if (v___x_653_ == 0)
{
uint8_t v_decide_654_; 
v_decide_654_ = lean_nat_dec_eq(v___y_651_, v_stopPos_649_);
if (v_decide_654_ == 0)
{
lean_object* v___x_655_; 
lean_dec(v_pos_652_);
v___x_655_ = l_String_Slice_Pos_prev_x3f(v_s_644_, v___y_651_);
lean_dec(v___y_651_);
if (!lean_is_scalar(v___x_655_))
{
lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_665_; 
lean_inc(v_stopPos_649_);
lean_inc(v_line_647_);
lean_inc_ref(v_source_646_);
v_isSharedCheck_665_ = !lean_is_exclusive(v_cur_645_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; lean_object* v_unused_667_; lean_object* v_unused_668_; lean_object* v_unused_669_; 
v_unused_666_ = lean_ctor_get(v_cur_645_, 3);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_cur_645_, 2);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_cur_645_, 1);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_cur_645_, 0);
lean_dec(v_unused_669_);
v___x_657_ = v_cur_645_;
v_isShared_658_ = v_isSharedCheck_665_;
goto v_resetjp_656_;
}
else
{
lean_dec(v_cur_645_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_665_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v_val_659_; lean_object* v___x_661_; 
v_val_659_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_val_659_);
lean_dec_ref_known(v___x_655_, 1);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 2, v_val_659_);
v___x_661_ = v___x_657_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_source_646_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_line_647_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v_val_659_);
lean_ctor_set(v_reuseFailAlloc_664_, 3, v_stopPos_649_);
v___x_661_ = v_reuseFailAlloc_664_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_Markdown_InlineCursor_drop1(v_s_644_, v___x_661_);
v_cur_645_ = v___x_662_;
goto _start;
}
}
}
else
{
return v_cur_645_;
}
}
else
{
lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_676_; 
lean_inc(v_stopPos_649_);
lean_inc(v_line_647_);
lean_inc_ref(v_source_646_);
lean_dec(v___y_651_);
v_isSharedCheck_676_ = !lean_is_exclusive(v_cur_645_);
if (v_isSharedCheck_676_ == 0)
{
lean_object* v_unused_677_; lean_object* v_unused_678_; lean_object* v_unused_679_; lean_object* v_unused_680_; 
v_unused_677_ = lean_ctor_get(v_cur_645_, 3);
lean_dec(v_unused_677_);
v_unused_678_ = lean_ctor_get(v_cur_645_, 2);
lean_dec(v_unused_678_);
v_unused_679_ = lean_ctor_get(v_cur_645_, 1);
lean_dec(v_unused_679_);
v_unused_680_ = lean_ctor_get(v_cur_645_, 0);
lean_dec(v_unused_680_);
v___x_671_ = v_cur_645_;
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
else
{
lean_dec(v_cur_645_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 2, v_pos_652_);
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_source_646_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_line_647_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_pos_652_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v_stopPos_649_);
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
lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_687_; 
lean_inc(v_stopPos_649_);
lean_inc(v_line_647_);
lean_inc_ref(v_source_646_);
lean_dec(v___y_651_);
v_isSharedCheck_687_ = !lean_is_exclusive(v_cur_645_);
if (v_isSharedCheck_687_ == 0)
{
lean_object* v_unused_688_; lean_object* v_unused_689_; lean_object* v_unused_690_; lean_object* v_unused_691_; 
v_unused_688_ = lean_ctor_get(v_cur_645_, 3);
lean_dec(v_unused_688_);
v_unused_689_ = lean_ctor_get(v_cur_645_, 2);
lean_dec(v_unused_689_);
v_unused_690_ = lean_ctor_get(v_cur_645_, 1);
lean_dec(v_unused_690_);
v_unused_691_ = lean_ctor_get(v_cur_645_, 0);
lean_dec(v_unused_691_);
v___x_682_ = v_cur_645_;
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
else
{
lean_dec(v_cur_645_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_685_; 
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 2, v_pos_652_);
v___x_685_ = v___x_682_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_source_646_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v_line_647_);
lean_ctor_set(v_reuseFailAlloc_686_, 2, v_pos_652_);
lean_ctor_set(v_reuseFailAlloc_686_, 3, v_stopPos_649_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1___boxed(lean_object* v_s_697_, lean_object* v_cur_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(v_s_697_, v_cur_698_);
lean_dec_ref(v_s_697_);
return v_res_699_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__0___boxed__const__1;
v___x_701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
return v___x_701_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_702_; lean_object* v___x_703_; 
v___x_702_ = 47;
v___x_703_ = lean_box_uint32(v___x_702_);
return v___x_703_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1___boxed__const__1;
v___x_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_705_, 0, v___x_704_);
return v___x_705_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_706_; lean_object* v___x_707_; 
v___x_706_ = 61;
v___x_707_ = lean_box_uint32(v___x_706_);
return v___x_707_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2___boxed__const__1;
v___x_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(lean_object* v_s_710_, lean_object* v_a_711_){
_start:
{
lean_object* v_snd_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_756_; 
v_snd_712_ = lean_ctor_get(v_a_711_, 1);
v_isSharedCheck_756_ = !lean_is_exclusive(v_a_711_);
if (v_isSharedCheck_756_ == 0)
{
lean_object* v_unused_757_; 
v_unused_757_ = lean_ctor_get(v_a_711_, 0);
lean_dec(v_unused_757_);
v___x_714_ = v_a_711_;
v_isShared_715_ = v_isSharedCheck_756_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_snd_712_);
lean_dec(v_a_711_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_756_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___y_717_; lean_object* v___x_728_; lean_object* v_startPos_734_; lean_object* v_startPos_735_; uint8_t v_decide_736_; 
lean_inc(v_snd_712_);
v___x_728_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_710_, v_snd_712_);
v_startPos_734_ = lean_ctor_get(v___x_728_, 2);
v_startPos_735_ = lean_ctor_get(v_snd_712_, 2);
v_decide_736_ = lean_nat_dec_eq(v_startPos_734_, v_startPos_735_);
if (v_decide_736_ == 0)
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_710_, v___x_728_);
if (!lean_is_scalar(v___x_737_))
{
lean_object* v_val_738_; uint32_t v___x_739_; uint8_t v___x_740_; 
v_val_738_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_val_738_);
lean_dec_ref_known(v___x_737_, 1);
v___x_739_ = lean_unbox_uint32(v_val_738_);
lean_dec(v_val_738_);
v___x_740_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isAttributeNameStart(v___x_739_);
if (v___x_740_ == 0)
{
goto v___jp_729_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
lean_del_object(v___x_714_);
lean_dec(v_snd_712_);
v___x_741_ = lean_box(0);
v___x_742_ = l_Lean_Markdown_InlineCursor_drop1(v_s_710_, v___x_728_);
v___x_743_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__1(v_s_710_, v___x_742_);
lean_inc_ref(v___x_743_);
v___x_744_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_710_, v___x_743_);
v___x_745_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_710_, v___x_744_);
v___x_746_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__2);
v___x_747_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_745_, v___x_746_);
lean_dec(v___x_745_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; 
lean_dec_ref(v___x_744_);
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_741_);
lean_ctor_set(v___x_748_, 1, v___x_743_);
v_a_711_ = v___x_748_;
goto _start;
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
lean_dec_ref(v___x_743_);
v___x_750_ = l_Lean_Markdown_InlineCursor_drop1(v_s_710_, v___x_744_);
v___x_751_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_710_, v___x_750_);
v___x_752_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_parseAttributeValue_x3f(v_s_710_, v___x_751_);
if (!lean_is_scalar(v___x_752_))
{
lean_object* v_val_753_; lean_object* v___x_754_; 
v_val_753_ = lean_ctor_get(v___x_752_, 0);
lean_inc(v_val_753_);
lean_dec_ref_known(v___x_752_, 1);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_741_);
lean_ctor_set(v___x_754_, 1, v_val_753_);
v_a_711_ = v___x_754_;
goto _start;
}
else
{
return v___x_741_;
}
}
}
}
else
{
goto v___jp_729_;
}
}
else
{
goto v___jp_729_;
}
v___jp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v___x_718_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_710_, v___y_717_);
v___x_719_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_720_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_718_, v___x_719_);
lean_dec(v___x_718_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; 
lean_dec_ref(v___y_717_);
lean_del_object(v___x_714_);
lean_dec(v_snd_712_);
v___x_721_ = lean_box(0);
return v___x_721_;
}
else
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_725_; 
v___x_722_ = l_Lean_Markdown_InlineCursor_drop1(v_s_710_, v___y_717_);
v___x_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 0, v___x_723_);
v___x_725_ = v___x_714_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_snd_712_);
v___x_725_ = v_reuseFailAlloc_727_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_726_; 
v___x_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
return v___x_726_;
}
}
}
v___jp_729_:
{
lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_730_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_710_, v___x_728_);
v___x_731_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1);
v___x_732_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_730_, v___x_731_);
lean_dec(v___x_730_);
if (v___x_732_ == 0)
{
v___y_717_ = v___x_728_;
goto v___jp_716_;
}
else
{
lean_object* v___x_733_; 
v___x_733_ = l_Lean_Markdown_InlineCursor_drop1(v_s_710_, v___x_728_);
v___y_717_ = v___x_733_;
goto v___jp_716_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___boxed(lean_object* v_s_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_758_, v_a_759_);
lean_dec_ref(v_s_758_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(lean_object* v_s_761_, lean_object* v_q_762_, lean_object* v_lineEnd_763_){
_start:
{
uint8_t v___x_764_; 
v___x_764_ = lean_nat_dec_lt(v_q_762_, v_lineEnd_763_);
if (v___x_764_ == 0)
{
return v_q_762_;
}
else
{
lean_object* v_str_765_; lean_object* v_startInclusive_766_; lean_object* v___x_767_; uint32_t v___x_768_; uint8_t v___x_769_; 
v_str_765_ = lean_ctor_get(v_s_761_, 0);
v_startInclusive_766_ = lean_ctor_get(v_s_761_, 1);
v___x_767_ = lean_nat_add(v_startInclusive_766_, v_q_762_);
v___x_768_ = lean_string_utf8_get_fast(v_str_765_, v___x_767_);
v___x_769_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_isTagNameChar(v___x_768_);
if (v___x_769_ == 0)
{
lean_dec(v___x_767_);
return v_q_762_;
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; 
lean_dec(v_q_762_);
v___x_770_ = lean_string_utf8_next_fast(v_str_765_, v___x_767_);
lean_dec(v___x_767_);
v___x_771_ = lean_nat_sub(v___x_770_, v_startInclusive_766_);
v_q_762_ = v___x_771_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0___boxed(lean_object* v_s_773_, lean_object* v_q_774_, lean_object* v_lineEnd_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(v_s_773_, v_q_774_, v_lineEnd_775_);
lean_dec(v_lineEnd_775_);
lean_dec_ref(v_s_773_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(lean_object* v_s_777_, lean_object* v_cur_778_){
_start:
{
lean_object* v_source_779_; lean_object* v_line_780_; lean_object* v_startPos_781_; lean_object* v_stopPos_782_; lean_object* v___y_784_; lean_object* v___x_825_; uint8_t v___x_826_; 
v_source_779_ = lean_ctor_get(v_cur_778_, 0);
v_line_780_ = lean_ctor_get(v_cur_778_, 1);
v_startPos_781_ = lean_ctor_get(v_cur_778_, 2);
v_stopPos_782_ = lean_ctor_get(v_cur_778_, 3);
v___x_825_ = lean_array_get_size(v_source_779_);
v___x_826_ = lean_nat_dec_lt(v_line_780_, v___x_825_);
if (v___x_826_ == 0)
{
lean_inc(v_stopPos_782_);
v___y_784_ = v_stopPos_782_;
goto v___jp_783_;
}
else
{
lean_object* v___x_827_; lean_object* v_endExclusive_828_; uint8_t v___x_829_; 
v___x_827_ = lean_array_fget_borrowed(v_source_779_, v_line_780_);
v_endExclusive_828_ = lean_ctor_get(v___x_827_, 1);
v___x_829_ = lean_nat_dec_lt(v_endExclusive_828_, v_stopPos_782_);
if (v___x_829_ == 0)
{
lean_inc(v_stopPos_782_);
v___y_784_ = v_stopPos_782_;
goto v___jp_783_;
}
else
{
lean_inc(v_endExclusive_828_);
v___y_784_ = v_endExclusive_828_;
goto v___jp_783_;
}
}
v___jp_783_:
{
lean_object* v_pos_785_; uint8_t v___x_786_; 
lean_inc(v_startPos_781_);
v_pos_785_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0_spec__0(v_s_777_, v_startPos_781_, v___y_784_);
v___x_786_ = lean_nat_dec_lt(v_pos_785_, v___y_784_);
if (v___x_786_ == 0)
{
uint8_t v_decide_787_; 
v_decide_787_ = lean_nat_dec_eq(v___y_784_, v_stopPos_782_);
if (v_decide_787_ == 0)
{
lean_object* v___x_788_; 
lean_dec(v_pos_785_);
v___x_788_ = l_String_Slice_Pos_prev_x3f(v_s_777_, v___y_784_);
lean_dec(v___y_784_);
if (!lean_is_scalar(v___x_788_))
{
lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_798_; 
lean_inc(v_stopPos_782_);
lean_inc(v_line_780_);
lean_inc_ref(v_source_779_);
v_isSharedCheck_798_ = !lean_is_exclusive(v_cur_778_);
if (v_isSharedCheck_798_ == 0)
{
lean_object* v_unused_799_; lean_object* v_unused_800_; lean_object* v_unused_801_; lean_object* v_unused_802_; 
v_unused_799_ = lean_ctor_get(v_cur_778_, 3);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_cur_778_, 2);
lean_dec(v_unused_800_);
v_unused_801_ = lean_ctor_get(v_cur_778_, 1);
lean_dec(v_unused_801_);
v_unused_802_ = lean_ctor_get(v_cur_778_, 0);
lean_dec(v_unused_802_);
v___x_790_ = v_cur_778_;
v_isShared_791_ = v_isSharedCheck_798_;
goto v_resetjp_789_;
}
else
{
lean_dec(v_cur_778_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_798_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v_val_792_; lean_object* v___x_794_; 
v_val_792_ = lean_ctor_get(v___x_788_, 0);
lean_inc(v_val_792_);
lean_dec_ref_known(v___x_788_, 1);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 2, v_val_792_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v_source_779_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_line_780_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_val_792_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v_stopPos_782_);
v___x_794_ = v_reuseFailAlloc_797_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; 
v___x_795_ = l_Lean_Markdown_InlineCursor_drop1(v_s_777_, v___x_794_);
v_cur_778_ = v___x_795_;
goto _start;
}
}
}
else
{
return v_cur_778_;
}
}
else
{
lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
lean_inc(v_stopPos_782_);
lean_inc(v_line_780_);
lean_inc_ref(v_source_779_);
lean_dec(v___y_784_);
v_isSharedCheck_809_ = !lean_is_exclusive(v_cur_778_);
if (v_isSharedCheck_809_ == 0)
{
lean_object* v_unused_810_; lean_object* v_unused_811_; lean_object* v_unused_812_; lean_object* v_unused_813_; 
v_unused_810_ = lean_ctor_get(v_cur_778_, 3);
lean_dec(v_unused_810_);
v_unused_811_ = lean_ctor_get(v_cur_778_, 2);
lean_dec(v_unused_811_);
v_unused_812_ = lean_ctor_get(v_cur_778_, 1);
lean_dec(v_unused_812_);
v_unused_813_ = lean_ctor_get(v_cur_778_, 0);
lean_dec(v_unused_813_);
v___x_804_ = v_cur_778_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_dec(v_cur_778_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 2, v_pos_785_);
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_source_779_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_line_780_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v_pos_785_);
lean_ctor_set(v_reuseFailAlloc_808_, 3, v_stopPos_782_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
else
{
lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_820_; 
lean_inc(v_stopPos_782_);
lean_inc(v_line_780_);
lean_inc_ref(v_source_779_);
lean_dec(v___y_784_);
v_isSharedCheck_820_ = !lean_is_exclusive(v_cur_778_);
if (v_isSharedCheck_820_ == 0)
{
lean_object* v_unused_821_; lean_object* v_unused_822_; lean_object* v_unused_823_; lean_object* v_unused_824_; 
v_unused_821_ = lean_ctor_get(v_cur_778_, 3);
lean_dec(v_unused_821_);
v_unused_822_ = lean_ctor_get(v_cur_778_, 2);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v_cur_778_, 1);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_cur_778_, 0);
lean_dec(v_unused_824_);
v___x_815_ = v_cur_778_;
v_isShared_816_ = v_isSharedCheck_820_;
goto v_resetjp_814_;
}
else
{
lean_dec(v_cur_778_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_820_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_818_; 
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 2, v_pos_785_);
v___x_818_ = v___x_815_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_source_779_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_line_780_);
lean_ctor_set(v_reuseFailAlloc_819_, 2, v_pos_785_);
lean_ctor_set(v_reuseFailAlloc_819_, 3, v_stopPos_782_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
return v___x_818_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0___boxed(lean_object* v_s_830_, lean_object* v_cur_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_830_, v_cur_831_);
lean_dec_ref(v_s_830_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f(lean_object* v_s_833_, lean_object* v_cur_834_){
_start:
{
lean_object* v___x_835_; lean_object* v_cur_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_835_ = l_Lean_Markdown_InlineCursor_drop1(v_s_833_, v_cur_834_);
v_cur_836_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_833_, v___x_835_);
v___x_837_ = lean_box(0);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v_cur_836_);
v___x_839_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_833_, v___x_838_);
if (!lean_is_scalar(v___x_839_))
{
lean_object* v_val_840_; lean_object* v_fst_841_; 
v_val_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc(v_val_840_);
lean_dec_ref_known(v___x_839_, 1);
v_fst_841_ = lean_ctor_get(v_val_840_, 0);
lean_inc(v_fst_841_);
lean_dec(v_val_840_);
if (!lean_is_scalar(v_fst_841_))
{
return v_fst_841_;
}
else
{
return v___x_837_;
}
}
else
{
return v___x_837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseOpenTag_x3f___boxed(lean_object* v_s_842_, lean_object* v_cur_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Lean_Markdown_parseOpenTag_x3f(v_s_842_, v_cur_843_);
lean_dec_ref(v_s_842_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2(lean_object* v_s_845_, lean_object* v_inst_846_, lean_object* v_a_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg(v_s_845_, v_a_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___boxed(lean_object* v_s_849_, lean_object* v_inst_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2(v_s_849_, v_inst_850_, v_a_851_);
lean_dec_ref(v_s_849_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f(lean_object* v_s_853_, lean_object* v_cur_854_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_853_, v_cur_854_);
if (!lean_is_scalar(v___x_865_))
{
lean_object* v_val_867_; uint32_t v___x_877_; uint32_t v___x_878_; uint8_t v___x_879_; 
v_val_867_ = lean_ctor_get(v___x_865_, 0);
lean_inc(v_val_867_);
lean_dec_ref_known(v___x_865_, 1);
v___x_877_ = 65;
v___x_878_ = lean_unbox_uint32(v_val_867_);
v___x_879_ = lean_uint32_dec_le(v___x_877_, v___x_878_);
if (v___x_879_ == 0)
{
goto v___jp_868_;
}
else
{
uint32_t v___x_880_; uint32_t v___x_881_; uint8_t v___x_882_; 
v___x_880_ = 90;
v___x_881_ = lean_unbox_uint32(v_val_867_);
v___x_882_ = lean_uint32_dec_le(v___x_881_, v___x_880_);
if (v___x_882_ == 0)
{
goto v___jp_868_;
}
else
{
lean_dec(v_val_867_);
goto v___jp_855_;
}
}
v___jp_868_:
{
uint32_t v___x_869_; uint32_t v___x_870_; uint8_t v___x_871_; 
v___x_869_ = 97;
v___x_870_ = lean_unbox_uint32(v_val_867_);
v___x_871_ = lean_uint32_dec_le(v___x_869_, v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
lean_dec(v_val_867_);
lean_dec_ref(v_cur_854_);
v___x_872_ = lean_box(0);
return v___x_872_;
}
else
{
uint32_t v___x_873_; uint32_t v___x_874_; uint8_t v___x_875_; 
v___x_873_ = 122;
v___x_874_ = lean_unbox_uint32(v_val_867_);
lean_dec(v_val_867_);
v___x_875_ = lean_uint32_dec_le(v___x_874_, v___x_873_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_dec_ref(v_cur_854_);
v___x_876_ = lean_box(0);
return v___x_876_;
}
else
{
goto v___jp_855_;
}
}
}
}
else
{
lean_object* v___x_866_; 
lean_dec_ref(v_cur_854_);
v___x_866_ = lean_box(0);
return v___x_866_;
}
v___jp_855_:
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_856_ = l_Lean_Markdown_InlineCursor_drop1(v_s_853_, v_cur_854_);
v___x_857_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseOpenTag_x3f_spec__0(v_s_853_, v___x_856_);
v___x_858_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_skipTagWhitespace(v_s_853_, v___x_857_);
v___x_859_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_853_, v___x_858_);
v___x_860_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_861_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_859_, v___x_860_);
lean_dec(v___x_859_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; 
lean_dec_ref(v___x_858_);
v___x_862_ = lean_box(0);
return v___x_862_;
}
else
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = l_Lean_Markdown_InlineCursor_drop1(v_s_853_, v___x_858_);
v___x_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
return v___x_864_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseClosingTag_x3f___boxed(lean_object* v_s_883_, lean_object* v_cur_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_Lean_Markdown_parseClosingTag_x3f(v_s_883_, v_cur_884_);
lean_dec_ref(v_s_883_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f(lean_object* v_s_886_, lean_object* v_cur_887_, lean_object* v_a_888_){
_start:
{
uint8_t v___x_889_; lean_object* v___x_890_; 
v___x_889_ = 1;
v___x_890_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_886_, v_cur_887_, v___x_889_, v_a_888_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseProcessingInstruction_x3f___boxed(lean_object* v_s_891_, lean_object* v_cur_892_, lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
v_res_894_ = l_Lean_Markdown_parseProcessingInstruction_x3f(v_s_891_, v_cur_892_, v_a_893_);
lean_dec_ref(v_s_891_);
return v_res_894_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = lean_box(0);
v___x_896_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
lean_ctor_set(v___x_897_, 1, v___x_895_);
return v___x_897_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_898_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__0);
v___x_899_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1___boxed__const__1;
v___x_900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v___x_898_);
return v___x_900_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_901_; lean_object* v___x_902_; 
v___x_901_ = 91;
v___x_902_ = lean_box_uint32(v___x_901_);
return v___x_902_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_903_ = lean_box(0);
v___x_904_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1;
v___x_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v___x_903_);
return v___x_905_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1(void){
_start:
{
uint32_t v___x_906_; lean_object* v___x_907_; 
v___x_906_ = 65;
v___x_907_ = lean_box_uint32(v___x_906_);
return v___x_907_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_908_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2);
v___x_909_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1;
v___x_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v___x_908_);
return v___x_910_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1(void){
_start:
{
uint32_t v___x_911_; lean_object* v___x_912_; 
v___x_911_ = 84;
v___x_912_ = lean_box_uint32(v___x_911_);
return v___x_912_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4(void){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_913_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3);
v___x_914_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4___boxed__const__1;
v___x_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set(v___x_915_, 1, v___x_913_);
return v___x_915_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__4);
v___x_917_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__3___boxed__const__1;
v___x_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_917_);
lean_ctor_set(v___x_918_, 1, v___x_916_);
return v___x_918_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1(void){
_start:
{
uint32_t v___x_919_; lean_object* v___x_920_; 
v___x_919_ = 68;
v___x_920_ = lean_box_uint32(v___x_919_);
return v___x_920_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_921_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__5);
v___x_922_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6___boxed__const__1;
v___x_923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
lean_ctor_set(v___x_923_, 1, v___x_921_);
return v___x_923_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1(void){
_start:
{
uint32_t v___x_924_; lean_object* v___x_925_; 
v___x_924_ = 67;
v___x_925_ = lean_box_uint32(v___x_924_);
return v___x_925_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7(void){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_926_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__6);
v___x_927_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7___boxed__const__1;
v___x_928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v___x_926_);
return v___x_928_;
}
}
static lean_object* _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8(void){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_929_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__7);
v___x_930_ = l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__2___boxed__const__1;
v___x_931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v___x_929_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f(lean_object* v_s_932_, lean_object* v_cur_933_, lean_object* v_a_934_){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__1);
lean_inc_ref(v_cur_933_);
v___x_943_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_932_, v_cur_933_, v___x_942_);
if (lean_obj_tag(v___x_943_) == 1)
{
lean_object* v_val_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_961_; 
lean_dec_ref(v_cur_933_);
v_val_944_ = lean_ctor_get(v___x_943_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_943_);
if (v_isSharedCheck_961_ == 0)
{
v___x_946_ = v___x_943_;
v_isShared_947_ = v_isSharedCheck_961_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_val_944_);
lean_dec(v___x_943_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_961_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
v___x_948_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_932_, v_val_944_);
v___x_949_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__0);
v___x_950_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_948_, v___x_949_);
lean_dec(v___x_948_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; 
lean_del_object(v___x_946_);
v___x_951_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1, &l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_HtmlCloser_chars___closed__1);
lean_inc(v_val_944_);
v___x_952_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_932_, v_val_944_, v___x_951_);
if (lean_obj_tag(v___x_952_) == 1)
{
lean_object* v___x_953_; 
lean_dec(v_val_944_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
lean_ctor_set(v___x_953_, 1, v_a_934_);
return v___x_953_;
}
else
{
uint8_t v___x_954_; lean_object* v___x_955_; 
lean_dec(v___x_952_);
v___x_954_ = 0;
v___x_955_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_932_, v_val_944_, v___x_954_, v_a_934_);
return v___x_955_;
}
}
else
{
lean_object* v___x_956_; lean_object* v___x_958_; 
v___x_956_ = l_Lean_Markdown_InlineCursor_drop1(v_s_932_, v_val_944_);
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 0, v___x_956_);
v___x_958_ = v___x_946_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___x_956_);
v___x_958_ = v_reuseFailAlloc_960_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; 
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
lean_ctor_set(v___x_959_, 1, v_a_934_);
return v___x_959_;
}
}
}
}
else
{
uint32_t v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec(v___x_943_);
v___x_962_ = 65;
v___x_963_ = lean_obj_once(&l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8, &l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8_once, _init_l_Lean_Markdown_parseMarkupDeclaration_x3f___closed__8);
lean_inc_ref(v_cur_933_);
v___x_964_ = l_List_foldlM___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__1(v_s_932_, v_cur_933_, v___x_963_);
if (lean_obj_tag(v___x_964_) == 1)
{
lean_object* v_val_965_; uint8_t v___x_966_; lean_object* v___x_967_; 
lean_dec_ref(v_cur_933_);
v_val_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v___x_964_, 1);
v___x_966_ = 2;
v___x_967_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_932_, v_val_965_, v___x_966_, v_a_934_);
return v___x_967_;
}
else
{
lean_object* v___x_968_; 
lean_dec(v___x_964_);
v___x_968_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_932_, v_cur_933_);
if (!lean_is_scalar(v___x_968_))
{
lean_object* v_val_969_; uint32_t v___x_977_; uint8_t v___x_978_; 
v_val_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_val_969_);
lean_dec_ref_known(v___x_968_, 1);
v___x_977_ = lean_unbox_uint32(v_val_969_);
v___x_978_ = lean_uint32_dec_le(v___x_962_, v___x_977_);
if (v___x_978_ == 0)
{
goto v___jp_970_;
}
else
{
uint32_t v___x_979_; uint32_t v___x_980_; uint8_t v___x_981_; 
v___x_979_ = 90;
v___x_980_ = lean_unbox_uint32(v_val_969_);
v___x_981_ = lean_uint32_dec_le(v___x_980_, v___x_979_);
if (v___x_981_ == 0)
{
goto v___jp_970_;
}
else
{
lean_dec(v_val_969_);
goto v___jp_935_;
}
}
v___jp_970_:
{
uint32_t v___x_971_; uint32_t v___x_972_; uint8_t v___x_973_; 
v___x_971_ = 97;
v___x_972_ = lean_unbox_uint32(v_val_969_);
v___x_973_ = lean_uint32_dec_le(v___x_971_, v___x_972_);
if (v___x_973_ == 0)
{
lean_dec(v_val_969_);
lean_dec_ref(v_cur_933_);
goto v___jp_939_;
}
else
{
uint32_t v___x_974_; uint32_t v___x_975_; uint8_t v___x_976_; 
v___x_974_ = 122;
v___x_975_ = lean_unbox_uint32(v_val_969_);
lean_dec(v_val_969_);
v___x_976_ = lean_uint32_dec_le(v___x_975_, v___x_974_);
if (v___x_976_ == 0)
{
lean_dec_ref(v_cur_933_);
goto v___jp_939_;
}
else
{
goto v___jp_935_;
}
}
}
}
else
{
lean_dec_ref(v_cur_933_);
goto v___jp_939_;
}
}
}
v___jp_935_:
{
lean_object* v___x_936_; uint8_t v___x_937_; lean_object* v___x_938_; 
v___x_936_ = l_Lean_Markdown_InlineCursor_drop1(v_s_932_, v_cur_933_);
v___x_937_ = 3;
v___x_938_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_advancePastCloser(v_s_932_, v___x_936_, v___x_937_, v_a_934_);
return v___x_938_;
}
v___jp_939_:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = lean_box(0);
v___x_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_940_);
lean_ctor_set(v___x_941_, 1, v_a_934_);
return v___x_941_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseMarkupDeclaration_x3f___boxed(lean_object* v_s_982_, lean_object* v_cur_983_, lean_object* v_a_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l_Lean_Markdown_parseMarkupDeclaration_x3f(v_s_982_, v_cur_983_, v_a_984_);
lean_dec_ref(v_s_982_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(lean_object* v_s_990_, lean_object* v_input_991_, uint8_t v_ignoreCase_992_, lean_object* v___x_993_, lean_object* v_needle_994_, lean_object* v_a_995_, lean_object* v_b_996_){
_start:
{
uint8_t v_decide_997_; 
v_decide_997_ = lean_nat_dec_eq(v_a_995_, v___x_993_);
if (v_decide_997_ == 0)
{
lean_object* v_snd_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1035_; 
v_snd_998_ = lean_ctor_get(v_b_996_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_b_996_);
if (v_isSharedCheck_1035_ == 0)
{
lean_object* v_unused_1036_; 
v_unused_1036_ = lean_ctor_get(v_b_996_, 0);
lean_dec(v_unused_1036_);
v___x_1000_ = v_b_996_;
v_isShared_1001_ = v_isSharedCheck_1035_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_snd_998_);
lean_dec(v_b_996_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1035_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v_endExclusive_1002_; uint8_t v___x_1003_; 
v_endExclusive_1002_ = lean_ctor_get(v_input_991_, 1);
v___x_1003_ = lean_nat_dec_lt(v_snd_998_, v_endExclusive_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; lean_object* v___x_1006_; 
lean_dec(v_a_995_);
v___x_1004_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__0));
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 0, v___x_1004_);
v___x_1006_ = v___x_1000_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_snd_998_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
else
{
lean_object* v_str_1008_; lean_object* v_startInclusive_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; uint32_t v___x_1012_; uint32_t v___y_1014_; lean_object* v___x_1027_; uint32_t v___x_1028_; 
v_str_1008_ = lean_ctor_get(v_s_990_, 0);
v_startInclusive_1009_ = lean_ctor_get(v_s_990_, 1);
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_string_utf8_next_fast(v_needle_994_, v_a_995_);
v___x_1012_ = lean_string_utf8_get_fast(v_needle_994_, v_a_995_);
lean_dec(v_a_995_);
v___x_1027_ = lean_nat_add(v_startInclusive_1009_, v_snd_998_);
v___x_1028_ = lean_string_utf8_get_fast(v_str_1008_, v___x_1027_);
lean_dec(v___x_1027_);
if (v_ignoreCase_992_ == 0)
{
v___y_1014_ = v___x_1028_;
goto v___jp_1013_;
}
else
{
uint32_t v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = 65;
v___x_1030_ = lean_uint32_dec_le(v___x_1029_, v___x_1028_);
if (v___x_1030_ == 0)
{
v___y_1014_ = v___x_1028_;
goto v___jp_1013_;
}
else
{
uint32_t v___x_1031_; uint8_t v___x_1032_; 
v___x_1031_ = 90;
v___x_1032_ = lean_uint32_dec_le(v___x_1028_, v___x_1031_);
if (v___x_1032_ == 0)
{
v___y_1014_ = v___x_1028_;
goto v___jp_1013_;
}
else
{
uint32_t v___x_1033_; uint32_t v___x_1034_; 
v___x_1033_ = 32;
v___x_1034_ = lean_uint32_add(v___x_1028_, v___x_1033_);
v___y_1014_ = v___x_1034_;
goto v___jp_1013_;
}
}
}
v___jp_1013_:
{
uint8_t v___x_1015_; 
v___x_1015_ = lean_uint32_dec_eq(v___y_1014_, v___x_1012_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1018_; 
v___x_1016_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___closed__1));
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 0, v___x_1016_);
v___x_1018_ = v___x_1000_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v_snd_998_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
return v___x_1018_;
}
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1024_; 
v___x_1020_ = lean_nat_add(v_startInclusive_1009_, v_snd_998_);
lean_dec(v_snd_998_);
v___x_1021_ = lean_string_utf8_next_fast(v_str_1008_, v___x_1020_);
lean_dec(v___x_1020_);
v___x_1022_ = lean_nat_sub(v___x_1021_, v_startInclusive_1009_);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 1, v___x_1022_);
lean_ctor_set(v___x_1000_, 0, v___x_1010_);
v___x_1024_ = v___x_1000_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
v_a_995_ = v___x_1011_;
v_b_996_ = v___x_1024_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec(v_a_995_);
return v_b_996_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg___boxed(lean_object* v_s_1037_, lean_object* v_input_1038_, lean_object* v_ignoreCase_1039_, lean_object* v___x_1040_, lean_object* v_needle_1041_, lean_object* v_a_1042_, lean_object* v_b_1043_){
_start:
{
uint8_t v_ignoreCase_boxed_1044_; lean_object* v_res_1045_; 
v_ignoreCase_boxed_1044_ = lean_unbox(v_ignoreCase_1039_);
v_res_1045_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1037_, v_input_1038_, v_ignoreCase_boxed_1044_, v___x_1040_, v_needle_1041_, v_a_1042_, v_b_1043_);
lean_dec_ref(v_needle_1041_);
lean_dec(v___x_1040_);
lean_dec_ref(v_input_1038_);
lean_dec_ref(v_s_1037_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(lean_object* v_s_1046_, lean_object* v_input_1047_, lean_object* v_p_1048_, lean_object* v_needle_1049_, uint8_t v_ignoreCase_1050_){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v_fst_1056_; 
v___x_1051_ = lean_string_utf8_byte_size(v_needle_1049_);
v___x_1052_ = lean_box(0);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v_p_1048_);
v___x_1054_ = lean_unsigned_to_nat(0u);
v___x_1055_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1046_, v_input_1047_, v_ignoreCase_1050_, v___x_1051_, v_needle_1049_, v___x_1054_, v___x_1053_);
v_fst_1056_ = lean_ctor_get(v___x_1055_, 0);
if (!lean_is_scalar(v_fst_1056_))
{
lean_object* v_val_1059_; 
lean_inc_ref(v_fst_1056_);
lean_dec_ref(v___x_1055_);
v_val_1059_ = lean_ctor_get(v_fst_1056_, 0);
lean_inc(v_val_1059_);
lean_dec_ref_known(v_fst_1056_, 1);
return v_val_1059_;
}
else
{
lean_object* v_snd_1057_; lean_object* v___x_1058_; 
v_snd_1057_ = lean_ctor_get(v___x_1055_, 1);
lean_inc(v_snd_1057_);
lean_dec_ref(v___x_1055_);
v___x_1058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1058_, 0, v_snd_1057_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f___boxed(lean_object* v_s_1060_, lean_object* v_input_1061_, lean_object* v_p_1062_, lean_object* v_needle_1063_, lean_object* v_ignoreCase_1064_){
_start:
{
uint8_t v_ignoreCase_boxed_1065_; lean_object* v_res_1066_; 
v_ignoreCase_boxed_1065_ = lean_unbox(v_ignoreCase_1064_);
v_res_1066_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1060_, v_input_1061_, v_p_1062_, v_needle_1063_, v_ignoreCase_boxed_1065_);
lean_dec_ref(v_needle_1063_);
lean_dec_ref(v_input_1061_);
lean_dec_ref(v_s_1060_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0(lean_object* v_s_1067_, lean_object* v_input_1068_, uint8_t v_ignoreCase_1069_, lean_object* v___x_1070_, lean_object* v___x_1071_, lean_object* v_needle_1072_, lean_object* v_inst_1073_, lean_object* v_R_1074_, lean_object* v_a_1075_, lean_object* v_b_1076_, lean_object* v_c_1077_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___redArg(v_s_1067_, v_input_1068_, v_ignoreCase_1069_, v___x_1070_, v_needle_1072_, v_a_1075_, v_b_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0___boxed(lean_object* v_s_1079_, lean_object* v_input_1080_, lean_object* v_ignoreCase_1081_, lean_object* v___x_1082_, lean_object* v___x_1083_, lean_object* v_needle_1084_, lean_object* v_inst_1085_, lean_object* v_R_1086_, lean_object* v_a_1087_, lean_object* v_b_1088_, lean_object* v_c_1089_){
_start:
{
uint8_t v_ignoreCase_boxed_1090_; lean_object* v_res_1091_; 
v_ignoreCase_boxed_1090_ = lean_unbox(v_ignoreCase_1081_);
v_res_1091_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f_spec__0(v_s_1079_, v_input_1080_, v_ignoreCase_boxed_1090_, v___x_1082_, v___x_1083_, v_needle_1084_, v_inst_1085_, v_R_1086_, v_a_1087_, v_b_1088_, v_c_1089_);
lean_dec_ref(v_needle_1084_);
lean_dec_ref(v___x_1083_);
lean_dec(v___x_1082_);
lean_dec_ref(v_input_1080_);
lean_dec_ref(v_s_1079_);
return v_res_1091_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_startsWithAscii(lean_object* v_s_1092_, lean_object* v_text_1093_, lean_object* v_needle_1094_, uint8_t v_ignoreCase_1095_){
_start:
{
lean_object* v_startInclusive_1096_; lean_object* v___x_1097_; 
v_startInclusive_1096_ = lean_ctor_get(v_text_1093_, 0);
lean_inc(v_startInclusive_1096_);
v___x_1097_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1092_, v_text_1093_, v_startInclusive_1096_, v_needle_1094_, v_ignoreCase_1095_);
lean_dec_ref(v_text_1093_);
if (!lean_is_scalar(v___x_1097_))
{
uint8_t v___x_1099_; 
lean_dec_ref_known(v___x_1097_, 1);
v___x_1099_ = 1;
return v___x_1099_;
}
else
{
uint8_t v___x_1098_; 
v___x_1098_ = 0;
return v___x_1098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_startsWithAscii___boxed(lean_object* v_s_1100_, lean_object* v_text_1101_, lean_object* v_needle_1102_, lean_object* v_ignoreCase_1103_){
_start:
{
uint8_t v_ignoreCase_boxed_1104_; uint8_t v_res_1105_; lean_object* v_r_1106_; 
v_ignoreCase_boxed_1104_ = lean_unbox(v_ignoreCase_1103_);
v_res_1105_ = l_Lean_Markdown_startsWithAscii(v_s_1100_, v_text_1101_, v_needle_1102_, v_ignoreCase_boxed_1104_);
lean_dec_ref(v_needle_1102_);
lean_dec_ref(v_s_1100_);
v_r_1106_ = lean_box(v_res_1105_);
return v_r_1106_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(lean_object* v_x_1107_, lean_object* v_x_1108_){
_start:
{
if (!lean_is_scalar(v_x_1107_))
{
if (!lean_is_scalar(v_x_1108_))
{
lean_object* v_val_1112_; lean_object* v_val_1113_; uint8_t v_decide_1114_; 
v_val_1112_ = lean_ctor_get(v_x_1107_, 0);
v_val_1113_ = lean_ctor_get(v_x_1108_, 0);
v_decide_1114_ = lean_nat_dec_eq(v_val_1112_, v_val_1113_);
return v_decide_1114_;
}
else
{
uint8_t v___x_1111_; 
v___x_1111_ = 0;
return v___x_1111_;
}
}
else
{
if (!lean_is_scalar(v_x_1108_))
{
uint8_t v___x_1110_; 
v___x_1110_ = 0;
return v___x_1110_;
}
else
{
uint8_t v___x_1109_; 
v___x_1109_ = 1;
return v___x_1109_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg___boxed(lean_object* v_x_1115_, lean_object* v_x_1116_){
_start:
{
uint8_t v_res_1117_; lean_object* v_r_1118_; 
v_res_1117_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v_x_1115_, v_x_1116_);
lean_dec(v_x_1116_);
lean_dec(v_x_1115_);
v_r_1118_ = lean_box(v_res_1117_);
return v_r_1118_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0(lean_object* v_s_1119_, lean_object* v_x_1120_, lean_object* v_x_1121_){
_start:
{
uint8_t v___x_1122_; 
v___x_1122_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v_x_1120_, v_x_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___boxed(lean_object* v_s_1123_, lean_object* v_x_1124_, lean_object* v_x_1125_){
_start:
{
uint8_t v_res_1126_; lean_object* v_r_1127_; 
v_res_1126_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0(v_s_1123_, v_x_1124_, v_x_1125_);
lean_dec(v_x_1125_);
lean_dec(v_x_1124_);
lean_dec_ref(v_s_1123_);
v_r_1127_ = lean_box(v_res_1126_);
return v_r_1127_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(lean_object* v_s_1128_, lean_object* v_text_1129_, lean_object* v_needle_1130_, uint8_t v_ignoreCase_1131_){
_start:
{
lean_object* v_startInclusive_1132_; lean_object* v_endExclusive_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v_startInclusive_1132_ = lean_ctor_get(v_text_1129_, 0);
lean_inc(v_startInclusive_1132_);
v_endExclusive_1133_ = lean_ctor_get(v_text_1129_, 1);
lean_inc(v_endExclusive_1133_);
v___x_1134_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1128_, v_text_1129_, v_startInclusive_1132_, v_needle_1130_, v_ignoreCase_1131_);
lean_dec_ref(v_text_1129_);
v___x_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1135_, 0, v_endExclusive_1133_);
v___x_1136_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii_spec__0___redArg(v___x_1134_, v___x_1135_);
lean_dec_ref_known(v___x_1135_, 1);
lean_dec(v___x_1134_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii___boxed(lean_object* v_s_1137_, lean_object* v_text_1138_, lean_object* v_needle_1139_, lean_object* v_ignoreCase_1140_){
_start:
{
uint8_t v_ignoreCase_boxed_1141_; uint8_t v_res_1142_; lean_object* v_r_1143_; 
v_ignoreCase_boxed_1141_ = lean_unbox(v_ignoreCase_1140_);
v_res_1142_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(v_s_1137_, v_text_1138_, v_needle_1139_, v_ignoreCase_boxed_1141_);
lean_dec_ref(v_needle_1139_);
lean_dec_ref(v_s_1137_);
v_r_1143_ = lean_box(v_res_1142_);
return v_r_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(lean_object* v_text_1144_, lean_object* v_s_1145_, lean_object* v_needle_1146_, uint8_t v_ignoreCase_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v_snd_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1181_; 
v_snd_1149_ = lean_ctor_get(v_a_1148_, 1);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_a_1148_);
if (v_isSharedCheck_1181_ == 0)
{
lean_object* v_unused_1182_; 
v_unused_1182_ = lean_ctor_get(v_a_1148_, 0);
lean_dec(v_unused_1182_);
v___x_1151_ = v_a_1148_;
v_isShared_1152_ = v_isSharedCheck_1181_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_snd_1149_);
lean_dec(v_a_1148_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1181_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v_endExclusive_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v_endExclusive_1153_ = lean_ctor_get(v_text_1144_, 1);
v___x_1154_ = lean_box(0);
v___x_1155_ = lean_nat_dec_lt(v_snd_1149_, v_endExclusive_1153_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1157_; 
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 0, v___x_1154_);
v___x_1157_ = v___x_1151_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_snd_1149_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
else
{
lean_object* v___x_1159_; 
lean_inc(v_snd_1149_);
v___x_1159_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_matchAscii_x3f(v_s_1145_, v_text_1144_, v_snd_1149_, v_needle_1146_, v_ignoreCase_1147_);
if (!lean_is_scalar(v___x_1159_))
{
lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1179_; 
v_isSharedCheck_1179_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1179_ == 0)
{
lean_object* v_unused_1180_; 
v_unused_1180_ = lean_ctor_get(v___x_1159_, 0);
lean_dec(v_unused_1180_);
v___x_1170_ = v___x_1159_;
v_isShared_1171_ = v_isSharedCheck_1179_;
goto v_resetjp_1169_;
}
else
{
lean_dec(v___x_1159_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1179_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1172_; lean_object* v___x_1174_; 
v___x_1172_ = lean_box(v___x_1155_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1172_);
v___x_1174_ = v___x_1170_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1172_);
v___x_1174_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___x_1176_; 
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 0, v___x_1174_);
v___x_1176_ = v___x_1151_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_snd_1149_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
}
else
{
lean_object* v_str_1160_; lean_object* v_startInclusive_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1166_; 
v_str_1160_ = lean_ctor_get(v_s_1145_, 0);
v_startInclusive_1161_ = lean_ctor_get(v_s_1145_, 1);
v___x_1162_ = lean_nat_add(v_startInclusive_1161_, v_snd_1149_);
lean_dec(v_snd_1149_);
v___x_1163_ = lean_string_utf8_next_fast(v_str_1160_, v___x_1162_);
lean_dec(v___x_1162_);
v___x_1164_ = lean_nat_sub(v___x_1163_, v_startInclusive_1161_);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 1, v___x_1164_);
lean_ctor_set(v___x_1151_, 0, v___x_1154_);
v___x_1166_ = v___x_1151_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
v_a_1148_ = v___x_1166_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg___boxed(lean_object* v_text_1183_, lean_object* v_s_1184_, lean_object* v_needle_1185_, lean_object* v_ignoreCase_1186_, lean_object* v_a_1187_){
_start:
{
uint8_t v_ignoreCase_boxed_1188_; lean_object* v_res_1189_; 
v_ignoreCase_boxed_1188_ = lean_unbox(v_ignoreCase_1186_);
v_res_1189_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1183_, v_s_1184_, v_needle_1185_, v_ignoreCase_boxed_1188_, v_a_1187_);
lean_dec_ref(v_needle_1185_);
lean_dec_ref(v_s_1184_);
lean_dec_ref(v_text_1183_);
return v_res_1189_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(lean_object* v_s_1190_, lean_object* v_text_1191_, lean_object* v_needle_1192_, uint8_t v_ignoreCase_1193_){
_start:
{
lean_object* v_startInclusive_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v_fst_1198_; 
v_startInclusive_1194_ = lean_ctor_get(v_text_1191_, 0);
v___x_1195_ = lean_box(0);
lean_inc(v_startInclusive_1194_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
lean_ctor_set(v___x_1196_, 1, v_startInclusive_1194_);
v___x_1197_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1191_, v_s_1190_, v_needle_1192_, v_ignoreCase_1193_, v___x_1196_);
v_fst_1198_ = lean_ctor_get(v___x_1197_, 0);
lean_inc(v_fst_1198_);
lean_dec_ref(v___x_1197_);
if (!lean_is_scalar(v_fst_1198_))
{
lean_object* v_val_1200_; uint8_t v___x_1201_; 
v_val_1200_ = lean_ctor_get(v_fst_1198_, 0);
lean_inc(v_val_1200_);
lean_dec_ref_known(v_fst_1198_, 1);
v___x_1201_ = lean_unbox(v_val_1200_);
lean_dec(v_val_1200_);
return v___x_1201_;
}
else
{
uint8_t v___x_1199_; 
v___x_1199_ = 0;
return v___x_1199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii___boxed(lean_object* v_s_1202_, lean_object* v_text_1203_, lean_object* v_needle_1204_, lean_object* v_ignoreCase_1205_){
_start:
{
uint8_t v_ignoreCase_boxed_1206_; uint8_t v_res_1207_; lean_object* v_r_1208_; 
v_ignoreCase_boxed_1206_ = lean_unbox(v_ignoreCase_1205_);
v_res_1207_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1202_, v_text_1203_, v_needle_1204_, v_ignoreCase_boxed_1206_);
lean_dec_ref(v_needle_1204_);
lean_dec_ref(v_text_1203_);
lean_dec_ref(v_s_1202_);
v_r_1208_ = lean_box(v_res_1207_);
return v_r_1208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0(lean_object* v_text_1209_, lean_object* v_s_1210_, lean_object* v_needle_1211_, uint8_t v_ignoreCase_1212_, lean_object* v_inst_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___redArg(v_text_1209_, v_s_1210_, v_needle_1211_, v_ignoreCase_1212_, v_a_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0___boxed(lean_object* v_text_1216_, lean_object* v_s_1217_, lean_object* v_needle_1218_, lean_object* v_ignoreCase_1219_, lean_object* v_inst_1220_, lean_object* v_a_1221_){
_start:
{
uint8_t v_ignoreCase_boxed_1222_; lean_object* v_res_1223_; 
v_ignoreCase_boxed_1222_ = lean_unbox(v_ignoreCase_1219_);
v_res_1223_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii_spec__0(v_text_1216_, v_s_1217_, v_needle_1218_, v_ignoreCase_boxed_1222_, v_inst_1220_, v_a_1221_);
lean_dec_ref(v_needle_1218_);
lean_dec_ref(v_s_1217_);
lean_dec_ref(v_text_1216_);
return v_res_1223_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(lean_object* v_s_1224_, lean_object* v_name_1225_, lean_object* v_x_1226_){
_start:
{
if (!lean_is_scalar(v_x_1226_))
{
lean_object* v_head_1228_; lean_object* v_tail_1229_; uint8_t v___x_1230_; uint8_t v___x_1231_; 
v_head_1228_ = lean_ctor_get(v_x_1226_, 0);
v_tail_1229_ = lean_ctor_get(v_x_1226_, 1);
v___x_1230_ = 1;
lean_inc_ref(v_name_1225_);
v___x_1231_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_equalsAscii(v_s_1224_, v_name_1225_, v_head_1228_, v___x_1230_);
if (v___x_1231_ == 0)
{
v_x_1226_ = v_tail_1229_;
goto _start;
}
else
{
lean_dec_ref(v_name_1225_);
return v___x_1231_;
}
}
else
{
uint8_t v___x_1227_; 
lean_dec_ref(v_name_1225_);
v___x_1227_ = 0;
return v___x_1227_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0___boxed(lean_object* v_s_1233_, lean_object* v_name_1234_, lean_object* v_x_1235_){
_start:
{
uint8_t v_res_1236_; lean_object* v_r_1237_; 
v_res_1236_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1233_, v_name_1234_, v_x_1235_);
lean_dec(v_x_1235_);
lean_dec_ref(v_s_1233_);
v_r_1237_ = lean_box(v_res_1236_);
return v_r_1237_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isRawTextTagName(lean_object* v_s_1254_, lean_object* v_name_1255_){
_start:
{
lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1256_ = ((lean_object*)(l_Lean_Markdown_isRawTextTagName___closed__7));
v___x_1257_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1254_, v_name_1255_, v___x_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isRawTextTagName___boxed(lean_object* v_s_1258_, lean_object* v_name_1259_){
_start:
{
uint8_t v_res_1260_; lean_object* v_r_1261_; 
v_res_1260_ = l_Lean_Markdown_isRawTextTagName(v_s_1258_, v_name_1259_);
lean_dec_ref(v_s_1258_);
v_r_1261_ = lean_box(v_res_1260_);
return v_r_1261_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isBlockTagName(lean_object* v_s_1511_, lean_object* v_name_1512_){
_start:
{
lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1513_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_blockTagNames));
v___x_1514_ = l_List_any___at___00Lean_Markdown_isRawTextTagName_spec__0(v_s_1511_, v_name_1512_, v___x_1513_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isBlockTagName___boxed(lean_object* v_s_1515_, lean_object* v_name_1516_){
_start:
{
uint8_t v_res_1517_; lean_object* v_r_1518_; 
v_res_1517_ = l_Lean_Markdown_isBlockTagName(v_s_1515_, v_name_1516_);
lean_dec_ref(v_s_1515_);
v_r_1518_ = lean_box(v_res_1517_);
return v_r_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(lean_object* v_s_1519_, lean_object* v_q_1520_, lean_object* v_lineEnd_1521_){
_start:
{
uint8_t v___x_1522_; 
v___x_1522_ = lean_nat_dec_lt(v_q_1520_, v_lineEnd_1521_);
if (v___x_1522_ == 0)
{
return v_q_1520_;
}
else
{
lean_object* v_str_1523_; lean_object* v_startInclusive_1524_; lean_object* v___x_1525_; uint32_t v___x_1530_; uint32_t v___x_1531_; uint8_t v___x_1532_; 
v_str_1523_ = lean_ctor_get(v_s_1519_, 0);
v_startInclusive_1524_ = lean_ctor_get(v_s_1519_, 1);
v___x_1525_ = lean_nat_add(v_startInclusive_1524_, v_q_1520_);
v___x_1530_ = lean_string_utf8_get_fast(v_str_1523_, v___x_1525_);
v___x_1531_ = 32;
v___x_1532_ = lean_uint32_dec_eq(v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
uint32_t v___x_1533_; uint8_t v___x_1534_; 
v___x_1533_ = 9;
v___x_1534_ = lean_uint32_dec_eq(v___x_1530_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_dec(v___x_1525_);
return v_q_1520_;
}
else
{
lean_dec(v_q_1520_);
goto v___jp_1526_;
}
}
else
{
lean_dec(v_q_1520_);
goto v___jp_1526_;
}
v___jp_1526_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = lean_string_utf8_next_fast(v_str_1523_, v___x_1525_);
lean_dec(v___x_1525_);
v___x_1528_ = lean_nat_sub(v___x_1527_, v_startInclusive_1524_);
v_q_1520_ = v___x_1528_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0___boxed(lean_object* v_s_1535_, lean_object* v_q_1536_, lean_object* v_lineEnd_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(v_s_1535_, v_q_1536_, v_lineEnd_1537_);
lean_dec(v_lineEnd_1537_);
lean_dec_ref(v_s_1535_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(lean_object* v_s_1539_, lean_object* v_cur_1540_){
_start:
{
lean_object* v_source_1541_; lean_object* v_line_1542_; lean_object* v_startPos_1543_; lean_object* v_stopPos_1544_; lean_object* v___y_1546_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v_source_1541_ = lean_ctor_get(v_cur_1540_, 0);
v_line_1542_ = lean_ctor_get(v_cur_1540_, 1);
v_startPos_1543_ = lean_ctor_get(v_cur_1540_, 2);
v_stopPos_1544_ = lean_ctor_get(v_cur_1540_, 3);
v___x_1587_ = lean_array_get_size(v_source_1541_);
v___x_1588_ = lean_nat_dec_lt(v_line_1542_, v___x_1587_);
if (v___x_1588_ == 0)
{
lean_inc(v_stopPos_1544_);
v___y_1546_ = v_stopPos_1544_;
goto v___jp_1545_;
}
else
{
lean_object* v___x_1589_; lean_object* v_endExclusive_1590_; uint8_t v___x_1591_; 
v___x_1589_ = lean_array_fget_borrowed(v_source_1541_, v_line_1542_);
v_endExclusive_1590_ = lean_ctor_get(v___x_1589_, 1);
v___x_1591_ = lean_nat_dec_lt(v_endExclusive_1590_, v_stopPos_1544_);
if (v___x_1591_ == 0)
{
lean_inc(v_stopPos_1544_);
v___y_1546_ = v_stopPos_1544_;
goto v___jp_1545_;
}
else
{
lean_inc(v_endExclusive_1590_);
v___y_1546_ = v_endExclusive_1590_;
goto v___jp_1545_;
}
}
v___jp_1545_:
{
lean_object* v_pos_1547_; uint8_t v___x_1548_; 
lean_inc(v_startPos_1543_);
v_pos_1547_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___at___00Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0_spec__0(v_s_1539_, v_startPos_1543_, v___y_1546_);
v___x_1548_ = lean_nat_dec_lt(v_pos_1547_, v___y_1546_);
if (v___x_1548_ == 0)
{
uint8_t v_decide_1549_; 
v_decide_1549_ = lean_nat_dec_eq(v___y_1546_, v_stopPos_1544_);
if (v_decide_1549_ == 0)
{
lean_object* v___x_1550_; 
lean_dec(v_pos_1547_);
v___x_1550_ = l_String_Slice_Pos_prev_x3f(v_s_1539_, v___y_1546_);
lean_dec(v___y_1546_);
if (!lean_is_scalar(v___x_1550_))
{
lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1560_; 
lean_inc(v_stopPos_1544_);
lean_inc(v_line_1542_);
lean_inc_ref(v_source_1541_);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_cur_1540_);
if (v_isSharedCheck_1560_ == 0)
{
lean_object* v_unused_1561_; lean_object* v_unused_1562_; lean_object* v_unused_1563_; lean_object* v_unused_1564_; 
v_unused_1561_ = lean_ctor_get(v_cur_1540_, 3);
lean_dec(v_unused_1561_);
v_unused_1562_ = lean_ctor_get(v_cur_1540_, 2);
lean_dec(v_unused_1562_);
v_unused_1563_ = lean_ctor_get(v_cur_1540_, 1);
lean_dec(v_unused_1563_);
v_unused_1564_ = lean_ctor_get(v_cur_1540_, 0);
lean_dec(v_unused_1564_);
v___x_1552_ = v_cur_1540_;
v_isShared_1553_ = v_isSharedCheck_1560_;
goto v_resetjp_1551_;
}
else
{
lean_dec(v_cur_1540_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1560_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v_val_1554_; lean_object* v___x_1556_; 
v_val_1554_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_val_1554_);
lean_dec_ref_known(v___x_1550_, 1);
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 2, v_val_1554_);
v___x_1556_ = v___x_1552_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_source_1541_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_line_1542_);
lean_ctor_set(v_reuseFailAlloc_1559_, 2, v_val_1554_);
lean_ctor_set(v_reuseFailAlloc_1559_, 3, v_stopPos_1544_);
v___x_1556_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1557_; 
v___x_1557_ = l_Lean_Markdown_InlineCursor_drop1(v_s_1539_, v___x_1556_);
v_cur_1540_ = v___x_1557_;
goto _start;
}
}
}
else
{
return v_cur_1540_;
}
}
else
{
lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1571_; 
lean_inc(v_stopPos_1544_);
lean_inc(v_line_1542_);
lean_inc_ref(v_source_1541_);
lean_dec(v___y_1546_);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_cur_1540_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; lean_object* v_unused_1573_; lean_object* v_unused_1574_; lean_object* v_unused_1575_; 
v_unused_1572_ = lean_ctor_get(v_cur_1540_, 3);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v_cur_1540_, 2);
lean_dec(v_unused_1573_);
v_unused_1574_ = lean_ctor_get(v_cur_1540_, 1);
lean_dec(v_unused_1574_);
v_unused_1575_ = lean_ctor_get(v_cur_1540_, 0);
lean_dec(v_unused_1575_);
v___x_1566_ = v_cur_1540_;
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
else
{
lean_dec(v_cur_1540_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1569_; 
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 2, v_pos_1547_);
v___x_1569_ = v___x_1566_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v_source_1541_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_line_1542_);
lean_ctor_set(v_reuseFailAlloc_1570_, 2, v_pos_1547_);
lean_ctor_set(v_reuseFailAlloc_1570_, 3, v_stopPos_1544_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
}
else
{
lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1582_; 
lean_inc(v_stopPos_1544_);
lean_inc(v_line_1542_);
lean_inc_ref(v_source_1541_);
lean_dec(v___y_1546_);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_cur_1540_);
if (v_isSharedCheck_1582_ == 0)
{
lean_object* v_unused_1583_; lean_object* v_unused_1584_; lean_object* v_unused_1585_; lean_object* v_unused_1586_; 
v_unused_1583_ = lean_ctor_get(v_cur_1540_, 3);
lean_dec(v_unused_1583_);
v_unused_1584_ = lean_ctor_get(v_cur_1540_, 2);
lean_dec(v_unused_1584_);
v_unused_1585_ = lean_ctor_get(v_cur_1540_, 1);
lean_dec(v_unused_1585_);
v_unused_1586_ = lean_ctor_get(v_cur_1540_, 0);
lean_dec(v_unused_1586_);
v___x_1577_ = v_cur_1540_;
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
else
{
lean_dec(v_cur_1540_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1580_; 
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 2, v_pos_1547_);
v___x_1580_ = v___x_1577_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_source_1541_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v_line_1542_);
lean_ctor_set(v_reuseFailAlloc_1581_, 2, v_pos_1547_);
lean_ctor_set(v_reuseFailAlloc_1581_, 3, v_stopPos_1544_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0___boxed(lean_object* v_s_1592_, lean_object* v_cur_1593_){
_start:
{
lean_object* v_res_1594_; 
v_res_1594_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(v_s_1592_, v_cur_1593_);
lean_dec_ref(v_s_1592_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f(lean_object* v_s_1595_, lean_object* v_cur_1596_){
_start:
{
lean_object* v_afterTag_1598_; lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; 
v___x_1606_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_1595_, v_cur_1596_);
v___x_1607_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_parseOpenTag_x3f_spec__2___redArg___closed__1);
v___x_1608_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_startsWithChars_spec__0(v___x_1606_, v___x_1607_);
if (v___x_1608_ == 0)
{
if (!lean_is_scalar(v___x_1606_))
{
lean_object* v_val_1610_; uint32_t v___x_1620_; uint32_t v___x_1621_; uint8_t v___x_1622_; 
v_val_1610_ = lean_ctor_get(v___x_1606_, 0);
lean_inc(v_val_1610_);
lean_dec_ref_known(v___x_1606_, 1);
v___x_1620_ = 65;
v___x_1621_ = lean_unbox_uint32(v_val_1610_);
v___x_1622_ = lean_uint32_dec_le(v___x_1620_, v___x_1621_);
if (v___x_1622_ == 0)
{
goto v___jp_1611_;
}
else
{
uint32_t v___x_1623_; uint32_t v___x_1624_; uint8_t v___x_1625_; 
v___x_1623_ = 90;
v___x_1624_ = lean_unbox_uint32(v_val_1610_);
v___x_1625_ = lean_uint32_dec_le(v___x_1624_, v___x_1623_);
if (v___x_1625_ == 0)
{
goto v___jp_1611_;
}
else
{
lean_dec(v_val_1610_);
goto v___jp_1603_;
}
}
v___jp_1611_:
{
uint32_t v___x_1612_; uint32_t v___x_1613_; uint8_t v___x_1614_; 
v___x_1612_ = 97;
v___x_1613_ = lean_unbox_uint32(v_val_1610_);
v___x_1614_ = lean_uint32_dec_le(v___x_1612_, v___x_1613_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1615_; 
lean_dec(v_val_1610_);
lean_dec_ref(v_cur_1596_);
v___x_1615_ = lean_box(0);
return v___x_1615_;
}
else
{
uint32_t v___x_1616_; uint32_t v___x_1617_; uint8_t v___x_1618_; 
v___x_1616_ = 122;
v___x_1617_ = lean_unbox_uint32(v_val_1610_);
lean_dec(v_val_1610_);
v___x_1618_ = lean_uint32_dec_le(v___x_1617_, v___x_1616_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; 
lean_dec_ref(v_cur_1596_);
v___x_1619_ = lean_box(0);
return v___x_1619_;
}
else
{
goto v___jp_1603_;
}
}
}
}
else
{
lean_object* v___x_1609_; 
lean_dec_ref(v_cur_1596_);
v___x_1609_ = lean_box(0);
return v___x_1609_;
}
}
else
{
lean_object* v___x_1626_; lean_object* v___x_1627_; 
lean_dec(v___x_1606_);
v___x_1626_ = l_Lean_Markdown_InlineCursor_drop1(v_s_1595_, v_cur_1596_);
v___x_1627_ = l_Lean_Markdown_parseClosingTag_x3f(v_s_1595_, v___x_1626_);
if (!lean_is_scalar(v___x_1627_))
{
lean_object* v_val_1628_; 
v_val_1628_ = lean_ctor_get(v___x_1627_, 0);
lean_inc(v_val_1628_);
lean_dec_ref_known(v___x_1627_, 1);
v_afterTag_1598_ = v_val_1628_;
goto v___jp_1597_;
}
else
{
return v___x_1627_;
}
}
v___jp_1597_:
{
lean_object* v_atEnd_1599_; uint8_t v___x_1600_; 
v_atEnd_1599_ = l_Lean_Markdown_InlineCursor_skipWhile___at___00Lean_Markdown_parseCompleteTagLine_x3f_spec__0(v_s_1595_, v_afterTag_1598_);
v___x_1600_ = l_Lean_Markdown_InlineCursor_isEmpty___redArg(v_atEnd_1599_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; 
lean_dec_ref(v_atEnd_1599_);
v___x_1601_ = lean_box(0);
return v___x_1601_;
}
else
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1602_, 0, v_atEnd_1599_);
return v___x_1602_;
}
}
v___jp_1603_:
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Lean_Markdown_parseOpenTag_x3f(v_s_1595_, v_cur_1596_);
if (!lean_is_scalar(v___x_1604_))
{
lean_object* v_val_1605_; 
v_val_1605_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_val_1605_);
lean_dec_ref_known(v___x_1604_, 1);
v_afterTag_1598_ = v_val_1605_;
goto v___jp_1597_;
}
else
{
return v___x_1604_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f___boxed(lean_object* v_s_1629_, lean_object* v_cur_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Lean_Markdown_parseCompleteTagLine_x3f(v_s_1629_, v_cur_1630_);
lean_dec_ref(v_s_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl(uint8_t v_x_1632_){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1633_ = lean_box(v_x_1632_);
v___x_1634_ = lean_obj_tag_nat(v___x_1633_);
lean_dec(v___x_1633_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl___boxed(lean_object* v_x_1635_){
_start:
{
uint8_t v_x_4__boxed_1636_; lean_object* v_res_1637_; 
v_x_4__boxed_1636_ = lean_unbox(v_x_1635_);
v_res_1637_ = l_Lean_Markdown_HtmlBlockKind_ctorIdx___impl(v_x_4__boxed_1636_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg(lean_object* v_k_1638_){
_start:
{
lean_inc(v_k_1638_);
return v_k_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg___boxed(lean_object* v_k_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_Lean_Markdown_HtmlBlockKind_ctorElim___redArg(v_k_1639_);
lean_dec(v_k_1639_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim(lean_object* v_motive_1641_, lean_object* v_ctorIdx_1642_, uint8_t v_t_1643_, lean_object* v_h_1644_, lean_object* v_k_1645_){
_start:
{
lean_inc(v_k_1645_);
return v_k_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_ctorElim___boxed(lean_object* v_motive_1646_, lean_object* v_ctorIdx_1647_, lean_object* v_t_1648_, lean_object* v_h_1649_, lean_object* v_k_1650_){
_start:
{
uint8_t v_t_boxed_1651_; lean_object* v_res_1652_; 
v_t_boxed_1651_ = lean_unbox(v_t_1648_);
v_res_1652_ = l_Lean_Markdown_HtmlBlockKind_ctorElim(v_motive_1646_, v_ctorIdx_1647_, v_t_boxed_1651_, v_h_1649_, v_k_1650_);
lean_dec(v_k_1650_);
lean_dec(v_ctorIdx_1647_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg(lean_object* v_rawText_1653_){
_start:
{
lean_inc(v_rawText_1653_);
return v_rawText_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg___boxed(lean_object* v_rawText_1654_){
_start:
{
lean_object* v_res_1655_; 
v_res_1655_ = l_Lean_Markdown_HtmlBlockKind_rawText_elim___redArg(v_rawText_1654_);
lean_dec(v_rawText_1654_);
return v_res_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim(lean_object* v_motive_1656_, uint8_t v_t_1657_, lean_object* v_h_1658_, lean_object* v_rawText_1659_){
_start:
{
lean_inc(v_rawText_1659_);
return v_rawText_1659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_rawText_elim___boxed(lean_object* v_motive_1660_, lean_object* v_t_1661_, lean_object* v_h_1662_, lean_object* v_rawText_1663_){
_start:
{
uint8_t v_t_boxed_1664_; lean_object* v_res_1665_; 
v_t_boxed_1664_ = lean_unbox(v_t_1661_);
v_res_1665_ = l_Lean_Markdown_HtmlBlockKind_rawText_elim(v_motive_1660_, v_t_boxed_1664_, v_h_1662_, v_rawText_1663_);
lean_dec(v_rawText_1663_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg(lean_object* v_comment_1666_){
_start:
{
lean_inc(v_comment_1666_);
return v_comment_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg___boxed(lean_object* v_comment_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Lean_Markdown_HtmlBlockKind_comment_elim___redArg(v_comment_1667_);
lean_dec(v_comment_1667_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim(lean_object* v_motive_1669_, uint8_t v_t_1670_, lean_object* v_h_1671_, lean_object* v_comment_1672_){
_start:
{
lean_inc(v_comment_1672_);
return v_comment_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_comment_elim___boxed(lean_object* v_motive_1673_, lean_object* v_t_1674_, lean_object* v_h_1675_, lean_object* v_comment_1676_){
_start:
{
uint8_t v_t_boxed_1677_; lean_object* v_res_1678_; 
v_t_boxed_1677_ = lean_unbox(v_t_1674_);
v_res_1678_ = l_Lean_Markdown_HtmlBlockKind_comment_elim(v_motive_1673_, v_t_boxed_1677_, v_h_1675_, v_comment_1676_);
lean_dec(v_comment_1676_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg(lean_object* v_processingInstruction_1679_){
_start:
{
lean_inc(v_processingInstruction_1679_);
return v_processingInstruction_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg___boxed(lean_object* v_processingInstruction_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___redArg(v_processingInstruction_1680_);
lean_dec(v_processingInstruction_1680_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim(lean_object* v_motive_1682_, uint8_t v_t_1683_, lean_object* v_h_1684_, lean_object* v_processingInstruction_1685_){
_start:
{
lean_inc(v_processingInstruction_1685_);
return v_processingInstruction_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim___boxed(lean_object* v_motive_1686_, lean_object* v_t_1687_, lean_object* v_h_1688_, lean_object* v_processingInstruction_1689_){
_start:
{
uint8_t v_t_boxed_1690_; lean_object* v_res_1691_; 
v_t_boxed_1690_ = lean_unbox(v_t_1687_);
v_res_1691_ = l_Lean_Markdown_HtmlBlockKind_processingInstruction_elim(v_motive_1686_, v_t_boxed_1690_, v_h_1688_, v_processingInstruction_1689_);
lean_dec(v_processingInstruction_1689_);
return v_res_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg(lean_object* v_declaration_1692_){
_start:
{
lean_inc(v_declaration_1692_);
return v_declaration_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg___boxed(lean_object* v_declaration_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Lean_Markdown_HtmlBlockKind_declaration_elim___redArg(v_declaration_1693_);
lean_dec(v_declaration_1693_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim(lean_object* v_motive_1695_, uint8_t v_t_1696_, lean_object* v_h_1697_, lean_object* v_declaration_1698_){
_start:
{
lean_inc(v_declaration_1698_);
return v_declaration_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_declaration_elim___boxed(lean_object* v_motive_1699_, lean_object* v_t_1700_, lean_object* v_h_1701_, lean_object* v_declaration_1702_){
_start:
{
uint8_t v_t_boxed_1703_; lean_object* v_res_1704_; 
v_t_boxed_1703_ = lean_unbox(v_t_1700_);
v_res_1704_ = l_Lean_Markdown_HtmlBlockKind_declaration_elim(v_motive_1699_, v_t_boxed_1703_, v_h_1701_, v_declaration_1702_);
lean_dec(v_declaration_1702_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg(lean_object* v_cdata_1705_){
_start:
{
lean_inc(v_cdata_1705_);
return v_cdata_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg___boxed(lean_object* v_cdata_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Lean_Markdown_HtmlBlockKind_cdata_elim___redArg(v_cdata_1706_);
lean_dec(v_cdata_1706_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim(lean_object* v_motive_1708_, uint8_t v_t_1709_, lean_object* v_h_1710_, lean_object* v_cdata_1711_){
_start:
{
lean_inc(v_cdata_1711_);
return v_cdata_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_cdata_elim___boxed(lean_object* v_motive_1712_, lean_object* v_t_1713_, lean_object* v_h_1714_, lean_object* v_cdata_1715_){
_start:
{
uint8_t v_t_boxed_1716_; lean_object* v_res_1717_; 
v_t_boxed_1716_ = lean_unbox(v_t_1713_);
v_res_1717_ = l_Lean_Markdown_HtmlBlockKind_cdata_elim(v_motive_1712_, v_t_boxed_1716_, v_h_1714_, v_cdata_1715_);
lean_dec(v_cdata_1715_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg(lean_object* v_blockTag_1718_){
_start:
{
lean_inc(v_blockTag_1718_);
return v_blockTag_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg___boxed(lean_object* v_blockTag_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Lean_Markdown_HtmlBlockKind_blockTag_elim___redArg(v_blockTag_1719_);
lean_dec(v_blockTag_1719_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim(lean_object* v_motive_1721_, uint8_t v_t_1722_, lean_object* v_h_1723_, lean_object* v_blockTag_1724_){
_start:
{
lean_inc(v_blockTag_1724_);
return v_blockTag_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_blockTag_elim___boxed(lean_object* v_motive_1725_, lean_object* v_t_1726_, lean_object* v_h_1727_, lean_object* v_blockTag_1728_){
_start:
{
uint8_t v_t_boxed_1729_; lean_object* v_res_1730_; 
v_t_boxed_1729_ = lean_unbox(v_t_1726_);
v_res_1730_ = l_Lean_Markdown_HtmlBlockKind_blockTag_elim(v_motive_1725_, v_t_boxed_1729_, v_h_1727_, v_blockTag_1728_);
lean_dec(v_blockTag_1728_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg(lean_object* v_completeTag_1731_){
_start:
{
lean_inc(v_completeTag_1731_);
return v_completeTag_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg___boxed(lean_object* v_completeTag_1732_){
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l_Lean_Markdown_HtmlBlockKind_completeTag_elim___redArg(v_completeTag_1732_);
lean_dec(v_completeTag_1732_);
return v_res_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim(lean_object* v_motive_1734_, uint8_t v_t_1735_, lean_object* v_h_1736_, lean_object* v_completeTag_1737_){
_start:
{
lean_inc(v_completeTag_1737_);
return v_completeTag_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_completeTag_elim___boxed(lean_object* v_motive_1738_, lean_object* v_t_1739_, lean_object* v_h_1740_, lean_object* v_completeTag_1741_){
_start:
{
uint8_t v_t_boxed_1742_; lean_object* v_res_1743_; 
v_t_boxed_1742_ = lean_unbox(v_t_1739_);
v_res_1743_ = l_Lean_Markdown_HtmlBlockKind_completeTag_elim(v_motive_1738_, v_t_boxed_1742_, v_h_1740_, v_completeTag_1741_);
lean_dec(v_completeTag_1741_);
return v_res_1743_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14(void){
_start:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1765_ = lean_unsigned_to_nat(2u);
v___x_1766_ = lean_nat_to_int(v___x_1765_);
return v___x_1766_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15(void){
_start:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1767_ = lean_unsigned_to_nat(1u);
v___x_1768_ = lean_nat_to_int(v___x_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr(uint8_t v_x_1769_, lean_object* v_prec_1770_){
_start:
{
lean_object* v___y_1772_; lean_object* v___y_1779_; lean_object* v___y_1786_; lean_object* v___y_1793_; lean_object* v___y_1800_; lean_object* v___y_1807_; lean_object* v___y_1814_; 
switch(v_x_1769_)
{
case 0:
{
lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1820_ = lean_unsigned_to_nat(1024u);
v___x_1821_ = lean_nat_dec_le(v___x_1820_, v_prec_1770_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1772_ = v___x_1822_;
goto v___jp_1771_;
}
else
{
lean_object* v___x_1823_; 
v___x_1823_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1772_ = v___x_1823_;
goto v___jp_1771_;
}
}
case 1:
{
lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = lean_unsigned_to_nat(1024u);
v___x_1825_ = lean_nat_dec_le(v___x_1824_, v_prec_1770_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; 
v___x_1826_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1779_ = v___x_1826_;
goto v___jp_1778_;
}
else
{
lean_object* v___x_1827_; 
v___x_1827_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1779_ = v___x_1827_;
goto v___jp_1778_;
}
}
case 2:
{
lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = lean_unsigned_to_nat(1024u);
v___x_1829_ = lean_nat_dec_le(v___x_1828_, v_prec_1770_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1830_; 
v___x_1830_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1786_ = v___x_1830_;
goto v___jp_1785_;
}
else
{
lean_object* v___x_1831_; 
v___x_1831_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1786_ = v___x_1831_;
goto v___jp_1785_;
}
}
case 3:
{
lean_object* v___x_1832_; uint8_t v___x_1833_; 
v___x_1832_ = lean_unsigned_to_nat(1024u);
v___x_1833_ = lean_nat_dec_le(v___x_1832_, v_prec_1770_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1793_ = v___x_1834_;
goto v___jp_1792_;
}
else
{
lean_object* v___x_1835_; 
v___x_1835_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1793_ = v___x_1835_;
goto v___jp_1792_;
}
}
case 4:
{
lean_object* v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = lean_unsigned_to_nat(1024u);
v___x_1837_ = lean_nat_dec_le(v___x_1836_, v_prec_1770_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1800_ = v___x_1838_;
goto v___jp_1799_;
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1800_ = v___x_1839_;
goto v___jp_1799_;
}
}
case 5:
{
lean_object* v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = lean_unsigned_to_nat(1024u);
v___x_1841_ = lean_nat_dec_le(v___x_1840_, v_prec_1770_);
if (v___x_1841_ == 0)
{
lean_object* v___x_1842_; 
v___x_1842_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1807_ = v___x_1842_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1807_ = v___x_1843_;
goto v___jp_1806_;
}
}
case 6:
{
lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = lean_unsigned_to_nat(1024u);
v___x_1845_ = lean_nat_dec_le(v___x_1844_, v_prec_1770_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__14);
v___y_1814_ = v___x_1846_;
goto v___jp_1813_;
}
else
{
lean_object* v___x_1847_; 
v___x_1847_ = lean_obj_once(&l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15, &l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15_once, _init_l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__15);
v___y_1814_ = v___x_1847_;
goto v___jp_1813_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1771_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; uint8_t v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1773_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__1));
lean_inc(v___y_1772_);
v___x_1774_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___y_1772_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = 0;
v___x_1776_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1776_, 0, v___x_1774_);
lean_ctor_set_uint8(v___x_1776_, sizeof(void*)*1, v___x_1775_);
v___x_1777_ = l_Repr_addAppParen(v___x_1776_, v_prec_1770_);
return v___x_1777_;
}
v___jp_1778_:
{
lean_object* v___x_1780_; lean_object* v___x_1781_; uint8_t v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1780_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__3));
lean_inc(v___y_1779_);
v___x_1781_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1781_, 0, v___y_1779_);
lean_ctor_set(v___x_1781_, 1, v___x_1780_);
v___x_1782_ = 0;
v___x_1783_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1783_, 0, v___x_1781_);
lean_ctor_set_uint8(v___x_1783_, sizeof(void*)*1, v___x_1782_);
v___x_1784_ = l_Repr_addAppParen(v___x_1783_, v_prec_1770_);
return v___x_1784_;
}
v___jp_1785_:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1787_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__5));
lean_inc(v___y_1786_);
v___x_1788_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___y_1786_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = 0;
v___x_1790_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1790_, 0, v___x_1788_);
lean_ctor_set_uint8(v___x_1790_, sizeof(void*)*1, v___x_1789_);
v___x_1791_ = l_Repr_addAppParen(v___x_1790_, v_prec_1770_);
return v___x_1791_;
}
v___jp_1792_:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; uint8_t v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1794_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__7));
lean_inc(v___y_1793_);
v___x_1795_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1795_, 0, v___y_1793_);
lean_ctor_set(v___x_1795_, 1, v___x_1794_);
v___x_1796_ = 0;
v___x_1797_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1797_, 0, v___x_1795_);
lean_ctor_set_uint8(v___x_1797_, sizeof(void*)*1, v___x_1796_);
v___x_1798_ = l_Repr_addAppParen(v___x_1797_, v_prec_1770_);
return v___x_1798_;
}
v___jp_1799_:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
v___x_1801_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__9));
lean_inc(v___y_1800_);
v___x_1802_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1802_, 0, v___y_1800_);
lean_ctor_set(v___x_1802_, 1, v___x_1801_);
v___x_1803_ = 0;
v___x_1804_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1804_, 0, v___x_1802_);
lean_ctor_set_uint8(v___x_1804_, sizeof(void*)*1, v___x_1803_);
v___x_1805_ = l_Repr_addAppParen(v___x_1804_, v_prec_1770_);
return v___x_1805_;
}
v___jp_1806_:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; uint8_t v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1808_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__11));
lean_inc(v___y_1807_);
v___x_1809_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1809_, 0, v___y_1807_);
lean_ctor_set(v___x_1809_, 1, v___x_1808_);
v___x_1810_ = 0;
v___x_1811_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1811_, 0, v___x_1809_);
lean_ctor_set_uint8(v___x_1811_, sizeof(void*)*1, v___x_1810_);
v___x_1812_ = l_Repr_addAppParen(v___x_1811_, v_prec_1770_);
return v___x_1812_;
}
v___jp_1813_:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; uint8_t v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1815_ = ((lean_object*)(l_Lean_Markdown_instReprHtmlBlockKind_repr___closed__13));
lean_inc(v___y_1814_);
v___x_1816_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___y_1814_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v___x_1817_ = 0;
v___x_1818_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1818_, 0, v___x_1816_);
lean_ctor_set_uint8(v___x_1818_, sizeof(void*)*1, v___x_1817_);
v___x_1819_ = l_Repr_addAppParen(v___x_1818_, v_prec_1770_);
return v___x_1819_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprHtmlBlockKind_repr___boxed(lean_object* v_x_1848_, lean_object* v_prec_1849_){
_start:
{
uint8_t v_x_387__boxed_1850_; lean_object* v_res_1851_; 
v_x_387__boxed_1850_ = lean_unbox(v_x_1848_);
v_res_1851_ = l_Lean_Markdown_instReprHtmlBlockKind_repr(v_x_387__boxed_1850_, v_prec_1849_);
lean_dec(v_prec_1849_);
return v_res_1851_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqHtmlBlockKind_beq(uint8_t v_x_1854_, uint8_t v_y_1855_){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; uint8_t v___x_1860_; 
v___x_1856_ = lean_box(v_x_1854_);
v___x_1857_ = lean_obj_tag_nat(v___x_1856_);
lean_dec(v___x_1856_);
v___x_1858_ = lean_box(v_y_1855_);
v___x_1859_ = lean_obj_tag_nat(v___x_1858_);
lean_dec(v___x_1858_);
v___x_1860_ = lean_nat_dec_eq(v___x_1857_, v___x_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqHtmlBlockKind_beq___boxed(lean_object* v_x_1861_, lean_object* v_y_1862_){
_start:
{
uint8_t v_x_24__boxed_1863_; uint8_t v_y_25__boxed_1864_; uint8_t v_res_1865_; lean_object* v_r_1866_; 
v_x_24__boxed_1863_ = lean_unbox(v_x_1861_);
v_y_25__boxed_1864_ = lean_unbox(v_y_1862_);
v_res_1865_ = l_Lean_Markdown_instBEqHtmlBlockKind_beq(v_x_24__boxed_1863_, v_y_25__boxed_1864_);
v_r_1866_ = lean_box(v_res_1865_);
return v_r_1866_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedHtmlBlockKind_default(void){
_start:
{
uint8_t v___x_1869_; 
v___x_1869_ = 0;
return v___x_1869_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedHtmlBlockKind(void){
_start:
{
uint8_t v___x_1870_; 
v___x_1870_ = 0;
return v___x_1870_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(uint8_t v_x_1871_){
_start:
{
switch(v_x_1871_)
{
case 5:
{
uint8_t v___x_1872_; 
v___x_1872_ = 1;
return v___x_1872_;
}
case 6:
{
uint8_t v___x_1873_; 
v___x_1873_ = 1;
return v___x_1873_;
}
default: 
{
uint8_t v___x_1874_; 
v___x_1874_ = 0;
return v___x_1874_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine___boxed(lean_object* v_x_1875_){
_start:
{
uint8_t v_x_22__boxed_1876_; uint8_t v_res_1877_; lean_object* v_r_1878_; 
v_x_22__boxed_1876_ = lean_unbox(v_x_1875_);
v_res_1877_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_x_22__boxed_1876_);
v_r_1878_ = lean_box(v_res_1877_);
return v_r_1878_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(uint8_t v_x_1879_){
_start:
{
if (v_x_1879_ == 6)
{
uint8_t v___x_1880_; 
v___x_1880_ = 0;
return v___x_1880_;
}
else
{
uint8_t v___x_1881_; 
v___x_1881_ = 1;
return v___x_1881_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_interruptsParagraph___boxed(lean_object* v_x_1882_){
_start:
{
uint8_t v_x_17__boxed_1883_; uint8_t v_res_1884_; lean_object* v_r_1885_; 
v_x_17__boxed_1883_ = lean_unbox(v_x_1882_);
v_res_1884_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v_x_17__boxed_1883_);
v_r_1885_ = lean_box(v_res_1884_);
return v_r_1885_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(lean_object* v_s_1886_, lean_object* v_line_1887_, lean_object* v_x_1888_){
_start:
{
if (!lean_is_scalar(v_x_1888_))
{
lean_object* v_head_1890_; lean_object* v_tail_1891_; uint8_t v___x_1892_; uint8_t v___x_1893_; 
v_head_1890_ = lean_ctor_get(v_x_1888_, 0);
v_tail_1891_ = lean_ctor_get(v_x_1888_, 1);
v___x_1892_ = 1;
v___x_1893_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1886_, v_line_1887_, v_head_1890_, v___x_1892_);
if (v___x_1893_ == 0)
{
v_x_1888_ = v_tail_1891_;
goto _start;
}
else
{
return v___x_1893_;
}
}
else
{
uint8_t v___x_1889_; 
v___x_1889_ = 0;
return v___x_1889_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0___boxed(lean_object* v_s_1895_, lean_object* v_line_1896_, lean_object* v_x_1897_){
_start:
{
uint8_t v_res_1898_; lean_object* v_r_1899_; 
v_res_1898_ = l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(v_s_1895_, v_line_1896_, v_x_1897_);
lean_dec(v_x_1897_);
lean_dec_ref(v_line_1896_);
lean_dec_ref(v_s_1895_);
v_r_1899_ = lean_box(v_res_1898_);
return v_r_1899_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_HtmlBlockKind_endConditionMet(lean_object* v_s_1920_, uint8_t v_kind_1921_, lean_object* v_line_1922_){
_start:
{
switch(v_kind_1921_)
{
case 0:
{
lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1923_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__7));
v___x_1924_ = l_List_any___at___00Lean_Markdown_HtmlBlockKind_endConditionMet_spec__0(v_s_1920_, v_line_1922_, v___x_1923_);
return v___x_1924_;
}
case 1:
{
lean_object* v___x_1925_; uint8_t v___x_1926_; uint8_t v___x_1927_; 
v___x_1925_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__8));
v___x_1926_ = 0;
v___x_1927_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1920_, v_line_1922_, v___x_1925_, v___x_1926_);
return v___x_1927_;
}
case 2:
{
lean_object* v___x_1928_; uint8_t v___x_1929_; uint8_t v___x_1930_; 
v___x_1928_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__9));
v___x_1929_ = 0;
v___x_1930_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1920_, v_line_1922_, v___x_1928_, v___x_1929_);
return v___x_1930_;
}
case 3:
{
lean_object* v___x_1931_; uint8_t v___x_1932_; uint8_t v___x_1933_; 
v___x_1931_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__10));
v___x_1932_ = 0;
v___x_1933_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1920_, v_line_1922_, v___x_1931_, v___x_1932_);
return v___x_1933_;
}
case 4:
{
lean_object* v___x_1934_; uint8_t v___x_1935_; uint8_t v___x_1936_; 
v___x_1934_ = ((lean_object*)(l_Lean_Markdown_HtmlBlockKind_endConditionMet___closed__11));
v___x_1935_ = 0;
v___x_1936_ = l___private_Lean_Data_Markdown_Parser_Html_0__Lean_Markdown_containsAscii(v_s_1920_, v_line_1922_, v___x_1934_, v___x_1935_);
return v___x_1936_;
}
default: 
{
uint8_t v___x_1937_; 
v___x_1937_ = 0;
return v___x_1937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_HtmlBlockKind_endConditionMet___boxed(lean_object* v_s_1938_, lean_object* v_kind_1939_, lean_object* v_line_1940_){
_start:
{
uint8_t v_kind_boxed_1941_; uint8_t v_res_1942_; lean_object* v_r_1943_; 
v_kind_boxed_1941_ = lean_unbox(v_kind_1939_);
v_res_1942_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_1938_, v_kind_boxed_1941_, v_line_1940_);
lean_dec_ref(v_line_1940_);
lean_dec_ref(v_s_1938_);
v_r_1943_ = lean_box(v_res_1942_);
return v_r_1943_;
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
